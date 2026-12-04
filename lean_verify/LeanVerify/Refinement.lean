import LeanVerify.Correctness
namespace LeanVerify
def brawlInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (brawlMint brawlInit 2 (2 * brawlUnitCostWei)).isSome = true := by decide
example : brawlMint { brawlInit with locked := 2 } 1 brawlUnitCostWei = none := by decide
example : brawlAcceptOwner brawlInit 0 = none := by decide
end LeanVerify
