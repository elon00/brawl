import LeanVerify.Invariants
namespace LeanVerify
theorem brawl_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : brawlMint st amt val = none := by
  simp [brawlMint, hLock]

theorem brawl_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * brawlUnitCostWei) : brawlMint st amt val = none := by
  unfold brawlMint
  simp [Nat.not_le_of_lt hUnder]

theorem brawl_zero_owner_rejected (st : ContractState) :
    brawlAcceptOwner st 0 = none := by
  simp [brawlAcceptOwner]
end LeanVerify
