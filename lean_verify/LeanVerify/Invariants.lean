import LeanVerify.Transitions
namespace LeanVerify
def brawlSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= brawlMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
