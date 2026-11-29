/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Algebra.Group.Submonoid.Torsion
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Divisibility of subgroup indices by orders of torsion elements

If a subgroup `K ≤ G` meets every conjugate of a subgroup `H ≤ G` trivially, then `K` acts freely
on the coset space `G ⧸ H` by left multiplication, so `Nat.card K` divides `H.index` without any
finiteness hypothesis on `H.index` (`0` is divisible by every natural number). In particular, if
`H` contains no nontrivial element of finite order (for instance when `H` is torsion-free), the
order of every torsion element of `G` divides `H.index`, and the cardinality of every finite
subgroup `K ≤ G` divides `H.index`.

## Main results

* `Subgroup.natCard_dvd_index_of_forall_conj_mem_eq_one`: if `g⁻¹ * k * g ∈ H → k = 1` for all
  `g : G` and `k ∈ K`, then `Nat.card K ∣ H.index`.
* `Subgroup.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one`: if `H` has no nontrivial torsion
  elements, then `orderOf x ∣ H.index` for every torsion element `x : G`.
* `Subgroup.isCancelSMul_quotient_of_isMulTorsionFree`: a torsion subgroup `K` acts freely on
  `G ⧸ H` when `H` is torsion-free.
* `Subgroup.natCard_dvd_index_of_isMulTorsionFree`: `Nat.card K ∣ H.index` when `H` is torsion-free
  and `K` is finite.
* `Subgroup.orderOf_dvd_index_of_isMulTorsionFree`: typeclass form for `[IsMulTorsionFree H]`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- If a subgroup `K ≤ G` meets every conjugate of `H ≤ G` trivially, then `K` acts freely on
`G ⧸ H`, so `Nat.card K` divides `H.index`. No finiteness assumption on `H.index` is required. -/
theorem natCard_dvd_index_of_forall_conj_mem_eq_one (H K : Subgroup G)
    (h : ∀ g : G, ∀ k ∈ K, g⁻¹ * k * g ∈ H → k = 1) :
    Nat.card K ∣ H.index := by
  have hcanc : IsCancelSMul K (G ⧸ H) :=
    { right_cancel' := fun k₁ k₂ q hq => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul,
          QuotientGroup.eq] at hq
        have hk : ((k₁⁻¹ * k₂ : K) : G) = 1 :=
          h g _ (k₁⁻¹ * k₂).property (by simpa [mul_assoc] using hq)
        exact inv_mul_eq_one.mp (Subtype.ext hk) }
  rw [Subgroup.index_eq_card]
  exact MulAction.natCard_dvd_natCard_of_isCancelSMul (G := K) (X := G ⧸ H)

/-- If `H ≤ G` contains no nontrivial element of finite order, then the order of every element of
finite order in `G` divides `H.index`. -/
theorem orderOf_dvd_index_of_forall_isOfFinOrder_eq_one (H : Subgroup G)
    (hH : ∀ y ∈ H, IsOfFinOrder y → y = 1) {x : G} (hx : IsOfFinOrder x) :
    orderOf x ∣ H.index := by
  have hdvd : Nat.card (zpowers x) ∣ H.index :=
    H.natCard_dvd_index_of_forall_conj_mem_eq_one (zpowers x) fun g k hk hmem => by
      have hk_fin : IsOfFinOrder k := hx.of_mem_zpowers hk
      have hconj : IsConj k (g⁻¹ * k * g) := isConj_iff.mpr ⟨g⁻¹, by simp⟩
      have hconj_one : g⁻¹ * k * g = 1 := hH _ hmem (hconj.isOfFinOrder hk_fin)
      exact isConj_one_left.mp (hconj_one ▸ hconj)
  simpa only [Nat.card_zpowers] using hdvd

/-- If `H` is torsion-free, then any subgroup `K` all of whose elements have finite order acts
freely on `G ⧸ H`. -/
theorem isCancelSMul_quotient_of_isMulTorsionFree (H K : Subgroup G) [IsMulTorsionFree H]
    (hK : ∀ k : K, IsOfFinOrder k) : IsCancelSMul K (G ⧸ H) := by
  refine isCancelSMul_quotient_iff.mpr fun k hk g hmem ↦ ?_
  have hfin_k : IsOfFinOrder k := K.subtype.isOfFinOrder (hK ⟨k, hk⟩)
  have hconj : IsConj (g⁻¹ * k * g) k := isConj_iff.mpr ⟨g, by simp [mul_assoc]⟩
  have hfin_conj : IsOfFinOrder (g⁻¹ * k * g) := hconj.symm.isOfFinOrder hfin_k
  have hfin_sub : IsOfFinOrder (⟨g⁻¹ * k * g, hmem⟩ : H) :=
    (H.subtype_injective.isOfFinOrder_iff (f := H.subtype) (x := ⟨g⁻¹ * k * g, hmem⟩)).mp hfin_conj
  have hsub1 : (⟨g⁻¹ * k * g, hmem⟩ : H) = 1 := (isOfFinOrder_iff_eq_one _).mp hfin_sub
  have hconj1 : g⁻¹ * k * g = 1 := congrArg Subtype.val hsub1
  simpa [mul_assoc] using congrArg (fun x ↦ g * x * g⁻¹) hconj1

/-- The cardinality of any finite subgroup `K ≤ G` divides the index of any torsion-free subgroup
`H ≤ G`. -/
theorem natCard_dvd_index_of_isMulTorsionFree (H K : Subgroup G) [IsMulTorsionFree H] [Finite K] :
    Nat.card K ∣ H.index :=
  natCard_dvd_index_of_forall_conj_mem_eq_one H K fun g k hk hmem =>
    (isCancelSMul_quotient_iff.mp
      (isCancelSMul_quotient_of_isMulTorsionFree H K isOfFinOrder_of_finite)) k hk g hmem

/-- If `H ≤ G` is torsion-free, then the order of every element of finite order in `G` divides
`H.index`. -/
theorem orderOf_dvd_index_of_isMulTorsionFree (H : Subgroup G) [IsMulTorsionFree H]
    {x : G} (hx : IsOfFinOrder x) :
    orderOf x ∣ H.index :=
  H.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one
    (fun _ hy hy_fin => H.toSubmonoid.eq_one_of_isOfFinOrder_mem hy hy_fin) hx

end Subgroup
