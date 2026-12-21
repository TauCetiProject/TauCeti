/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Refinement

/-!
# Class-set fibres at normal sublevels

For a surjective reduction map `f : U →* D` with kernel `U'`, the classes at level `U'`
above `Γ x U` are indexed by right cosets of the image of the stabilizer `U ∩ x⁻¹ Γ x`
in `D`. In particular one can use the projection to `U ⧸ U'` or a concrete reduction
character without changing coordinates by an abstract isomorphism. The stabilizer itself
need not be finite, and its image need not be normal.
-/

public section

open TauCeti QuotientGroup

namespace DoubleCoset

variable {G D : Type*} [Group G] [Group D]

variable (Γ : Subgroup G) {U' U : Subgroup G} (h : U' ≤ U)
  {f : U →* D} (hf : Function.Surjective f) (hk : f.ker = U'.subgroupOf U)

/-- The fibre above `Γ x U` at a normal sublevel, in reduction coordinates.
The coset of `f u` corresponds to `Γ x u U'`. -/
noncomputable def rightRelEquivFiberOfKer (hf : Function.Surjective f)
    (hk : f.ker = U'.subgroupOf U) (x : G) :
    _root_.Quotient (rightRel (((mackeySubgroup x⁻¹ Γ U).subgroupOf U).map f)) ≃
      {q : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h q = mk Γ U x} :=
  (quotientEquivRightRelOfKer _ hf hk).symm.trans (quotientEquivFiberQuotientMapOfLERight Γ h x)

@[simp↓]
theorem rightRelEquivFiberOfKer_apply_mk (x : G) (u : U) :
    (rightRelEquivFiberOfKer Γ h hf hk x (Quotient.mk'' (f u)) : Quotient (Γ : Set G) U') =
      mk Γ U' (x * u) := by
  simp [rightRelEquivFiberOfKer]

@[simp↓]
theorem rightRelEquivFiberOfKer_symm_apply_mk (x : G) (u : U)
    (hq : quotientMapOfLERight Γ h (mk Γ U' (x * u)) = mk Γ U x) :
    (rightRelEquivFiberOfKer Γ h hf hk x).symm ⟨mk Γ U' (x * u), hq⟩ =
      Quotient.mk'' (f u) := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (rightRelEquivFiberOfKer_apply_mk Γ h hf hk x u).symm

/-- For the canonical projection, a lift of a quotient element gives the class above `x`. -/
@[simp↓]
theorem rightRelEquivFiberOfKer_apply_coe [(U'.subgroupOf U).Normal] (x : G) (u : U) :
    (rightRelEquivFiberOfKer Γ h (mk'_surjective _) (ker_mk' _) x
      (Quotient.mk'' (u : U ⧸ U'.subgroupOf U)) : Quotient (Γ : Set G) U') =
        mk Γ U' (x * u) :=
  rightRelEquivFiberOfKer_apply_mk Γ h (mk'_surjective _) (ker_mk' _) x u

include hf hk in
/-- The fibre size is the index of the reduced stabilizer. -/
theorem natCard_fiber_quotientMapOfLERight_eq_index_map (x : G) :
    Nat.card {q : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h q = mk Γ U x} =
      (((mackeySubgroup x⁻¹ Γ U).subgroupOf U).map f).index := by
  rw [← Nat.card_congr (rightRelEquivFiberOfKer Γ h hf hk x),
    Nat.card_congr (quotientRightRelEquivQuotientLeftRel _), Subgroup.index_eq_card]

include h hf hk in
/-- If `m` times each reduced stabilizer order is at most `#D`, then refining the level
multiplies the class number by at least `m`. The bound uses the image order, so it
also applies when the stabilizer has an infinite kernel under reduction. -/
theorem mul_natCard_quotient_le_of_mul_card_map_le [Finite D] {m : ℕ}
    (hm : ∀ x : G, m * Nat.card (((mackeySubgroup x⁻¹ Γ U).subgroupOf U).map f) ≤ Nat.card D) :
    m * Nat.card (Quotient (Γ : Set G) U) ≤ Nat.card (Quotient (Γ : Set G) U') := by
  cases finite_or_infinite (Quotient (Γ : Set G) U) with
  | inr hInf => simp [Nat.card_eq_zero_of_infinite]
  | inl hFin =>
    let := Fintype.ofFinite (Quotient (Γ : Set G) U)
    have : U'.IsFiniteRelIndex U := by
      rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, ← hk]
      infer_instance
    rw [natCard_quotient_eq_finsum Γ h (fun q ↦ q.out) out_eq', finsum_eq_sum_of_fintype]
    calc
      _ = ∑ _q : Quotient (Γ : Set G) U, m := by simp [Nat.card_eq_fintype_card, mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [Nat.card_congr (quotientEquivFiberQuotientMapOfLERight Γ h q.out),
          natCard_fiber_quotientMapOfLERight_eq_index_map Γ h hf hk]
        let S := ((mackeySubgroup q.out⁻¹ Γ U).subgroupOf U).map f
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := S))
        rw [Subgroup.index_mul_card]
        exact hm q.out

end DoubleCoset
