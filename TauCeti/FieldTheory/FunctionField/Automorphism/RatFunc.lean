/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Fixed rational places of automorphisms of the rational function field

The rational function field `k(x)` has genus zero and exact constants `k`, so by rigidity
(`TauCeti.eq_one_of_two_mul_genus_add_three_le_card`) an automorphism of `k(x) / k` fixing three
distinct rational places is the identity, and an automorphism other than the identity fixes at most
two rational places (`TauCeti.encard_setOf_degree_eq_one_inter_fixedBy_le`). Every automorphism of
`k(x) / k` is a Möbius transformation (`RatFunc.pglEquivAlgEquiv`), so this says that a Möbius
transformation fixing `0`, `1` and `∞` is the identity.

The bound two is attained. An automorphism `σ` with `σ x = 1 / x` exchanges the places `0` and
`∞` and carries the place `x = a` to the place `x = 1 / a` for `a ≠ 0`. Its fixed rational places
are therefore the places `x = a` with `a² = 1`, that is `x = 1` and `x = -1`. These are two
distinct places when the characteristic is not `2`, and the single place `x = 1` in
characteristic `2`.

The places of `k(x)` moved by an automorphism are read off from its inverse: `σ` carries a place
`P` to the place `x = b` exactly when `σ⁻¹ (x - b)` vanishes at `P`, and to the place at infinity
exactly when `σ⁻¹ x` has a pole at `P`.

## Main results

* `TauCeti.Place.smul_eq_adicOfIrreducible_X_sub_C_iff` and `TauCeti.Place.smul_eq_infty_iff`:
  where an automorphism of `k(x)` carries a place.
* `TauCeti.eq_one_of_smul_zero_eq_of_smul_one_eq_of_smul_infty_eq`: an automorphism
  of `k(x) / k` fixing the places `0`, `1` and `∞` is the identity.
* `TauCeti.ne_one_of_apply_X_eq_inv`: an automorphism with `σ x = 1 / x` is not the identity.
* `TauCeti.setOf_degree_eq_one_inter_fixedBy_eq_of_apply_X_eq_inv`: the rational places fixed by an
  automorphism with `σ x = 1 / x` are `x = 1` and `x = -1`.
* `TauCeti.encard_setOf_degree_eq_one_inter_fixedBy_eq_of_apply_X_eq_inv`: outside
  characteristic `2` there are exactly two of them, so two fixed rational places do not force the
  identity in genus zero.
* `TauCeti.setOf_degree_eq_one_inter_fixedBy_eq_singleton_of_apply_X_eq_inv`: in
  characteristic `2` there is exactly one.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 1.2, Exercise 1.2 and Exercises 3.16–3.17.
-/

public section

open Polynomial

namespace TauCeti

namespace Place

variable {k : Type*} [Field k]

/-- **Where an automorphism of `k(x)` sends a place, finite case**: `σ • P` is the place `x = b`
exactly when `σ⁻¹ (x - b)` vanishes at `P`. -/
theorem smul_eq_adicOfIrreducible_X_sub_C_iff (σ : RatFunc k ≃ₐ[k] RatFunc k)
    (P : Place k (RatFunc k)) (b : k) :
    σ • P = adicOfIrreducible (irreducible_X_sub_C b) ↔
      0 < P.ord (σ.symm (RatFunc.X - RatFunc.C b)) := by
  rw [← ord_X_sub_C_pos_iff, ord_smul]

/-- **Where an automorphism of `k(x)` sends a place, infinite case**: `σ • P` is the place at
infinity exactly when `σ⁻¹ x` has a pole at `P`. -/
theorem smul_eq_infty_iff (σ : RatFunc k ≃ₐ[k] RatFunc k) (P : Place k (RatFunc k)) :
    σ • P = infty k ↔ P.ord (σ.symm RatFunc.X) < 0 := by
  rw [← X_notMem_integers_iff_eq_infty, mem_integers_iff_ord_nonneg, ord_smul, not_le]

end Place

open Place

variable {k : Type*} [Field k]

/-- **A Möbius transformation fixing `0`, `1` and `∞` is the identity**: an automorphism of
`k(x) / k` fixing the rational places `x = 0`, `x = 1` and `∞` is the identity. This is rigidity
for the genus-zero field `k(x)`, where `2g + 3 = 3`. -/
theorem eq_one_of_smul_zero_eq_of_smul_one_eq_of_smul_infty_eq
    {σ : RatFunc k ≃ₐ[k] RatFunc k}
    (h0 : σ • adicOfIrreducible (irreducible_X (R := k)) = adicOfIrreducible irreducible_X)
    (h1 : σ • adicOfIrreducible (irreducible_X_sub_C (1 : k)) =
      adicOfIrreducible (irreducible_X_sub_C 1))
    (hinf : σ • infty k = infty k) : σ = 1 := by
  classical
  have h01 : adicOfIrreducible (irreducible_X (R := k)) ≠
      adicOfIrreducible (irreducible_X_sub_C (1 : k)) := fun h ↦ by
    have h1 := ord_adicOfIrreducible_X_self (k := k)
    have h2 := ord_adicOfIrreducible_X_sub_C_X_sub_C_eq_zero_of_ne (k := k) zero_ne_one
    rw [map_zero, sub_zero] at h2
    rw [h, h2] at h1
    exact zero_ne_one h1
  refine eq_one_of_two_mul_genus_add_three_le_card (IsFunctionField.ratFunc k) inferInstance
    (S := {adicOfIrreducible irreducible_X, adicOfIrreducible (irreducible_X_sub_C 1), infty k})
    ?_ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro P (rfl | rfl | rfl)
    · exact ⟨by simp [degree_adicOfIrreducible], h0⟩
    · exact ⟨degree_adicOfIrreducible_X_sub_C 1, h1⟩
    · exact ⟨degree_infty k, hinf⟩
  · rw [Finset.card_insert_of_notMem (by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
          ⟨h01, adicOfIrreducible_ne_infty _⟩),
      Finset.card_pair (adicOfIrreducible_ne_infty _), genus_ratFunc]

section Inv

variable {σ : RatFunc k ≃ₐ[k] RatFunc k}

/-- An automorphism with `σ x = 1 / x` is an involution: `σ⁻¹ x = 1 / x`. -/
theorem symm_apply_X_of_apply_X_eq_inv (hσ : σ RatFunc.X = RatFunc.X⁻¹) :
    σ.symm RatFunc.X = RatFunc.X⁻¹ := by
  rw [AlgEquiv.symm_apply_eq, map_inv₀, hσ, inv_inv]

/-- An automorphism with `σ x = 1 / x` carries the place `x = a` to the place `x = 1 / a`, for
`a ≠ 0`. -/
theorem smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_inv (hσ : σ RatFunc.X = RatFunc.X⁻¹)
    {a : k} (ha : a ≠ 0) :
    σ • adicOfIrreducible (irreducible_X_sub_C a) =
      adicOfIrreducible (irreducible_X_sub_C a⁻¹) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hCa : RatFunc.C a ≠ 0 := by simpa using ha
  have hC : σ.symm (RatFunc.C a⁻¹) = RatFunc.C a⁻¹ := by
    simpa [RatFunc.algebraMap_eq_C] using σ.symm.commutes a⁻¹
  -- `1 / x - 1 / a = (x - a) · (-1 / (a x))`, and `-1 / (a x)` is a unit at `x = a`.
  have hfac : RatFunc.X⁻¹ - RatFunc.C a⁻¹ =
      (RatFunc.X - RatFunc.C a) * (RatFunc.C (-a⁻¹) * RatFunc.X⁻¹) := by
    rw [map_neg, map_inv₀]
    field_simp
    ring
  have h0 : (adicOfIrreducible (irreducible_X_sub_C a)).ord (RatFunc.X : RatFunc k) = 0 := by
    simpa using ord_adicOfIrreducible_X_sub_C_X_sub_C_eq_zero_of_ne (b := a) (a := 0)
      (Ne.symm ha)
  have hc : (adicOfIrreducible (irreducible_X_sub_C a)).ord (RatFunc.C (-a⁻¹)) = 0 := by
    rw [← RatFunc.algebraMap_eq_C]
    exact ord_algebraMap _ _
  rw [smul_eq_adicOfIrreducible_X_sub_C_iff, map_sub, symm_apply_X_of_apply_X_eq_inv hσ, hC, hfac,
    ord_mul _ (RatFunc.X_sub_C_ne_zero a) (by simp [ha, hX]),
    ord_mul _ (by simp [ha]) (inv_ne_zero hX), ord_inv, hc, h0, ord_adicOfIrreducible_X_sub_C_self]
  norm_num

/-- An automorphism with `σ x = 1 / x` carries the place `x = 0` to the place at infinity. -/
theorem smul_adicOfIrreducible_X_of_apply_X_eq_inv (hσ : σ RatFunc.X = RatFunc.X⁻¹) :
    σ • adicOfIrreducible (irreducible_X (R := k)) = infty k := by
  rw [smul_eq_infty_iff, symm_apply_X_of_apply_X_eq_inv hσ, ord_inv, ord_adicOfIrreducible_X_self]
  norm_num

/-- An automorphism with `σ x = 1 / x` carries the place at infinity to the place `x = 0`. -/
theorem smul_infty_of_apply_X_eq_inv (hσ : σ RatFunc.X = RatFunc.X⁻¹) :
    σ • infty k = adicOfIrreducible (irreducible_X (R := k)) := by
  rw [← ord_X_pos_iff, ord_smul, symm_apply_X_of_apply_X_eq_inv hσ, ord_infty_inv_X]
  exact one_pos

/-- An automorphism with `σ x = 1 / x` is not the identity: it moves the place at infinity. -/
theorem ne_one_of_apply_X_eq_inv (hσ : σ RatFunc.X = RatFunc.X⁻¹) : σ ≠ 1 := by
  rintro rfl
  exact adicOfIrreducible_ne_infty _ ((smul_infty_of_apply_X_eq_inv hσ).symm.trans (one_smul _ _))

/-- **The fixed rational places of `x ↦ 1 / x`**: the rational places of `k(x)` fixed by an
automorphism with `σ x = 1 / x` are the places `x = 1` and `x = -1`. -/
theorem setOf_degree_eq_one_inter_fixedBy_eq_of_apply_X_eq_inv
    (hσ : σ RatFunc.X = RatFunc.X⁻¹) :
    {P : Place k (RatFunc k) | P.degree = 1} ∩ MulAction.fixedBy (Place k (RatFunc k)) σ =
      {adicOfIrreducible (irreducible_X_sub_C 1),
        adicOfIrreducible (irreducible_X_sub_C (-1))} := by
  ext P
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, MulAction.mem_fixedBy, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hP, hfix⟩
    rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP with rfl | ⟨a, rfl⟩
    · exact absurd (hfix.symm.trans (smul_infty_of_apply_X_eq_inv hσ))
        (adicOfIrreducible_ne_infty _).symm
    · rcases eq_or_ne a 0 with rfl | ha
      · have h0 := smul_adicOfIrreducible_X_of_apply_X_eq_inv hσ (k := k)
        simp only [map_zero, sub_zero] at hfix
        exact absurd (hfix.symm.trans h0) (adicOfIrreducible_ne_infty _)
      · rw [smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_inv hσ ha] at hfix
        have haa : a * a = 1 := by
          nth_rw 2 [← adicOfIrreducible_X_sub_C_injective hfix]
          exact mul_inv_cancel₀ ha
        rcases mul_self_eq_one_iff.mp haa with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨degree_adicOfIrreducible_X_sub_C 1, ?_⟩
      simpa using smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_inv hσ (one_ne_zero (α := k))
    · refine ⟨degree_adicOfIrreducible_X_sub_C (-1), ?_⟩
      simpa using smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_inv hσ (neg_ne_zero.mpr
        (one_ne_zero (α := k)))

/-- **Two fixed rational places do not force the identity in genus zero**: outside
characteristic `2`, an automorphism of `k(x) / k` with `σ x = 1 / x` fixes exactly `2g + 2 = 2`
rational places, `x = 1` and `x = -1`. Since such an automorphism is not the identity
(`TauCeti.ne_one_of_apply_X_eq_inv`), the bound of
`TauCeti.encard_setOf_degree_eq_one_inter_fixedBy_le` is attained on `k(x)`. -/
theorem encard_setOf_degree_eq_one_inter_fixedBy_eq_of_apply_X_eq_inv
    (hσ : σ RatFunc.X = RatFunc.X⁻¹) (hk : ringChar k ≠ 2) :
    ({P : Place k (RatFunc k) | P.degree = 1} ∩
        MulAction.fixedBy (Place k (RatFunc k)) σ).encard = 2 * genus k (RatFunc k) + 2 := by
  rw [setOf_degree_eq_one_inter_fixedBy_eq_of_apply_X_eq_inv hσ, genus_ratFunc,
    Set.encard_pair (adicOfIrreducible_X_sub_C_injective.ne
      fun h ↦ hk (neg_one_eq_one_iff.mp h.symm))]
  norm_num

/-- **In characteristic `2`, `x ↦ 1 / x` has one fixed rational place**: there `1 = -1`, and the
only rational place of `k(x)` fixed by an automorphism with `σ x = 1 / x` is `x = 1`. -/
theorem setOf_degree_eq_one_inter_fixedBy_eq_singleton_of_apply_X_eq_inv
    (hσ : σ RatFunc.X = RatFunc.X⁻¹) (hk : ringChar k = 2) :
    {P : Place k (RatFunc k) | P.degree = 1} ∩ MulAction.fixedBy (Place k (RatFunc k)) σ =
      {adicOfIrreducible (irreducible_X_sub_C 1)} := by
  rw [setOf_degree_eq_one_inter_fixedBy_eq_of_apply_X_eq_inv hσ]
  simp [neg_one_eq_one_iff.mpr hk]

end Inv

end TauCeti
