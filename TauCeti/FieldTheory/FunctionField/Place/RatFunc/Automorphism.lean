/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Where automorphisms of the rational function field send places

The places of `k(x)` moved by an automorphism `σ` of `k(x) / k` are read off from its inverse:
`σ` carries a place `P` to the place `x = b` exactly when `σ⁻¹ (x - b)` vanishes at `P`, and to
the place at infinity exactly when `σ⁻¹ x` has a pole at `P`.

For instance, an automorphism with `σ x = 1 / x`, which is the substitution
`TauCeti.RatFunc.branchPointAut k (swap 0 2)`, carries the place `x = a` to the place `x = 1 / a`
for `a ≠ 0`.

The rational places are the points of `ℙ¹(k)`, on which the automorphisms act transitively: every
rational place is carried to the place at infinity by an automorphism.

## Main results

* `TauCeti.Place.smul_eq_adicOfIrreducible_X_sub_C_iff` and `TauCeti.Place.smul_eq_infty_iff`:
  where an automorphism of `k(x)` carries a place.
* `TauCeti.Place.exists_smul_eq_infty`: some automorphism of `k(x)` carries a given rational place
  to the place at infinity.
* `TauCeti.smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_inv`: an automorphism with
  `σ x = 1 / x` carries the place `x = a` to the place `x = 1 / a`, for `a ≠ 0`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 1.2 and Exercise 1.2.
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

/-- **Every rational place of `k(x)` can be moved to infinity**: the automorphism whose inverse is
`x ↦ 1 / (x - a)` carries the place `x = a` to the place at infinity. -/
theorem exists_smul_eq_infty {P : Place k (RatFunc k)} (hP : P.degree = 1) :
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, σ • P = infty k := by
  rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP with rfl | ⟨a, rfl⟩
  · exact ⟨1, one_smul _ _⟩
  · refine ⟨((RatFunc.branchPointAut k (Equiv.swap 0 2)).trans
      (RatFunc.translationAut (-a))).symm, (smul_eq_infty_iff _ _).2 ?_⟩
    have h : RatFunc.X + RatFunc.C (-a) = (RatFunc.X - RatFunc.C a : RatFunc k) := by
      rw [map_neg, sub_eq_add_neg]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, RatFunc.branchPointAut_swap_zero_two_X, map_inv₀,
      RatFunc.translationAut_X, h, ord_inv, ord_adicOfIrreducible_X_sub_C_self]
    norm_num

end Place

open Place

variable {k : Type*} [Field k]

/-- An automorphism with `σ x = 1 / x` carries the place `x = a` to the place `x = 1 / a`, for
`a ≠ 0`. -/
theorem smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_inv {σ : RatFunc k ≃ₐ[k] RatFunc k}
    (hσ : σ RatFunc.X = RatFunc.X⁻¹) {a : k} (ha : a ≠ 0) :
    σ • adicOfIrreducible (irreducible_X_sub_C a) =
      adicOfIrreducible (irreducible_X_sub_C a⁻¹) := by
  -- The condition `σ x = 1 / x` determines `σ`.
  obtain rfl : σ = RatFunc.branchPointAut k (Equiv.swap 0 2) :=
    RatFunc.algEquiv_ext (hσ.trans RatFunc.branchPointAut_swap_zero_two_X.symm)
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hCa : RatFunc.C a ≠ 0 := by simpa using ha
  have hC : RatFunc.branchPointAut k (Equiv.swap 0 2) (RatFunc.C a⁻¹) = RatFunc.C a⁻¹ := by
    simpa [RatFunc.algebraMap_eq_C] using
      (RatFunc.branchPointAut k (Equiv.swap 0 2)).commutes a⁻¹
  -- `1 / x - 1 / a = (x - a) · (-1 / (a x))`, and `-1 / (a x)` is a unit at `x = a`.
  have hfac : RatFunc.X⁻¹ - RatFunc.C a⁻¹ =
      (RatFunc.X - RatFunc.C a) * (RatFunc.C (-a⁻¹) * RatFunc.X⁻¹) := by
    rw [map_neg, map_inv₀]
    field_simp
    ring
  have h0 : (adicOfIrreducible (irreducible_X_sub_C a)).ord (RatFunc.X : RatFunc k) = 0 := by
    simpa using ord_adicOfIrreducible_X_sub_C_X_sub_C_eq_zero_of_ne (b := a) (a := 0)
      (Ne.symm ha)
  rw [smul_eq_adicOfIrreducible_X_sub_C_iff, RatFunc.branchPointAut_swap_zero_two_symm, map_sub,
    RatFunc.branchPointAut_swap_zero_two_X, hC, hfac,
    ord_mul _ (RatFunc.X_sub_C_ne_zero a) (by simp [ha, hX]),
    ord_mul _ (by simp [ha]) (inv_ne_zero hX), ord_inv, ord_C, h0,
    ord_adicOfIrreducible_X_sub_C_self]
  norm_num

end TauCeti
