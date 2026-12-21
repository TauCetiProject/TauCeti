/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Two equal coefficients in Rademacher moment comparisons

The two sign patterns with opposite signs give a zero sum of two equal vectors. The other
two patterns have norm twice that of the vector. The moment at every positive exponent
is therefore `2 ^ (1 - 1 / p) * ‖x‖`.

This family forces every moment multiplier from exponent `p` to exponent `q` on any
real seminormed space with nontrivial topology to be at least `2 ^ (1 / p - 1 / q)`.
In particular it gives this lower bound for the optimal universal sign constant.
These are the extremal tests for the sharp low-exponent moment comparison.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open Finset

namespace TauCeti

/-- The moment of two equal vector coefficients at any nonzero exponent. -/
@[simp] theorem rademacherMoment_const_fin_two {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : p ≠ 0) (x : E) :
    rademacherMoment p (fun _ : Fin 2 ↦ x) = (2 : ℝ) ^ (1 - 1 / p) * ‖x‖ := by
  have hscalar : rademacherMoment p (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (2 : ℝ) ^ (1 - 1 / p) := by
    rw [rademacherMoment_def, Fintype.expect_eq_sum_div_card,
      ← (piFinTwoEquiv fun _ ↦ ℤˣ).symm.sum_comp]
    simp only [Fintype.sum_prod_type, UnitsInt.univ, sum_pair (by decide : (1 : ℤˣ) ≠ -1),
      Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
    norm_num [Real.zero_rpow hp]
    rw [show ((2 : ℝ) ^ p + 2 ^ p) / 4 = (2 : ℝ) ^ (p - 1) by
      rw [Real.rpow_sub_one (by norm_num)]
      ring, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  simpa only [one_smul, hscalar] using
    rademacherMoment_smul_const hp (fun _ : Fin 2 ↦ (1 : ℝ)) x

/-- Two equal coefficients give a necessary lower bound for every moment comparison
on any fixed real seminormed space with nontrivial topology. -/
theorem two_rpow_inv_sub_inv_le_of_rademacherMoment_le_mul {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NontrivialTopology E]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hC : ∀ x : Fin 2 → E,
      rademacherMoment q x ≤ C * rademacherMoment p x) :
    (2 : ℝ) ^ (1 / p - 1 / q) ≤ C := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
  have h := hC (fun _ ↦ x)
  rw [rademacherMoment_const_fin_two hq.ne', rademacherMoment_const_fin_two hp.ne', hx,
    mul_one, mul_one] at h
  have hratio : (2 : ℝ) ^ (1 - 1 / q) / 2 ^ (1 - 1 / p) =
      (2 : ℝ) ^ (1 / p - 1 / q) := by
    rw [← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  rw [← hratio]
  exact (div_le_iff₀ (by positivity)).2 h

/-- The two-equal-coefficient lower bound for the optimal universal sign constant.
Two equal coefficients of positive norm attain this ratio at every pair of positive exponents. -/
theorem two_rpow_inv_sub_inv_le_bestSignConstant {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (2 : ℝ) ^ (1 / p - 1 / q) ≤ bestSignConstant q p :=
  two_rpow_inv_sub_inv_le_of_rademacherMoment_le_mul (E := ℝ) hp hq
    (fun x ↦ rademacherMoment_le_bestSignConstant_mul hp hq x)

end TauCeti
