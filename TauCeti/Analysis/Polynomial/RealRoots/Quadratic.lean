/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# The real quadratic with a given conjugate pair of complex roots

For a complex number `z`, the real quadratic `X² - 2 Re z · X + ‖z‖²` has exactly the complex
roots `conj z` and `z`.

A real polynomial of positive degree without real roots is divisible by `(X - C u) ^ 2 + C v ^ 2`
for some `u` and some `v ≠ 0` (`Polynomial.exists_sq_add_C_sq_dvd_of_forall_not_isRoot`).

## Main results

* `Polynomial.aroots_quadratic_eq_conj_pair`: the complex roots of this quadratic.
* `Polynomial.eval_quadratic_pos_of_im_ne_zero`: for nonreal `z`, this quadratic is strictly
  positive at every real number.
* `Polynomial.exists_sq_add_C_sq_dvd_of_forall_not_isRoot`: a positive definite quadratic factor of
  a real polynomial without real roots.
-/

public section

open ComplexConjugate

namespace Polynomial

/-- The real quadratic `X² - 2 Re z · X + ‖z‖²` has exactly the complex roots `conj z` and `z`. -/
lemma aroots_quadratic_eq_conj_pair (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).aroots ℂ = {conj z, z} := by
  have hQ : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) =
      C 1 * X ^ 2 + C (-(2 * z.re)) * X + C (‖z‖ ^ 2) := by
    simp [sub_eq_add_neg]
  rw [hQ, aroots_quadratic_eq_pair_iff_of_ne_zero (by simp)]
  refine ⟨?_, ?_⟩
  · simp only [Complex.coe_algebraMap, map_one, neg_mul, one_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [add_comm (conj z), Complex.add_conj]
    push_cast
    ring
  · simp only [Complex.coe_algebraMap, map_one, one_mul, Complex.ofReal_pow]
    rw [mul_comm, ← Complex.mul_conj']

/-- For a nonreal complex number `z`, the real quadratic `X² - 2 Re z · X + ‖z‖²` is strictly
positive at every real number, and in particular has no real root. -/
theorem eval_quadratic_pos_of_im_ne_zero {z : ℂ} (him : z.im ≠ 0) (x : ℝ) :
    0 < (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).eval x := by
  have heq : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).eval x =
      (x - z.re) ^ 2 + z.im ^ 2 := by
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  rw [heq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him)

/-- A real polynomial of positive degree without real roots is divisible by a quadratic
`(X - C u) ^ 2 + C v ^ 2` with `v ≠ 0`. -/
theorem exists_sq_add_C_sq_dvd_of_forall_not_isRoot {p : ℝ[X]} (hp : ∀ x, ¬p.IsRoot x)
    (hdeg : 0 < p.natDegree) : ∃ u v : ℝ, v ≠ 0 ∧ (X - C u) ^ 2 + C v ^ 2 ∣ p := by
  obtain ⟨z, hz⟩ := Complex.exists_root (f := p.map (algebraMap ℝ ℂ)) (by
    rw [degree_map]
    exact natDegree_pos_iff_degree_pos.1 hdeg)
  have hz0 : aeval z p = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hz.eq_zero
  -- The root `z` is not real.
  have him : z.im ≠ 0 := fun h ↦ hp z.re <| by
    have hre : (algebraMap ℝ ℂ) z.re = z := Complex.ext (by simp) (by simp [h])
    rw [← hre, aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero] at hz0
    exact IsRoot.def.2 hz0
  have heq : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) = (X - C z.re) ^ 2 + C z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_mul, map_ofNat]
    ring
  refine ⟨z.re, z.im, him, ?_⟩
  rw [← heq]
  exact p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz0 him

end Polynomial
