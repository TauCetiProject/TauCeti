/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Exponential
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Unitary
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Star.Unitary.Basic

/-!
# Bott loops of idempotents

The **positive Bott loop** of an element `e` of a complex algebra is
`f_e(t) = exp(2πit) e + (1 − e)` (`TauCeti.bottLoop`). It starts and ends at `1`, is periodic,
and is continuous for any topology making addition and scalar multiplication continuous, and
`f_e(t) f_e(−t) = 1` for every idempotent `e` (`TauCeti.bottLoop_mul_bottLoop_neg`, from the scalar
identity `exp(2πit) exp(−2πit) = 1`, `TauCeti.exp_two_pi_mul_I_mul_mul_exp_neg`). For a star
projection every value is unitary (`IsStarProjection.bottLoop_mem_unitary`), because `exp(2πit)` is
a unitary scalar (`TauCeti.exp_two_pi_mul_I_mul_mem_unitary`). For an idempotent `e` of a
normed algebra it is the exponential `exp (2πit e)` (`TauCeti.exp_smul_eq_bottLoop`, from
`IsIdempotentElem.exp_smul`). These loops are the ones the Bott map of operator K-theory sends a
projection to.

The exponential boundary of the cone extension is compared with the Bott map through the homotopy
`H(r, s) = exp(2πi[s e + (1 − r)(1 − s) p]) exp(2πi r (1 − s) p)` for idempotents `e` and `p`
(`TauCeti.bottHomotopy`), which is jointly continuous in `(r, s)`. Its four edges are
`exp(2πi(s e + (1 − s) p))` at `r = 0`, `f_e(s) f_p(s)⁻¹` at `r = 1`, and `1` at `s = 0` and
`s = 1`, and none of these identities assumes that `e` and `p` commute. In a complete
algebra its values are invertible (`TauCeti.isUnit_bottHomotopy`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press,
  1998, §9.1 (the Bott map) and §9.3 (the exponential map and the Bott map).
-/

public section

noncomputable section

open Complex NormedSpace Real

namespace TauCeti

/-- `exp(2πit) exp(−2πit) = 1`. -/
theorem exp_two_pi_mul_I_mul_mul_exp_neg (t : ℝ) :
    Complex.exp (2 * π * I * t) * Complex.exp (2 * π * I * ↑(-t)) = 1 := by
  rw [← Complex.exp_add, ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero]

/-- `exp(2πit)` is a unitary scalar. -/
theorem exp_two_pi_mul_I_mul_mem_unitary (t : ℝ) : Complex.exp (2 * π * I * t) ∈ unitary ℂ := by
  rw [Unitary.mem_iff_self_mul_star, Complex.star_def, ← Complex.exp_conj]
  convert exp_two_pi_mul_I_mul_mul_exp_neg t using 3
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, ofReal_neg]
  ring

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- The **positive Bott loop** `f_e(t) = exp(2πit) e + (1 − e)` of an element `e`, which for an
idempotent of a normed algebra is `exp (2πit e)` (`TauCeti.exp_smul_eq_bottLoop`). -/
def bottLoop (e : 𝔸) (t : ℝ) : 𝔸 :=
  Complex.exp (2 * π * I * t) • e + (1 - e)

theorem bottLoop_def (e : 𝔸) (t : ℝ) :
    bottLoop e t = Complex.exp (2 * π * I * t) • e + (1 - e) :=
  (rfl)

/-- The Bott loop starts at `1`. -/
@[simp]
theorem bottLoop_zero (e : 𝔸) : bottLoop e 0 = 1 := by
  simp [bottLoop_def]

/-- The Bott loop is periodic with period `1`. -/
@[simp]
theorem bottLoop_add_one (e : 𝔸) (t : ℝ) : bottLoop e (t + 1) = bottLoop e t := by
  simp [bottLoop_def, mul_add, Complex.exp_add]

/-- The Bott loop ends at `1`. -/
@[simp]
theorem bottLoop_one (e : 𝔸) : bottLoop e 1 = 1 := by
  simpa using bottLoop_add_one e 0

/-- `f_e(1 − t) = f_e(−t)`. -/
theorem bottLoop_one_sub (e : 𝔸) (t : ℝ) : bottLoop e (1 - t) = bottLoop e (-t) := by
  rw [sub_eq_neg_add, bottLoop_add_one]

/-- For an idempotent `e`, `f_e(t) f_e(−t) = 1`, so the inverse of the Bott loop is
`t ↦ f_e(−t)`. -/
theorem bottLoop_mul_bottLoop_neg {e : 𝔸} (he : IsIdempotentElem e) (t : ℝ) :
    bottLoop e t * bottLoop e (-t) = 1 := by
  rw [bottLoop_def, bottLoop_def, he.smul_add_one_sub_mul_smul_add_one_sub,
    exp_two_pi_mul_I_mul_mul_exp_neg, one_smul, add_sub_cancel]

/-- For a star projection `e`, every value `f_e(t)` of the Bott loop is unitary. -/
theorem _root_.IsStarProjection.bottLoop_mem_unitary [StarRing 𝔸] [StarModule ℂ 𝔸] {e : 𝔸}
    (he : IsStarProjection e) (t : ℝ) : bottLoop e t ∈ unitary 𝔸 :=
  he.smul_add_one_sub_mem_unitary (exp_two_pi_mul_I_mul_mem_unitary t)

/-- The Bott loop is continuous. -/
@[fun_prop]
theorem continuous_bottLoop [TopologicalSpace 𝔸] [ContinuousAdd 𝔸] [ContinuousSMul ℂ 𝔸]
    (e : 𝔸) : Continuous (bottLoop e) := by
  simp only [funext (bottLoop_def e)]
  fun_prop

end Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- For an idempotent `e`, the Bott loop is the exponential `exp (2πit e)`. -/
theorem exp_smul_eq_bottLoop {e : 𝔸} (he : IsIdempotentElem e) (t : ℝ) :
    exp ((2 * π * I * t) • e) = bottLoop e t := by
  rw [he.exp_smul, bottLoop_def, Complex.exp_eq_exp_ℂ]

/-- The homotopy `H(r, s) = exp(2πi[s e + (1 − r)(1 − s) p]) exp(2πi r (1 − s) p)` comparing the
exponential loop along the path `x(s) = p + s(e − p)` with the Bott loop `f_e f_p⁻¹`. -/
def bottHomotopy (e p : 𝔸) (r s : ℝ) : 𝔸 :=
  exp ((2 * π * I) • ((s : ℂ) • e + ((1 - r) * (1 - s) : ℂ) • p)) *
    exp ((2 * π * I * r * (1 - s)) • p)

theorem bottHomotopy_def (e p : 𝔸) (r s : ℝ) :
    bottHomotopy e p r s = exp ((2 * π * I) • ((s : ℂ) • e + ((1 - r) * (1 - s) : ℂ) • p)) *
      exp ((2 * π * I * r * (1 - s)) • p) :=
  (rfl)

/-- The homotopy `H(r, s)` is jointly continuous in `(r, s)`. -/
@[fun_prop]
theorem continuous_bottHomotopy [CompleteSpace 𝔸] (e p : 𝔸) :
    Continuous fun x : ℝ × ℝ ↦ bottHomotopy e p x.1 x.2 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  simp only [bottHomotopy_def]
  fun_prop

/-- At `r = 0` the homotopy is the exponential loop `exp(2πi(s e + (1 − s) p))`. -/
@[simp]
theorem bottHomotopy_zero_left (e p : 𝔸) (s : ℝ) :
    bottHomotopy e p 0 s = exp ((2 * π * I) • ((s : ℂ) • e + (1 - s : ℂ) • p)) := by
  simp [bottHomotopy_def]

/-- At `r = 1` the homotopy is the Bott loop `f_e(s) f_p(s)⁻¹ = f_e(s) f_p(−s)`. -/
theorem bottHomotopy_one_left {e p : 𝔸} (he : IsIdempotentElem e)
    (hp : IsIdempotentElem p) (s : ℝ) : bottHomotopy e p 1 s = bottLoop e s * bottLoop p (-s) := by
  rw [← bottLoop_one_sub, ← exp_smul_eq_bottLoop he, ← exp_smul_eq_bottLoop hp, bottHomotopy_def]
  simp only [sub_self, zero_mul, zero_smul, add_zero, smul_smul, ofReal_one, mul_one,
    ofReal_sub]

/-- At `s = 0` the homotopy is constantly `1`: it is
`exp(2πi(1 − r) p) exp(2πi r p) = exp(2πi p) = 1`. -/
@[simp]
theorem bottHomotopy_zero_right {e p : 𝔸} (hp : IsIdempotentElem p) (r : ℝ) :
    bottHomotopy e p r 0 = 1 := by
  have h := bottLoop_mul_bottLoop_neg hp (-r)
  rw [neg_neg, ← bottLoop_one_sub, ← exp_smul_eq_bottLoop hp, ← exp_smul_eq_bottLoop hp] at h
  simpa [bottHomotopy_def, smul_smul] using h

/-- At `s = 1` the homotopy is constantly `1`. -/
@[simp]
theorem bottHomotopy_one_right {e : 𝔸} (he : IsIdempotentElem e) (p : 𝔸) (r : ℝ) :
    bottHomotopy e p r 1 = 1 := by
  simp [bottHomotopy_def, he.exp_two_pi_I_smul]

/-- Every value of the homotopy is invertible. -/
theorem isUnit_bottHomotopy [CompleteSpace 𝔸] (e p : 𝔸) (r s : ℝ) :
    IsUnit (bottHomotopy e p r s) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [bottHomotopy_def]
  exact (isUnit_exp _).mul (isUnit_exp _)

end TauCeti
