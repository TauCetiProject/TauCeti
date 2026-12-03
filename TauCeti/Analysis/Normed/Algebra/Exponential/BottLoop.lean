/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Bott loops of idempotents

The **positive Bott loop** of an element `e` of a normed complex algebra is
`f_e(t) = exp(2πit) e + (1 − e)` (`TauCeti.bottLoop`). For an idempotent `e` of a complete
algebra it is the exponential `exp (2πit e)` (`TauCeti.exp_smul_eq_bottLoop`, from
`IsIdempotentElem.exp_smul`); it starts and ends at `1`, is periodic and continuous, and
`f_e(t) f_e(−t) = 1` for every idempotent `e`. These loops are the ones the Bott map of operator
K-theory sends a projection to.

The exponential boundary of the cone extension is compared with the Bott map through the homotopy
`H(r, s) = exp(2πi[s e + (1 − r)(1 − s) p]) exp(2πi r (1 − s) p)` for idempotents `e` and `p`
(`TauCeti.bottHomotopy`), which is jointly continuous in `(r, s)`. Its four edges are
`exp(2πi(s e + (1 − s) p))` at `r = 0`, `f_e(s) f_p(s)⁻¹` at `r = 1`, and `1` at `s = 0` and
`s = 1`, and none of these identities assumes that `e` and `p` commute.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press,
  1998, §9.1 (the Bott map) and §9.3 (the exponential map and the Bott map).
-/

public section

noncomputable section

open Complex NormedSpace Real

namespace TauCeti

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The **positive Bott loop** `f_e(t) = exp(2πit) e + (1 − e)` of an element `e`, which for an
idempotent is `exp (2πit e)` (`TauCeti.exp_smul_eq_bottLoop`). -/
def bottLoop (e : 𝔸) (t : ℝ) : 𝔸 :=
  Complex.exp (2 * π * I * t) • e + (1 - e)

theorem bottLoop_def (e : 𝔸) (t : ℝ) :
    bottLoop e t = Complex.exp (2 * π * I * t) • e + (1 - e) :=
  (rfl)

/-- For an idempotent `e`, the Bott loop is the exponential `exp (2πit e)`. -/
theorem exp_smul_eq_bottLoop [CompleteSpace 𝔸] {e : 𝔸} (he : IsIdempotentElem e) (t : ℝ) :
    exp ((2 * π * I * t) • e) = bottLoop e t := by
  rw [he.exp_smul, bottLoop_def, Complex.exp_eq_exp_ℂ]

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
  -- `(a e + (1 - e)) (b e + (1 - e)) = a b e + (1 - e)` with `a b = 1`.
  have hab : Complex.exp (2 * π * I * ↑(-t)) * Complex.exp (2 * π * I * t) = 1 := by
    rw [← Complex.exp_add, ofReal_neg, mul_neg, neg_add_cancel, Complex.exp_zero]
  simp only [bottLoop_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, he.eq,
    he.mul_one_sub_self, he.one_sub_mul_self, he.one_sub.eq, smul_zero, smul_smul, hab, one_smul,
    add_zero, zero_add, add_sub_cancel]

/-- The Bott loop is continuous. -/
@[fun_prop]
theorem continuous_bottLoop (e : 𝔸) : Continuous (bottLoop e) := by
  simp only [funext (bottLoop_def e)]
  fun_prop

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
theorem bottHomotopy_one_left [CompleteSpace 𝔸] {e p : 𝔸} (he : IsIdempotentElem e)
    (hp : IsIdempotentElem p) (s : ℝ) : bottHomotopy e p 1 s = bottLoop e s * bottLoop p (-s) := by
  rw [← bottLoop_one_sub, ← exp_smul_eq_bottLoop he, ← exp_smul_eq_bottLoop hp, bottHomotopy_def]
  simp only [sub_self, zero_mul, zero_smul, add_zero, smul_smul, ofReal_one, mul_one,
    ofReal_sub]

/-- At `s = 0` the homotopy is constantly `1`: it is
`exp(2πi(1 − r) p) exp(2πi r p) = exp(2πi p) = 1`. -/
@[simp]
theorem bottHomotopy_zero_right [CompleteSpace 𝔸] {e p : 𝔸} (hp : IsIdempotentElem p) (r : ℝ) :
    bottHomotopy e p r 0 = 1 := by
  rw [bottHomotopy_def]
  simp only [ofReal_zero, zero_smul, zero_add, sub_zero, mul_one, smul_smul]
  rw [← exp_add_smul, ← mul_add, sub_add_cancel, mul_one, hp.exp_two_pi_I_smul]

/-- At `s = 1` the homotopy is constantly `1`. -/
@[simp]
theorem bottHomotopy_one_right [CompleteSpace 𝔸] {e : 𝔸} (he : IsIdempotentElem e) (p : 𝔸) (r : ℝ) :
    bottHomotopy e p r 1 = 1 := by
  simp [bottHomotopy_def, he.exp_two_pi_I_smul]

end TauCeti
