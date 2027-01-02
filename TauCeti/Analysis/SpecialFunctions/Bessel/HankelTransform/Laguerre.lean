/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Gaussian

/-!
# The Laguerre functions are eigenfunctions of the Hankel transform

For complex `ν` with `Re ν > −1`, the Hankel transform of order `ν`,
`(H_ν φ)(λ) = ∫₀^∞ φ(x) J_ν(λ x) x dx`, carries the Laguerre function
`x ↦ x^ν e^{−x²/2} L_k^{(ν)}(x²)` to `(−1)^k` times itself:

```text
H_ν(x^ν e^{−x²/2} L_k^{(ν)}(x²))(λ) = (−1)^k λ^ν e^{−λ²/2} L_k^{(ν)}(λ²)
```

for every real `λ`, with the principal powers; for real `ν > −1` and `λ ≥ 0` all of it is real.
At zero, Mathlib gives `0^ν` and `J_ν(0)` the value `1` if `ν = 0` and `0` otherwise.

Expanding `L_k^{(ν)}(x²)` by its coefficients `cⱼ`, the transform is a finite combination of the
Gaussian moments `∫₀^∞ J_ν(λ x) e^{−x²/2} x^{ν+2j+1} dx = 2ʲ j! λ^ν e^{−λ²/2} L_j^{(ν)}(λ²/2)`
(`Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre` at `b = 1/2`), and the identity
`∑ⱼ cⱼ j! 2ʲ L_j^{(ν)}(y/2) = (−1)^k L_k^{(ν)}(y)` (DLMF 18.18.12 at `λ = 2`,
`Polynomial.sum_coeff_laguerre_mul_eval_laguerre`) sums them.

## Main results

* `TauCeti.integrableOn_hankelIntegrand_cpow_mul_exp_mul_eval_laguerre` and
  `TauCeti.integrableOn_hankelIntegrand_laguerre`: absolute convergence for complex and real order.
* `TauCeti.hankelTransform_cpow_mul_exp_mul_eval_laguerre`: the Laguerre functions are
  eigenfunctions of `H_ν` with eigenvalues `(−1)^k`, for complex order.
* `TauCeti.hankelTransform_laguerre`: the same for real order `ν > −1` and `λ ≥ 0`, with the real
  Laguerre function.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §10.2.6 (14)–(16), p. 188.
* NIST Digital Library of Mathematical Functions, equations 10.22.51 and 18.18.12,
  <https://dlmf.nist.gov/10.22.E51>, <https://dlmf.nist.gov/18.18.E12>.
* B. Braams, `lean-SFVK`, file `SFVK/MotionGroups/Hankel.lean` (`hankelTransform_laguerre`),
  <https://github.com/bjbraams/lean-SFVK>, and B. Braams, `lean-DLMF`, file
  `DLMF/OrthogonalPolynomials/Integrals/LaguerreHankel.lean`
  (`integral_laguerreExtended_hankel`), <https://github.com/bjbraams/lean-DLMF>: both proofs
  expand into moments and apply the dilation-two identity. Here we integrate in `t` instead of
  `t²` and prove the finite identity by comparing coefficients over a rational algebra.
-/

public section

noncomputable section

open Complex MeasureTheory Set Polynomial
open scoped Nat

namespace TauCeti

/-- The Hankel integrand of the Laguerre function `x^ν e^{−x²/2} L_k^{(ν)}(x²)` at a real point
`r`, expanded by the coefficients `cⱼ` of `L_k^{(ν)}` into the Gaussian moment integrands
`J_ν(λ r) e^{−r²/2} r^{ν+2j+1}`. -/
private theorem hankelIntegrand_laguerre_eq_sum (ν : ℂ) (k : ℕ) (lam r : ℝ) :
    (r : ℂ) ^ ν * Real.exp (-r ^ 2 / 2) * (laguerre ν k).eval ((r : ℂ) ^ 2) *
        besselJ ν (lam * r) * r =
      ∑ j ∈ Finset.range (k + 1), (laguerre ν k).coeff j *
        (besselJ ν (lam * r) * cexp (-(1 / 2) * (r : ℂ) ^ 2) * (r : ℂ) ^ (ν + 2 * j + 1)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · -- At `r = 0` both sides vanish: `J_ν(0) = 0` unless `ν = 0`, and then `0^{2j+1} = 0`.
    rw [Finset.sum_eq_zero fun j _ ↦ ?_, ofReal_zero, mul_zero]
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [ofReal_zero, zero_cpow (by norm_cast)]
      simp
    · simp [besselJ_zero, hν]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_laguerre_le ν k)), Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (r : ℂ) ^ (ν + 2 * j + 1) = (r : ℂ) ^ ν * ((r : ℂ) ^ 2) ^ j * r := by
    rw [cpow_add _ _ hr0, cpow_add _ _ hr0, cpow_one, ← pow_mul, ← cpow_natCast]
    push_cast
    ring_nf
  rw [hpow, show -r ^ 2 / 2 = -(1 / 2) * r ^ 2 by ring, ofReal_exp]
  push_cast
  ring

/-- The Hankel integral of the complex Laguerre function converges absolutely for
`Re ν > −1` at every real frequency. -/
theorem integrableOn_hankelIntegrand_cpow_mul_exp_mul_eval_laguerre {ν : ℂ} (hν : -1 < ν.re)
    (k : ℕ) (lam : ℝ) :
    IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ ν * Real.exp (-r ^ 2 / 2) *
      (laguerre ν k).eval ((r : ℂ) ^ 2) * besselJ ν (lam * r) * r) (Ioi 0) := by
  simp_rw [hankelIntegrand_laguerre_eq_sum]
  exact integrable_finsetSum _ fun j _ ↦
    (integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_two_mul_natCast_add_one
      (lam : ℂ) (by norm_num) (by linarith [j.cast_nonneg (α := ℝ)])).const_mul _

private theorem ofReal_laguerreFunction (ν : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ ν * Real.exp (-x ^ 2 / 2) * (laguerre ν k).eval (x ^ 2) : ℝ) : ℂ) =
      (x : ℂ) ^ (ν : ℂ) * Real.exp (-x ^ 2 / 2) * (laguerre (ν : ℂ) k).eval ((x : ℂ) ^ 2) := by
  rw [← ofReal_pow, ← ofReal_cpow hx, ofReal_mul, ofReal_mul]
  exact congrArg (_ * ·) (ofRealHom.eval_laguerre_map ν (x ^ 2) k).symm

/-- The Hankel integral of the real Laguerre function converges absolutely for
`ν > −1` at every real frequency. -/
theorem integrableOn_hankelIntegrand_laguerre {ν : ℝ} (hν : -1 < ν) (k : ℕ) (lam : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ((r ^ ν * Real.exp (-r ^ 2 / 2) *
      (laguerre ν k).eval (r ^ 2) : ℝ) : ℂ) * besselJ ν (lam * r) * r) (Ioi 0) := by
  refine (integrableOn_hankelIntegrand_cpow_mul_exp_mul_eval_laguerre
    (ν := ν) hν k lam).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  simp only [ofReal_laguerreFunction ν k (mem_Ioi.mp hr).le]

/-- **The Laguerre functions are eigenfunctions of the Hankel transform**, for complex order: for
`Re ν > −1`, `k ∈ ℕ` and every real `λ`, with the principal powers,
`H_ν(x^ν e^{−x²/2} L_k^{(ν)}(x²))(λ) = (−1)^k λ^ν e^{−λ²/2} L_k^{(ν)}(λ²)`. -/
theorem hankelTransform_cpow_mul_exp_mul_eval_laguerre {ν : ℂ} (hν : -1 < ν.re) (k : ℕ)
    (lam : ℝ) :
    hankelTransform ν
        (fun x ↦ (x : ℂ) ^ ν * Real.exp (-x ^ 2 / 2) * (laguerre ν k).eval ((x : ℂ) ^ 2)) lam =
      (-1) ^ k * (lam : ℂ) ^ ν * Real.exp (-lam ^ 2 / 2) * (laguerre ν k).eval ((lam : ℂ) ^ 2) := by
  have hνj (j : ℕ) : -1 < ν.re + j := by linarith [j.cast_nonneg (α := ℝ)]
  -- The Gaussian moments at `b = 1/2`: `∫₀^∞ J_ν(λt) e^{−t²/2} t^{ν+2j+1} dt`.
  have hmom (j : ℕ) : ∫ t in Ioi (0 : ℝ),
      besselJ ν (lam * t) * cexp (-(1 / 2) * (t : ℂ) ^ 2) * (t : ℂ) ^ (ν + 2 * j + 1) =
        j ! * 2 ^ j * ((lam : ℂ) ^ ν * Real.exp (-lam ^ 2 / 2)) *
          (laguerre ν j).eval ((lam : ℂ) ^ 2 / 2) := by
    rw [integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre (lam : ℂ) (by norm_num) (hνj j),
      ofReal_exp]
    norm_num [neg_div, div_pow]
    field_simp
    simp
  rw [hankelTransform_def, setIntegral_congr_fun measurableSet_Ioi fun r _ ↦
      hankelIntegrand_laguerre_eq_sum ν k lam r,
    integral_finsetSum _ fun j _ ↦
      (integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_two_mul_natCast_add_one
        (lam : ℂ) (by norm_num) (hνj j)).const_mul _]
  simp only [integral_const_mul, hmom]
  -- The finite identity DLMF 18.18.12 at dilation two.
  have h := sum_coeff_laguerre_mul_eval_laguerre ν 2 ((lam : ℂ) ^ 2 / 2) k
  rw [show 2 * ((lam : ℂ) ^ 2 / 2) = (lam : ℂ) ^ 2 by ring,
    show (1 : ℂ) - 2 = -1 by norm_num] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hs : (-1 : ℂ) ^ k * ((-1) ^ j * (-1) ^ (k - j)) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      TauCeti.neg_one_pow_mul_neg_one_pow]
  rw [neg_pow (2 : ℂ)]
  apply Eq.trans (mul_one _).symm
  conv_lhs => rhs; rw [← hs]
  ring

/-- **The Laguerre functions are eigenfunctions of the Hankel transform** (Vilenkin–Klimyk Vol. 2
§10.2.6 (16), p. 188): for real `ν > −1`, `k ∈ ℕ` and real `λ ≥ 0`,
`H_ν(x^ν e^{−x²/2} L_k^{(ν)}(x²))(λ) = (−1)^k λ^ν e^{−λ²/2} L_k^{(ν)}(λ²)`. -/
theorem hankelTransform_laguerre {ν : ℝ} (hν : -1 < ν) (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    hankelTransform ν
        (fun x => ((x ^ ν * Real.exp (-x ^ 2 / 2) * (laguerre ν k).eval (x ^ 2) : ℝ) : ℂ)) lam =
      (((-1) ^ k * lam ^ ν * Real.exp (-lam ^ 2 / 2) * (laguerre ν k).eval (lam ^ 2) : ℝ) : ℂ) := by
  have hfun : (fun x : ℝ ↦ ((x ^ ν * Real.exp (-x ^ 2 / 2) * (laguerre ν k).eval (x ^ 2) : ℝ) : ℂ))
      =ᵐ[volume.restrict (Ioi 0)] fun x ↦
        (x : ℂ) ^ (ν : ℂ) * Real.exp (-x ^ 2 / 2) * (laguerre (ν : ℂ) k).eval ((x : ℂ) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact ofReal_laguerreFunction ν k hx.le
  rw [hankelTransform_congr_ae _ hfun, hankelTransform_cpow_mul_exp_mul_eval_laguerre
    (by simpa using hν) k lam, mul_assoc ((-1 : ℝ) ^ k), mul_assoc ((-1 : ℝ) ^ k),
    ofReal_mul, ofReal_laguerreFunction ν k hlam]
  push_cast
  ring

end TauCeti
