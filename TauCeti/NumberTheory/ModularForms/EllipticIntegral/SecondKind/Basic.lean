/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Binomial

/-!
# The complete elliptic integrals of the first and second kind as power series

In the variable `x = k² / 16`, the normalized complete elliptic integrals of the first and second
kind are the Gauss hypergeometric functions

  `K₀(x) = ₂F₁(1/2, 1/2; 1; 16 x) = ∑ₙ C(2n, n)² xⁿ`  and  `E₀(x) = ₂F₁(-1/2, 1/2; 1; 16 x)`,

so that `(2/π) K(k) = K₀(k²/16)` and `(2/π) E(k) = E₀(k²/16)` (DLMF 19.5.1, 19.5.2). Both are
defined through Mathlib's `ordinaryHypergeometric`; all statements are made on the disc of
convergence `‖16 x‖ < 1`, where they are sums of their series rather than junk values.

On that disc, Gauss's equation for `K₀` gives the primitive
`∫₀ˣ K₀ = 16 x (1 - 16 x) K₀′(16 x) / 4`, written with the derivative of `₂F₁` at `16 x`, and the
contiguous relation DLMF 15.5.19 expresses `E₀` through `K₀` and its derivative. Together they give

  `E₀(x) = (1 - 16 x) K₀(x) + 8 ∫₀ˣ K₀(t) dt`,

the integral being taken along the straight segment from `0` to `x`.

## Main results

* `TauCeti.ModularForm.hasSum_centralBinom_sq_ellipticFirstKindK0`: `K₀(x) = ∑ₙ C(2n, n)² xⁿ`.
* `TauCeti.ModularForm.hasDerivAt_ellipticFirstKindPrimitive`,
  `TauCeti.ModularForm.ellipticFirstKindIntegral_eq_primitive`: the primitive of `K₀`.
* `TauCeti.ModularForm.ellipticSecondKindE0_eq_one_sub_mul_add_deriv`:
  `E₀(x) = (1 - 16 x) (K₀(x) + 2 x K₀′(x))`.
* `TauCeti.ModularForm.ellipticSecondKindE0_eq_one_sub_mul_add_integral`:
  `E₀(x) = (1 - 16 x) K₀(x) + 8 ∫₀ˣ K₀`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), no. 3, 627–702, §7.4.2 (arXiv:2109.09040v4, §7.4.2). There the
  relation between `E` and the integral of `K` is printed as
  `(2/π) E(16x) = (16x - 1) (2/π) K(16x) - 8 ∫₀ˣ (2/π) K(16t) dt`, whose right-hand side is
  `-1` at `x = 0`; the sign of the whole right-hand side is reversed here.
* NIST *Digital Library of Mathematical Functions*, 15.5.19, 19.5.1 and 19.5.2.
-/

public section

open Complex

namespace TauCeti.ModularForm

/-- The normalized complete elliptic integral of the first kind in the variable `x = k² / 16`,
`K₀(x) = ₂F₁(1/2, 1/2; 1; 16 x)`, the sum of its series on `‖16 x‖ < 1`. -/
noncomputable def ellipticFirstKindK0 (x : ℂ) : ℂ :=
  ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x)

/-- The defining formula of `TauCeti.ModularForm.ellipticFirstKindK0`. -/
theorem ellipticFirstKindK0_apply (x : ℂ) :
    ellipticFirstKindK0 x = ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x) := (rfl)

/-- `K₀(0) = 1`. -/
@[simp] theorem ellipticFirstKindK0_zero : ellipticFirstKindK0 0 = 1 := by
  norm_num [ellipticFirstKindK0_apply]

/-- The normalized complete elliptic integral of the second kind in the variable `x = k² / 16`,
`E₀(x) = ₂F₁(-1/2, 1/2; 1; 16 x)`, the sum of its series on `‖16 x‖ < 1`. -/
noncomputable def ellipticSecondKindE0 (x : ℂ) : ℂ :=
  ₂F₁ (-1 / 2 : ℂ) (1 / 2) 1 (16 * x)

/-- The defining formula of `TauCeti.ModularForm.ellipticSecondKindE0`. -/
theorem ellipticSecondKindE0_apply (x : ℂ) :
    ellipticSecondKindE0 x = ₂F₁ (-1 / 2 : ℂ) (1 / 2) 1 (16 * x) := (rfl)

/-- `E₀(0) = 1`. -/
@[simp] theorem ellipticSecondKindE0_zero : ellipticSecondKindE0 0 = 1 := by
  norm_num [ellipticSecondKindE0_apply]

/-- On `‖16 x‖ < 1`, `K₀(x)` is the sum of the hypergeometric series at `16 x`. -/
theorem hasSum_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasSum
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n • (16 * x) ^ n)
      (ellipticFirstKindK0 x) :=
  TauCeti.hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 hx

/-- On `‖16 x‖ < 1`, `E₀(x)` is the sum of the hypergeometric series at `16 x`. -/
theorem hasSum_ellipticSecondKindE0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasSum
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (-1 / 2 : ℂ) (1 / 2) 1 n • (16 * x) ^ n)
      (ellipticSecondKindE0 x) :=
  TauCeti.hasSum_ordinaryHypergeometric (-1 / 2 : ℂ) (1 / 2) 1 hx

/-- **The central binomial series**: on `‖16 x‖ < 1`, `K₀(x) = ∑ₙ C(2n, n)² xⁿ`. -/
theorem hasSum_centralBinom_sq_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasSum (fun n : ℕ ↦ (n.centralBinom : ℂ) ^ 2 * x ^ n) (ellipticFirstKindK0 x) := by
  have h := TauCeti.hasSum_multichoose_sq_mul_pow (a := (2 : ℂ)⁻¹) hx
  convert h using 1
  · funext n
    rw [TauCeti.Ring.multichoose_inv_two]
    field_simp
    rw [show ((4 : ℂ) ^ n) ^ 2 = 16 ^ n by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num,
      mul_pow]
    ring
  · norm_num [ellipticFirstKindK0_apply]

/-- `K₀` is analytic on `‖16 x‖ < 1`. -/
theorem analyticAt_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    AnalyticAt ℂ ellipticFirstKindK0 x :=
  (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
    (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)).comp (by fun_prop)

/-- On `‖16 x‖ < 1`, the derivative of `K₀` at `x` is `16 · ₂F₁′(1/2, 1/2; 1; 16 x)`. -/
theorem hasDerivAt_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasDerivAt ellipticFirstKindK0 (16 * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x)) x := by
  have hF : HasDerivAt (₂F₁ (1 / 2 : ℂ) (1 / 2) 1)
      (deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x)) (16 * x) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
      (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)).differentiableAt.hasDerivAt
  convert hF.comp x (hasDerivAt_const_mul (x := x) (16 : ℂ)) using 1
  · funext y
    rw [ellipticFirstKindK0_apply, Function.comp_apply]
  · ring

/-- The primitive of `K₀` furnished by Gauss's equation:
`x ↦ 16 x (1 - 16 x) ₂F₁′(1/2, 1/2; 1; 16 x) / 4`, the hypergeometric Euler operator normalized
so that its derivative is `K₀` (`TauCeti.ModularForm.hasDerivAt_ellipticFirstKindPrimitive`). -/
noncomputable def ellipticFirstKindPrimitive (x : ℂ) : ℂ :=
  (16 * x) * (1 - 16 * x) * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) / 4

/-- The defining formula of `TauCeti.ModularForm.ellipticFirstKindPrimitive`. -/
theorem ellipticFirstKindPrimitive_def (x : ℂ) :
    ellipticFirstKindPrimitive x =
      (16 * x) * (1 - 16 * x) * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) / 4 := (rfl)

/-- On `‖16 x‖ < 1`, `TauCeti.ModularForm.ellipticFirstKindPrimitive` has derivative `K₀(x)`. -/
theorem hasDerivAt_ellipticFirstKindPrimitive {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasDerivAt ellipticFirstKindPrimitive (ellipticFirstKindK0 x) x := by
  have hF : AnalyticAt ℂ (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
      (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  -- Gauss's equation `z (1 - z) F′′ + (1 - 2 z) F′ - F / 4 = 0` at `z = 16 x`
  have hode := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one (1 / 2 : ℂ) (1 / 2) 1
    (fun k h ↦ Nat.cast_add_one_ne_zero k (by linear_combination h)) hx
  have hP : HasDerivAt (fun z : ℂ ↦ z * (1 - z) * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) z / 4)
      (₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x) / 16) (16 * x) := by
    convert ((((hasDerivAt_id' (16 * x)).fun_mul ((hasDerivAt_id' (16 * x)).const_sub 1)).fun_mul
      hF.deriv.differentiableAt.hasDerivAt).div_const 4) using 1
    linear_combination -hode / 4
  have hcomp := hP.comp x ((hasDerivAt_id' x).const_mul (16 : ℂ))
  convert hcomp using 1
  · funext y
    simp only [Function.comp_apply, ellipticFirstKindPrimitive_def]
  · rw [ellipticFirstKindK0_apply]
    ring

/-- The complex segment integral `∫₀ˣ K₀`: the real parameter `t ∈ [0, 1]` traverses the
segment as `t x`. -/
noncomputable def ellipticFirstKindIntegral (x : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, x * ellipticFirstKindK0 ((t : ℂ) * x)

/-- The defining formula of `TauCeti.ModularForm.ellipticFirstKindIntegral`. -/
theorem ellipticFirstKindIntegral_def (x : ℂ) :
    ellipticFirstKindIntegral x = ∫ t : ℝ in 0..1, x * ellipticFirstKindK0 ((t : ℂ) * x) :=
  (rfl)

/-- The segment `[0, x]` stays in the disc `‖16 ·‖ < 1` when its endpoint does. -/
private theorem norm_sixteen_real_mul_lt_one {x : ℂ} (hx : ‖16 * x‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖16 * ((t : ℂ) * x)‖ < 1 := by
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  rw [show (16 : ℂ) * ((t : ℂ) * x) = (t : ℂ) * (16 * x) by ring, norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
  calc
    t * ‖16 * x‖ ≤ 1 * ‖16 * x‖ := mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg _)
    _ < 1 := by simpa using hx

/-- On `‖16 x‖ < 1`, the segment integral `∫₀ˣ K₀` is the primitive of Gauss's equation. -/
theorem ellipticFirstKindIntegral_eq_primitive {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticFirstKindIntegral x = ellipticFirstKindPrimitive x := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ ellipticFirstKindPrimitive ((s : ℂ) * x))
        (x * ellipticFirstKindK0 ((t : ℂ) * x)) t := by
    have h := ((hasDerivAt_ellipticFirstKindPrimitive (norm_sixteen_real_mul_lt_one hx ht)).comp
      (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const x)).comp_ofReal
    convert h using 1
    · rfl
    · ring
  have hf : ContinuousOn (fun s : ℝ ↦ x * ellipticFirstKindK0 ((s : ℂ) * x))
      (Set.uIcc (0 : ℝ) 1) := fun t ht ↦
    (continuousAt_const.mul (ContinuousAt.comp' (f := fun s : ℝ ↦ (s : ℂ) * x)
      (hasDerivAt_ellipticFirstKindK0 (norm_sixteen_real_mul_lt_one hx ht)).continuousAt
      (by fun_prop))).continuousWithinAt
  rw [ellipticFirstKindIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    hf.intervalIntegrable]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    ellipticFirstKindPrimitive_def]
  ring

/-- On `‖16 x‖ < 1`, the second-kind series is determined by the first-kind series and its
derivative: `E₀(x) = (1 - 16 x) (K₀(x) + 2 x K₀′(x))`. This is the contiguous relation DLMF 15.5.19
for `₂F₁(1/2, 1/2; 1)`. -/
theorem ellipticSecondKindE0_eq_one_sub_mul_add_deriv {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticSecondKindE0 x =
      (1 - 16 * x) * (ellipticFirstKindK0 x + 2 * x * deriv ellipticFirstKindK0 x) := by
  have h := Complex.mul_one_sub_mul_deriv_ordinaryHypergeometric (1 / 2) (1 / 2)
    (c := 1) (fun j ↦ by exact_mod_cast (by omega : (1 : ℤ) ≠ -(j : ℤ))) hx
  rw [(hasDerivAt_ellipticFirstKindK0 hx).deriv, ellipticSecondKindE0_apply,
    ellipticFirstKindK0_apply, TauCeti.ordinaryHypergeometric_symm (-1 / 2 : ℂ) (1 / 2)]
  norm_num at h ⊢
  linear_combination -2 * h

/-- **The second-kind integral identity**: on `‖16 x‖ < 1`,
`E₀(x) = (1 - 16 x) K₀(x) + 8 ∫₀ˣ K₀`, the integral being taken along the segment `[0, x]`. -/
theorem ellipticSecondKindE0_eq_one_sub_mul_add_integral {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticSecondKindE0 x =
      (1 - 16 * x) * ellipticFirstKindK0 x + 8 * ellipticFirstKindIntegral x := by
  rw [ellipticSecondKindE0_eq_one_sub_mul_add_deriv hx,
    ellipticFirstKindIntegral_eq_primitive hx, (hasDerivAt_ellipticFirstKindK0 hx).deriv,
    ellipticFirstKindPrimitive_def]
  ring

end TauCeti.ModularForm
