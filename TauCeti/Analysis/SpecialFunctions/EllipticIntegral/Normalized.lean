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
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Binomial

/-!
# The complete elliptic integrals of the first and second kind as power series

In the variable `x = k² / 16`, the normalized complete elliptic integrals of the first and second
kind are the Gauss hypergeometric functions

  `K₀(x) = ₂F₁(1/2, 1/2; 1; 16 x) = ∑ₙ C(2n, n)² xⁿ`  and  `E₀(x) = ₂F₁(-1/2, 1/2; 1; 16 x)`,

For `|k| < 1`, `(2/π) K(k) = K₀(k²/16)` and `(2/π) E(k) = E₀(k²/16)`
(DLMF 19.5.1, 19.5.2). Both are
defined through Mathlib's `ordinaryHypergeometric`; the series and analytic identities below
are proved on `‖16 x‖ < 1`, except that the second-kind series sums on `‖16 x‖ ≤ 1`
by absolute convergence (DLMF 15.2(i)). The segment integral is represented on the closed disc
by the Gauss series with lower parameter 2; at x = 1/16 it equals 1/(4π), so the second-kind
integral identity also holds there (DLMF 15.4.20). DLMF 19.5 uses the modulus `k`,
with `|k| < 1`; the
hypergeometric parameter is `k² = 16 x`.

DLMF 19.2(ii) specifies the principal branches of `K(k)` and `E(k)`, with modulus cuts
`(-∞, -1] ∪ [1, ∞)`; DLMF 15.2(i) specifies the hypergeometric principal branch with parameter
cut `[1, ∞)`. Under `k² = 16 x`, the latter cut becomes `[1/16, ∞)` in `x`. These classical
branches have analytic continuation beyond the series disc. The native functions here use
Mathlib's series-sum totalization, so no identification outside the proved series domains or
continuation across a cut is asserted.

On that disc, Gauss's equation for `K₀` gives the primitive
`∫₀ˣ K₀ = x (1 - 16 x) K₀′(x) / 4`. Equivalently, this is
`16 x (1 - 16 x) ₂F₁′(1/2, 1/2; 1; 16 x) / 4`, and the
contiguous relation DLMF 15.5.20 expresses `E₀` through `K₀` and its derivative. Together they give

  `E₀(x) = (1 - 16 x) K₀(x) + 8 ∫₀ˣ K₀(t) dt`,

the integral being taken along the straight segment from `0` to `x`.

## Main results

* `TauCeti.hasSum_centralBinom_sq_ellipticFirstKindK0`: `K₀(x) = ∑ₙ C(2n, n)² xⁿ`.
* `TauCeti.hasDerivAt_ellipticFirstKindK0Primitive`,
  `TauCeti.ellipticFirstKindK0Integral_eq_primitive`: the primitive of `K₀`.
* `TauCeti.ellipticSecondKindE0_eq_one_sub_mul_add_deriv`:
  `E₀(x) = (1 - 16 x) (K₀(x) + 2 x K₀′(x))`.
* `TauCeti.ellipticSecondKindE0_eq_one_sub_mul_add_integral`:
  `E₀(x) = (1 - 16 x) K₀(x) + 8 ∫₀ˣ K₀`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), no. 3, 627–702, §7.4.2 (arXiv:2109.09040v4, §7.4.2).
  The arXiv HTML uses
  parameter notation, defining `(2/π) E(λ) = ₂F₁(1/2, -1/2; 1; λ)`, rather than DLMF's
  modulus notation. Its parameter is `16 x`, not the modulus `k`. In that HTML the relation
  between `E` and the integral of `K` is printed as
  `(2/π) E(16x) = (16x - 1) (2/π) K(16x) - 8 ∫₀ˣ (2/π) K(16t) dt`, whose right-hand side is
  `-1` at `x = 0`, whereas its normalized `E` has value `1`; the sign of the whole right-hand
  side is reversed here. This verifies the versioned HTML formula, not a PDF printed page or
  an endpoint extension of the integral identity. The surrounding §7.4.2 paragraphs use theta
  constants without zeros on the upper half-plane and a theta quotient there, together with
  formal power series. They do not specify an analytic branch or integration path for this
  printed integral formula; the straight-segment integral here is a separate native definition.
* NIST *Digital Library of Mathematical Functions*, §§15.2, 19.2(ii), 15.5.20, 19.5.1 and 19.5.2.
-/

public section

open Complex
open scoped Topology

namespace TauCeti

open MeasureTheory

/-- The normalized complete elliptic integral of the first kind in the variable `x = k² / 16`,
`K₀(x) = ₂F₁(1/2, 1/2; 1; 16 x)`, the sum of its series on `‖16 x‖ < 1`. -/
noncomputable def ellipticFirstKindK0 (x : ℂ) : ℂ :=
  ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x)

/-- The defining formula of `TauCeti.ellipticFirstKindK0`. -/
theorem ellipticFirstKindK0_apply (x : ℂ) :
    ellipticFirstKindK0 x = ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x) := (rfl)

/-- `K₀(0) = 1`. -/
@[simp] theorem ellipticFirstKindK0_zero : ellipticFirstKindK0 0 = 1 := by
  norm_num [ellipticFirstKindK0_apply]

/-- The normalized complete elliptic integral of the second kind in the variable `x = k² / 16`,
`E₀(x) = ₂F₁(-1/2, 1/2; 1; 16 x)`, the sum of its series on `‖16 x‖ ≤ 1`. -/
noncomputable def ellipticSecondKindE0 (x : ℂ) : ℂ :=
  ₂F₁ (-1 / 2 : ℂ) (1 / 2) 1 (16 * x)

/-- The defining formula of `TauCeti.ellipticSecondKindE0`. -/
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

/-- On `‖16 x‖ ≤ 1`, `E₀(x)` is the sum of the absolutely convergent hypergeometric series
at `16 x`. The closed-disc condition uses `Re(c - a - b) = 1 > 0` (DLMF 15.2(i)). -/
theorem hasSum_ellipticSecondKindE0 {x : ℂ} (hx : ‖16 * x‖ ≤ 1) :
    HasSum
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (-1 / 2 : ℂ) (1 / 2) 1 n • (16 * x) ^ n)
      (ellipticSecondKindE0 x) := by
  have hs := Complex.summable_norm_gaussTerm_of_re_pos
    (a := (-1 / 2 : ℂ)) (b := 1 / 2) (c := 1) hx (by norm_num)
  have ht : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (-1 / 2 : ℂ) (1 / 2) 1 n • (16 * x) ^ n) := by
    simpa [ordinaryHypergeometricCoefficient_eq_div, smul_eq_mul] using hs.of_norm
  simpa only [ellipticSecondKindE0, ordinaryHypergeometric_eq_tsum,
    ordinaryHypergeometricCoefficient] using ht.hasSum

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

/-- `E₀` is analytic on `‖16 x‖ < 1`. -/
theorem analyticAt_ellipticSecondKindE0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    AnalyticAt ℂ ellipticSecondKindE0 x :=
  (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-1 / 2 : ℂ) (1 / 2) 1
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
so that its derivative is `K₀` (`TauCeti.hasDerivAt_ellipticFirstKindK0Primitive`). -/
noncomputable def ellipticFirstKindK0Primitive (x : ℂ) : ℂ :=
  (16 * x) * (1 - 16 * x) * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) / 4

/-- The defining formula of `TauCeti.ellipticFirstKindK0Primitive`. -/
theorem ellipticFirstKindK0Primitive_def (x : ℂ) :
    ellipticFirstKindK0Primitive x =
      (16 * x) * (1 - 16 * x) * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) / 4 := (rfl)

/-- On `‖16 x‖ < 1`, `TauCeti.ellipticFirstKindK0Primitive` has derivative `K₀(x)`. -/
theorem hasDerivAt_ellipticFirstKindK0Primitive {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasDerivAt ellipticFirstKindK0Primitive (ellipticFirstKindK0 x) x := by
  have hF : AnalyticAt ℂ (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
      (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  -- Gauss's equation `z (1 - z) F′′ + (1 - 2 z) F′ - F / 4 = 0` at `z = 16 x`
  have hreg (a b : ℂ) : regularizedGaussHGFun a b 1 = ₂F₁ a b 1 := by
    funext z
    simpa using (Gamma_mul_regularizedGaussHGFun (a := a) (b := b) (c := 1) (z := z)
      (fun j ↦ by exact_mod_cast (by omega : (1 : ℤ) ≠ -(j : ℤ))))
  have hode := Complex.regularizedGaussHGFun_ode (1 / 2) (1 / 2) 1 hx
  rw [hreg] at hode
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hode
  have hP : HasDerivAt (fun z : ℂ ↦ z * (1 - z) * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) z / 4)
      (₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x) / 16) (16 * x) := by
    convert ((((hasDerivAt_id' (16 * x)).fun_mul ((hasDerivAt_id' (16 * x)).const_sub 1)).fun_mul
      hF.deriv.differentiableAt.hasDerivAt).div_const 4) using 1
    linear_combination -hode / 4
  have hcomp := hP.comp x ((hasDerivAt_id' x).const_mul (16 : ℂ))
  convert hcomp using 1
  · funext y
    simp only [Function.comp_apply, ellipticFirstKindK0Primitive_def]
  · rw [ellipticFirstKindK0_apply]
    ring

/-- The complex segment integral `∫₀ˣ K₀`: the real parameter `t ∈ [0, 1]` traverses the
segment as `t x`. -/
noncomputable def ellipticFirstKindK0Integral (x : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, x * ellipticFirstKindK0 ((t : ℂ) * x)

/-- The defining formula of `TauCeti.ellipticFirstKindK0Integral`. -/
theorem ellipticFirstKindK0Integral_def (x : ℂ) :
    ellipticFirstKindK0Integral x = ∫ t : ℝ in 0..1, x * ellipticFirstKindK0 ((t : ℂ) * x) :=
  (rfl)

/-- The segment integral of `K₀` vanishes at the origin. -/
@[simp] theorem ellipticFirstKindK0Integral_zero : ellipticFirstKindK0Integral 0 = 0 := by
  simp [ellipticFirstKindK0Integral_def]

/-- The chosen primitive of `K₀` vanishes at the origin. -/
@[simp] theorem ellipticFirstKindK0Primitive_zero : ellipticFirstKindK0Primitive 0 = 0 := by
  simp [ellipticFirstKindK0Primitive_def]

/-- The segment `[0, x]` stays in the disc `‖16 ·‖ < 1` when its endpoint does. -/
private theorem norm_sixteen_real_mul_lt_one {x : ℂ} (hx : ‖16 * x‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖16 * ((t : ℂ) * x)‖ < 1 := by
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  rw [show (16 : ℂ) * ((t : ℂ) * x) = (t : ℂ) * (16 * x) by ring, norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
  calc
    t * ‖16 * x‖ ≤ 1 * ‖16 * x‖ := mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg _)
    _ < 1 := by simpa using hx

/-- On the native open analytic disc, the actual segment kernel is interval-integrable.
This is a sufficient condition, not a characterization of the maximal integrability domain. -/
theorem intervalIntegrable_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    IntervalIntegrable (fun t : ℝ ↦ x * ellipticFirstKindK0 ((t : ℂ) * x))
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact (continuousAt_const.mul
    (ContinuousAt.comp' (f := fun s : ℝ ↦ (s : ℂ) * x)
      (hasDerivAt_ellipticFirstKindK0 (norm_sixteen_real_mul_lt_one hx ht)).continuousAt
      (by fun_prop))).continuousWithinAt

/-- On `‖16 x‖ < 1`, the segment integral `∫₀ˣ K₀` is the primitive of Gauss's equation. -/
theorem ellipticFirstKindK0Integral_eq_primitive {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticFirstKindK0Integral x = ellipticFirstKindK0Primitive x := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ ellipticFirstKindK0Primitive ((s : ℂ) * x))
        (x * ellipticFirstKindK0 ((t : ℂ) * x)) t := by
    have h := ((hasDerivAt_ellipticFirstKindK0Primitive (norm_sixteen_real_mul_lt_one hx ht)).comp
      (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const x)).comp_ofReal
    convert h using 1
    · rfl
    · ring
  rw [ellipticFirstKindK0Integral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    (intervalIntegrable_ellipticFirstKindK0 hx)]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    ellipticFirstKindK0Primitive_def]
  ring

/-- On `‖16 x‖ < 1`, the derivative of the segment integral is `K₀`. -/
theorem hasDerivAt_ellipticFirstKindK0Integral {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasDerivAt ellipticFirstKindK0Integral (ellipticFirstKindK0 x) x := by
  have heq : ellipticFirstKindK0Integral =ᶠ[𝓝 x] ellipticFirstKindK0Primitive := by
    filter_upwards [(continuous_const.mul continuous_id).norm.continuousAt.eventually_lt
      continuousAt_const hx] with y hy
    exact ellipticFirstKindK0Integral_eq_primitive hy
  exact (hasDerivAt_ellipticFirstKindK0Primitive hx).congr_of_eventuallyEq heq

/-- On `‖16 x‖ < 1`, the second-kind series is determined by the first-kind series and its
derivative: `E₀(x) = (1 - 16 x) (K₀(x) + 2 x K₀′(x))`. This is the contiguous relation DLMF 15.5.20
for `₂F₁(1/2, 1/2; 1)`. -/
theorem ellipticSecondKindE0_eq_one_sub_mul_add_deriv {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticSecondKindE0 x =
      (1 - 16 * x) * (ellipticFirstKindK0 x + 2 * x * deriv ellipticFirstKindK0 x) := by
  have hreg (a b : ℂ) : regularizedGaussHGFun a b 1 = ₂F₁ a b 1 := by
    funext z
    simpa using (Gamma_mul_regularizedGaussHGFun (a := a) (b := b) (c := 1) (z := z)
      (fun j ↦ by exact_mod_cast (by omega : (1 : ℤ) ≠ -(j : ℤ))))
  have h := Complex.mul_one_sub_mul_deriv_regularizedGaussHGFun (1 / 2) (1 / 2) 1 hx
  simp only [hreg] at h
  rw [(hasDerivAt_ellipticFirstKindK0 hx).deriv, ellipticSecondKindE0_apply,
    ellipticFirstKindK0_apply, TauCeti.ordinaryHypergeometric_symm (-1 / 2 : ℂ) (1 / 2)]
  norm_num at h ⊢
  linear_combination -2 * h

private theorem coeff_one_eq_mul_two (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n =
      (n + 1) * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 2 n := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    rw [ordinaryHypergeometricCoefficient_add_one (1 / 2 : ℂ) (1 / 2) 1 n,
      ordinaryHypergeometricCoefficient_add_one (1 / 2 : ℂ) (1 / 2) 2 n, ih]
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    push_cast
    generalize ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 2 n = w
    field_simp [hn1, hn2, show (1 : ℂ) + n ≠ 0 by simpa [add_comm] using hn1,
      show (2 : ℂ) + n ≠ 0 by simpa [add_comm] using hn2]
    ring

private noncomputable abbrev term (x : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  x * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n * (16 * x) ^ n * (t : ℂ) ^ n

private theorem integral_term (x : ℂ) (n : ℕ) :
    (∫ t : ℝ in 0..1, term x n t) =
      x * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 2 n * (16 * x) ^ n := by
  have hp : (∫ t : ℝ in 0..1, (t : ℂ) ^ n) = 1 / (n + 1) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow]
    simp
  change (∫ t : ℝ in 0..1,
    (x * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n * (16 * x) ^ n) *
      (t : ℂ) ^ n) = _
  rw [intervalIntegral.integral_const_mul, hp, coeff_one_eq_mul_two]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

private theorem integral_norm_term (x : ℂ) (n : ℕ) :
    (∫ t : ℝ in 0..1, ‖term x n t‖) =
      ‖x‖ * ‖ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 2 n * (16 * x) ^ n‖ := by
  have heq : (∫ t : ℝ in 0..1, ‖term x n t‖) =
      ∫ t : ℝ in 0..1,
        ‖x * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n * (16 * x) ^ n‖ * t ^ n := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (show t ∈ Set.Icc (0 : ℝ) 1 by
      simpa only [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht).1
    simp [term, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, Nat.succ_ne_zero, ne_eq, not_false_eq_true, zero_pow, sub_zero]
  rw [coeff_one_eq_mul_two]
  simp only [norm_mul, norm_pow]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hc]
  field_simp


private theorem tsum_term (x : ℂ) (t : ℝ) :
    (∑' n : ℕ, term x n t) = x * ellipticFirstKindK0 ((t : ℂ) * x) := by
  rw [ellipticFirstKindK0_apply, ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  change x * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n *
    (16 * x) ^ n * (t : ℂ) ^ n = _
  simp only [mul_pow]
  ring

/-- On the closed series disc, the segment integral is the absolutely convergent Gauss series
with lower parameter 2 (DLMF §15.2(i)). -/
theorem ellipticFirstKindK0Integral_eq_hypergeometric (x : ℂ) (hx : ‖16 * x‖ ≤ 1) :
    ellipticFirstKindK0Integral x = x * ₂F₁ (1 / 2 : ℂ) (1 / 2) 2 (16 * x) := by
  have hs : Summable fun n : ℕ =>
      ‖ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 2 n * (16 * x) ^ n‖ := by
    simpa only [ordinaryHypergeometricCoefficient_eq_div] using
      Complex.summable_norm_gaussTerm_of_re_pos (a := (1 / 2 : ℂ))
        (b := (1 / 2 : ℂ)) (c := (2 : ℂ)) hx (by norm_num)
  have hi (n : ℕ) : IntervalIntegrable (term x n) volume 0 1 := by
    apply Continuous.intervalIntegrable
    change Continuous (fun t : ℝ =>
      x * ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n * (16 * x) ^ n * (t : ℂ) ^ n)
    fun_prop
  have hi' (n : ℕ) : Integrable (term x n) (volume.restrict (Set.Ioc 0 1)) := by
    simpa only [intervalIntegrable_iff, IntegrableOn,
      Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hi n
  have hn : Summable fun n : ℕ =>
      ∫ t : ℝ, ‖term x n t‖ ∂(volume.restrict (Set.Ioc 0 1)) := by
    have h := hs.mul_left ‖x‖
    simpa only [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      integral_norm_term] using h
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hi' hn
  simp_rw [tsum_term] at hsum
  have hval : HasSum (fun n : ℕ => x * (ordinaryHypergeometricCoefficient
      (1 / 2 : ℂ) (1 / 2) 2 n * (16 * x) ^ n))
      (x * ₂F₁ (1 / 2 : ℂ) (1 / 2) 2 (16 * x)) := by
    simpa only [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometricCoefficient,
      smul_eq_mul] using
      HasSum.mul_left x hs.of_norm.hasSum
  have hsum' : HasSum (fun n : ℕ => x *
      ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 2 n * (16 * x) ^ n)
      (ellipticFirstKindK0Integral x) := by
    simpa only [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      integral_term, ellipticFirstKindK0Integral_def] using hsum
  exact hsum'.unique (by simpa only [mul_assoc] using hval)

/-- The segment integral has the finite value 1/(4π) at its positive boundary endpoint
(DLMF 15.4.20). -/
theorem ellipticFirstKindK0Integral_one_div_sixteen :
    ellipticFirstKindK0Integral (1 / 16) = (1 / (4 * Real.pi) : ℂ) := by
  rw [ellipticFirstKindK0Integral_eq_hypergeometric (1 / 16) (by norm_num)]
  norm_num
  have hc : ∀ k : ℕ, (2 : ℂ) ≠ -k := by
    intro k hk
    have hr := congrArg Complex.re hk
    norm_num at hr
    have _hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [Complex.ordinaryHypergeometric_one hc (by norm_num)]
  norm_num
  have hg := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
  norm_num at hg
  rw [hg, Complex.Gamma_one_half_eq]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hp]
    norm_num
  field_simp
  linear_combination -16 * hpow
/-- The native second-kind endpoint has the finite value 2/π. -/
theorem ellipticSecondKindE0_one_div_sixteen :
    ellipticSecondKindE0 (1 / 16) = (2 / Real.pi : ℂ) := by
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -k := by
    intro k hk
    have hr := congrArg Complex.re hk
    norm_num at hr
    have _hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [ellipticSecondKindE0_apply]
  norm_num
  rw [Complex.ordinaryHypergeometric_one hc (by norm_num)]
  norm_num
  have hg := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
  norm_num at hg
  rw [hg, Complex.Gamma_one_half_eq]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hp]
    norm_num
  field_simp
  linear_combination -hpow

/-- **The second-kind integral identity**: on `‖16 x‖ < 1` or at `x = 1/16`,
`E₀(x) = (1 - 16 x) K₀(x) + 8 ∫₀ˣ K₀`, the integral being taken along the segment `[0, x]`. -/
theorem ellipticSecondKindE0_eq_one_sub_mul_add_integral {x : ℂ}
    (hx : ‖16 * x‖ < 1 ∨ x = 1 / 16) :
    ellipticSecondKindE0 x =
      (1 - 16 * x) * ellipticFirstKindK0 x + 8 * ellipticFirstKindK0Integral x := by
  rcases hx with hx | rfl
  · rw [ellipticSecondKindE0_eq_one_sub_mul_add_deriv hx,
      ellipticFirstKindK0Integral_eq_primitive hx, (hasDerivAt_ellipticFirstKindK0 hx).deriv,
      ellipticFirstKindK0Primitive_def]
    ring
  · rw [ellipticSecondKindE0_one_div_sixteen, ellipticFirstKindK0Integral_one_div_sixteen]
    norm_num
    ring

end TauCeti
