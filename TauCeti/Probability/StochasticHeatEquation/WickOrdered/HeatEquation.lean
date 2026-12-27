/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PDE.HeatKernel.Planar
public import TauCeti.Probability.StochasticHeatEquation.WickOrdered.Duhamel
-- For the instance that Lebesgue measure on `ℝ × ℝ` is a Haar measure, hence right invariant.
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChapmanKolmogorov

/-!
# Wick-ordered stochastic heat equations

We define the Wick-ordered mild solutions, over the times `(0, T]` and with a finite initial measure
`ς`, of two stochastic heat equations with multiplicative noise:

* the **planar equation** `∂ₜ u = ½ (α ∂₁² + ∂₂²) u + β u ξ`, where `ξ` is white noise on `ℝ²` that
  does not depend on time;
* the **one-dimensional equation** `∂ₜ u = ½ ∂ₓ² u + β u ξ`, where `ξ` is white noise on space-time
  `ℝ × ℝ`, time first.

Points `(x, t)` of the solutions are written space first. In both equations the stochastic integral
is the Skorokhod integral in `L¹` form, for an orthonormal basis of bounded functions. The product
`u ξ` is therefore Wick-ordered: the mean of a solution is the heat flow of `ς`
(`TauCeti.IsWickMildSolution.ae_integral_eq`), for every coupling `β`.

The heat kernel of `∂ₜ = ½ ∂ₓ²` on the line is Mathlib's `gaussianPDFReal 0 t.toNNReal`, the density
of the centred Gaussian law of variance `t`; the planar kernel `TauCeti.planarHeatKernel α t` is a
product of two such densities.

## Main definitions

* `TauCeti.IsPlanarWickMildSolution P W b α β T ς u`: `u` solves the planar equation.
* `TauCeti.IsSpaceTimeWickMildSolution P W b β T ς u`: `u` solves the one-dimensional equation.

## Main results

* `TauCeti.isWickIntegrand_duhamelIntegral_planarHeatKernel` and
  `TauCeti.isWickIntegrand_duhamelIntegrand_gaussianPDFReal`: the integrands of the two equations
  satisfy the assumptions of the general theory. In particular being a solution depends only on the
  class in `L¹` (`TauCeti.IsWickMildSolution.congr_ae`).
* `TauCeti.IsPlanarWickMildSolution.add_initial`, `TauCeti.IsSpaceTimeWickMildSolution.add_initial`,
  `TauCeti.IsPlanarWickMildSolution.smul_initial` and
  `TauCeti.IsSpaceTimeWickMildSolution.smul_initial`: solutions are linear in the initial measure.
* `TauCeti.memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel` and
  `TauCeti.memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal`: the integrands of the heat flow
  of a finite measure are square integrable.
* `TauCeti.IsIsonormal.isPlanarWickMildSolution_coupling_zero` and
  `TauCeti.IsIsonormal.isSpaceTimeWickMildSolution_coupling_zero`: for `β = 0` the heat flow of the
  initial measure is a solution, for every finite initial measure. It is the only one, by
  `TauCeti.IsWickMildSolution.ae_eq_of_coupling_zero`.

## References

* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*,
  Duke Math. J. 174 (2025), arXiv:2210.13607, Definitions 1 and 34.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

open WickOrdered

/-- A mass that is at most `1` at all times is integrable over `(0, T]`. -/
private theorem lintegral_Ioc_ne_top_of_le_one {f : ℝ → ℝ≥0∞} {T : ℝ} (hf : ∀ t, f t ≤ 1) :
    ∫⁻ t in Ioc 0 T, f t ≠ ∞ :=
  ((lintegral_mono hf).trans_lt (by simp)).ne

/-- The arcsine weight `(s (t - s))^(-1/2)` is integrable over `(0, t)`. -/
private theorem lintegral_Ioo_inv_sqrt_ne_top {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (√(s * (t - s)))⁻¹ ≠ ∞ := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
    (intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := 0) (b := t))
  simpa only [sub_zero, one_div] using h.lintegral_lt_top.ne

/-! ### The planar equation -/

section Planar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))} {α β T : ℝ} {ς ς' : Measure (ℝ × ℝ)}
  {u v : (ℝ × ℝ) × ℝ → Ω → ℝ}

/-- **The planar Wick-ordered heat equation** `∂ₜ u = ½ (α ∂₁² + ∂₂²) u + β u ξ` on the times
`(0, T]`, with initial measure `ς` and white noise `W` on `ℝ²`: the integrable random field `u`, a
functional of the noise, satisfies for almost every `(x, t)`

`u (x, t) = ∫ q t (x - y) dς(y) + β ∫ (∫₀ᵗ q (t - s) (x - y) u (y, s) ds) dW(y)` almost surely,

where `q` is `TauCeti.planarHeatKernel α` and the integral against `W` is the Skorokhod integral for
the orthonormal basis `b` of bounded functions. The equation is meant for `α > 0`, `T > 0` and a
finite measure `ς`. -/
abbrev IsPlanarWickMildSolution (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (α β T : ℝ) (ς : Measure (ℝ × ℝ))
    (u : (ℝ × ℝ) × ℝ → Ω → ℝ) : Prop :=
  IsWickMildSolution P W b ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc 0 T)))
    (duhamelIntegral (planarHeatKernel α)) β (kernelFlow (planarHeatKernel α) ς) u

/-- The integrand of the planar equation satisfies the assumptions of the general theory. -/
theorem isWickIntegrand_duhamelIntegral_planarHeatKernel [SFinite P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (α T : ℝ) :
    IsWickIntegrand P W ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc 0 T)))
      (duhamelIntegral (planarHeatKernel α)) :=
  isWickIntegrand_duhamelIntegral (by fun_prop)
    (lintegral_Ioc_ne_top_of_le_one (lintegral_eNorm_planarHeatKernel_le_one α)) W

/-- Solutions of the planar equation for the same noise and basis add, together with their initial
measures. -/
theorem IsPlanarWickMildSolution.add_initial [SFinite P] [IsFiniteMeasure ς] [IsFiniteMeasure ς']
    (hW : ∀ n, Measurable (W (b n))) (hu : IsPlanarWickMildSolution P W b α β T ς u)
    (hv : IsPlanarWickMildSolution P W b α β T ς' v) :
    IsPlanarWickMildSolution P W b α β T (ς + ς') fun z ω ↦ u z ω + v z ω := by
  have h := IsWickMildSolution.add (isWickIntegrand_duhamelIntegral_planarHeatKernel W α T) hW hu hv
  rwa [← funext fun z ↦ kernelFlow_add_measure
    (integrable_planarHeatKernel_const_sub ς α z.2 z.1)
    (integrable_planarHeatKernel_const_sub ς' α z.2 z.1)] at h

/-- Multiplying a solution of the planar equation by `c ≥ 0` multiplies its initial measure by
`c`. -/
theorem IsPlanarWickMildSolution.smul_initial
    (hu : IsPlanarWickMildSolution P W b α β T ς u) (c : ℝ≥0) :
    IsPlanarWickMildSolution P W b α β T (c • ς) fun z ω ↦ c * u z ω := by
  have h := IsWickMildSolution.const_mul (duhamelIntegral_const_mul _) hu c
  rwa [← funext (kernelFlow_smul_measure _ c ς)] at h

/-- **The Duhamel integral of the planar heat flow is square integrable**, at every point and for
every finite initial measure. With the integrability of
`TauCeti.WickOrdered.ae_integrable_duhamelIntegral_kernelFlow` this makes it a deterministic
integrand of the Skorokhod integral. -/
theorem memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel (α : ℝ) (ς : Measure (ℝ × ℝ))
    [IsFiniteMeasure ς] (z : (ℝ × ℝ) × ℝ) :
    MemLp (duhamelIntegral (planarHeatKernel α) (kernelFlow (planarHeatKernel α) ς) z) 2 := by
  rcases le_or_gt α 0 with hα | hα
  · simp [funext (duhamelIntegral_def _ _ z), planarHeatKernel_eq_zero_of_coeff_nonpos hα]
  rcases le_or_gt z.2 0 with hz | hz
  · simp [duhamelIntegral_eq_zero_of_time_nonpos hz]
  let A (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((4 * π * c)⁻¹ * (√(π * (c * z.2)))⁻¹)
  let a (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (√(s * (z.2 - s)))⁻¹
  refine memLp_two_duhamelIntegral_kernelFlow (by fun_prop)
    (N := fun s ↦ A α * a s * (A 1 * a s)) (fun s _ w ↦ ?_) ?_
  · have hm (c x w : ℝ) : Measurable fun y ↦
        ‖gaussianPDFReal 0 (c * (z.2 - s)).toNNReal (x - y) *
          gaussianPDFReal 0 (c * s).toNNReal (y - w)‖ₑ ^ 2 := by
      fun_prop
    have h (y : ℝ × ℝ) :
        ‖planarHeatKernel α (z.2 - s) (z.1 - y) * planarHeatKernel α s (y - w)‖ₑ ^ 2 =
          ‖gaussianPDFReal 0 (α * (z.2 - s)).toNNReal (z.1.1 - y.1) *
              gaussianPDFReal 0 (α * s).toNNReal (y.1 - w.1)‖ₑ ^ 2 *
            ‖gaussianPDFReal 0 (1 * (z.2 - s)).toNNReal (z.1.2 - y.2) *
              gaussianPDFReal 0 (1 * s).toNNReal (y.2 - w.2)‖ₑ ^ 2 := by
      simp only [planarHeatKernel_def, Prod.fst_sub, Prod.snd_sub, one_mul, ← mul_pow,
        ← eNorm_mul, mul_mul_mul_comm]
    simp only [h]
    rw [Measure.volume_eq_prod, lintegral_prod_mul (hm _ _ _).aemeasurable (hm _ _ _).aemeasurable]
    exact mul_le_mul'
      (Probability.lintegral_eNorm_gaussianPDFReal_sub_mul_gaussianPDFReal_sub_sq_le hα _ _ _ _)
      (Probability.lintegral_eNorm_gaussianPDFReal_sub_mul_gaussianPDFReal_sub_sq_le
        one_pos _ _ _ _)
  · -- The square root of the bound is a constant times the arcsine weight.
    have h (s : ℝ) : (A α * a s * (A 1 * a s)) ^ (1 / 2 : ℝ) = (A α * A 1) ^ (1 / 2 : ℝ) * a s := by
      rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq (a s),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simp only [h]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) (lintegral_Ioo_inv_sqrt_ne_top hz)

/-- **The planar equation without noise.** For `β = 0` the heat flow of a finite initial measure
solves the planar equation. For `α ≤ 0` this flow is `0`. -/
theorem IsIsonormal.isPlanarWickMildSolution_coupling_zero (hW : IsIsonormal W P)
    (hb : ∀ n, MemLp (b n) ∞ (volume : Measure (ℝ × ℝ))) (α T : ℝ)
    (ς : Measure (ℝ × ℝ)) [IsFiniteMeasure ς] :
    IsPlanarWickMildSolution P W b α 0 T ς fun z _ ↦ kernelFlow (planarHeatKernel α) ς z :=
  hW.isWickMildSolution_coupling_zero_duhamelIntegral hb (by fun_prop)
    (lintegral_Ioc_ne_top_of_le_one (lintegral_eNorm_planarHeatKernel_le_one α))
    (.of_forall (memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel α ς))

end Planar

/-! ### The one-dimensional equation with space-time noise -/

section SpaceTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))} {β T : ℝ}
  {ς ς' : Measure ℝ} {u v : ℝ × ℝ → Ω → ℝ}

/-- **The one-dimensional Wick-ordered heat equation** `∂ₜ u = ½ ∂ₓ² u + β u ξ` on the times
`(0, T]`, with initial measure `ς` and white noise `W` on space-time `ℝ × ℝ`, time first: the
integrable random field `u`, a functional of the noise, satisfies for almost every `(x, t)`

`u (x, t) = ∫ g t (x - y) dς(y) + β ∫ 1_{0 < s < t} g (t - s) (x - y) u (y, s) dW(s, y)` almost
surely,

where `g t` is the density `gaussianPDFReal 0 t.toNNReal` and the integral against `W` is the
Skorokhod integral for the orthonormal basis `b` of bounded functions. No filtration is involved.
The equation is meant for `T > 0` and a finite measure `ς`. -/
abbrev IsSpaceTimeWickMildSolution (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))) (β T : ℝ)
    (ς : Measure ℝ) (u : ℝ × ℝ → Ω → ℝ) : Prop :=
  IsWickMildSolution P W b ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 T)))
    (duhamelIntegrand fun t x ↦ gaussianPDFReal 0 t.toNNReal x) β
    (kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς) u

/-- The integrand of the one-dimensional equation satisfies the assumptions of the general
theory. -/
theorem isWickIntegrand_duhamelIntegrand_gaussianPDFReal
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (T : ℝ) :
    IsWickIntegrand P W ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 T)))
      (duhamelIntegrand fun t x ↦ gaussianPDFReal 0 t.toNNReal x) :=
  isWickIntegrand_duhamelIntegrand (by fun_prop) W

/-- Solutions of the one-dimensional equation for the same noise and basis add, together with their
initial measures. -/
theorem IsSpaceTimeWickMildSolution.add_initial [IsFiniteMeasure ς] [IsFiniteMeasure ς']
    (hW : ∀ n, Measurable (W (b n))) (hu : IsSpaceTimeWickMildSolution P W b β T ς u)
    (hv : IsSpaceTimeWickMildSolution P W b β T ς' v) :
    IsSpaceTimeWickMildSolution P W b β T (ς + ς') fun z ω ↦ u z ω + v z ω := by
  have h := IsWickMildSolution.add (isWickIntegrand_duhamelIntegrand_gaussianPDFReal W T) hW hu hv
  rwa [← funext fun z ↦ kernelFlow_add_measure
    (Probability.integrable_gaussianPDFReal_const_sub ς 0 _ z.1)
    (Probability.integrable_gaussianPDFReal_const_sub ς' 0 _ z.1)] at h

/-- Multiplying a solution of the one-dimensional equation by `c ≥ 0` multiplies its initial measure
by `c`. -/
theorem IsSpaceTimeWickMildSolution.smul_initial
    (hu : IsSpaceTimeWickMildSolution P W b β T ς u) (c : ℝ≥0) :
    IsSpaceTimeWickMildSolution P W b β T (c • ς) fun z ω ↦ c * u z ω := by
  have h := IsWickMildSolution.const_mul (duhamelIntegrand_const_mul _) hu c
  rwa [← funext (kernelFlow_smul_measure _ c ς)] at h

/-- **The Duhamel integrand of the heat flow on the line is square integrable** on space-time, at
every point and for every finite initial measure. With the integrability of
`TauCeti.WickOrdered.ae_integrable_duhamelIntegrand_kernelFlow` this makes it a deterministic
integrand of the Skorokhod integral. -/
theorem memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal (ς : Measure ℝ) [IsFiniteMeasure ς]
    (z : ℝ × ℝ) :
    MemLp (duhamelIntegrand (fun t x ↦ gaussianPDFReal 0 t.toNNReal x)
      (kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς) z) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rcases le_or_gt z.2 0 with hz | hz
  · simp [duhamelIntegrand_eq_zero_of_time_nonpos hz]
  refine memLp_two_duhamelIntegrand_kernelFlow (by fun_prop)
    (fun s _ w ↦ by
      simpa only [one_mul] using
        Probability.lintegral_eNorm_gaussianPDFReal_sub_mul_gaussianPDFReal_sub_sq_le
          one_pos s z.2 z.1 w) ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_ne_top (by finiteness) (lintegral_Ioo_inv_sqrt_ne_top hz)

/-- **The one-dimensional equation without noise.** For `β = 0` the heat flow of a finite initial
measure solves the one-dimensional equation. -/
theorem IsIsonormal.isSpaceTimeWickMildSolution_coupling_zero (hW : IsIsonormal W P)
    (hb : ∀ n, MemLp (b n) ∞ ((volume : Measure ℝ).prod (volume : Measure ℝ))) (T : ℝ)
    (ς : Measure ℝ) [IsFiniteMeasure ς] :
    IsSpaceTimeWickMildSolution P W b 0 T ς fun z _ ↦
      kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς z :=
  hW.isWickMildSolution_coupling_zero_duhamelIntegrand hb (by fun_prop)
    (lintegral_Ioc_ne_top_of_le_one fun t ↦
      Probability.lintegral_eNorm_gaussianPDFReal_le_one 0 t.toNNReal)
    (.of_forall (memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal ς))

end SpaceTime

end TauCeti
