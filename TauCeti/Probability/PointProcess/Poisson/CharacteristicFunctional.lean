/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.MeasureTheory.Integral.Exp.TruncatedIntegrand
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Function.StronglyMeasurable.TruncatedIntegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The characteristic functional of a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`, and let
`f : X → ℝ` satisfy `∫ min (|f|, 1) dΛ < ∞`, the condition under which `f` is almost surely
integrable against `N`. Then

`𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`,

where the integrand on the right is integrable because `|exp (i y) - 1| ≤ 2 min (|y|, 1)`. No
σ-finiteness of `Λ` is assumed. Applied to `u f` for real `u`, this is the characteristic
function of `∫ f dN`. When `f` is also `Λ`-integrable, multiplying by `exp (-i ∫ f dΛ)` gives the
characteristic function of the compensated integral `∫ f dN - ∫ f dΛ`, whose exponent is the
integral of the compensated integrand `exp (i f) - 1 - i f`. For the jumps of a Lévy
process this covers jumps of size in `(ε, 1]` for each `ε > 0`; the full compensated sum of the
small jumps needs a further limit `ε → 0`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral`: the characteristic
  functional `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_integral`: the characteristic function
  of `∫ f dN`, for `f` with `∫ min (|f|, 1) dΛ < ∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_setIntegral`: the characteristic function
  of the integral `∫_S f dN` over a set `S` with `Λ S < ∞`, for any measurable `f`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral_sub_integral`: the
  compensated form `𝔼 exp (i (∫ f dN - ∫ f dΛ)) = exp (∫ (exp (i f) - 1 - i f) dΛ)`, for `f`
  integrable against `Λ`.

## Implementation notes

A strongly measurable `f` with `∫ min (|f|, 1) dΛ < ∞` is finitely strongly measurable for `Λ`
(`MeasureTheory.StronglyMeasurable.finStronglyMeasurable_of_lintegral_min_eNorm_one_lt_top`), so
it has simple approximants `sₖ` with support of finite intensity, converging pointwise to `f` with
`|sₖ| ≤ |f|` (`MeasureTheory.FinStronglyMeasurable.exists_simpleFunc_norm_le`). Being simple,
they are bounded and integrable, so `IsPoissonRandomMeasure.complexMGF_integral`
applies to them. Since `f` is almost surely integrable against `N`
(`IsPoissonRandomMeasure.integrable_dichotomy`), the left sides converge by dominated convergence
twice, and the exponents on the right converge with the integrable bound `2 min (|f|, 1)`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.9 (the nonnegative analogue, the Laplace functional) and Proposition 12.1 (the
  integrability condition).
-/

public section

open Function MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
  {Λ : Measure X} {f : X → ℝ}

/-- The characteristic functional for a strongly measurable integrand. -/
private theorem IsPoissonRandomMeasure.integral_cexp_integral_of_stronglyMeasurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : StronglyMeasurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  -- Simple approximants of `f` with support of finite intensity, dominated by `|f|`.
  obtain ⟨s, hsupp, hnorm, hlim⟩ :=
    (hf.finStronglyMeasurable_of_lintegral_min_eNorm_one_lt_top hfin).exists_simpleFunc_norm_le
  -- The finite-window formula holds for each approximant.
  have hk (k : ℕ) : ∫ ω, cexp (I * ∫ x, s k x ∂N ω) ∂P =
      cexp (∫ x, (cexp (I * s k x) - 1) ∂Λ) := by
    obtain ⟨C, hC⟩ := (s k).exists_forall_norm_le
    have hi := SimpleFunc.integrable_iff_finMeasSupp.mpr
      ((s k).finMeasSupp_iff_support.mpr (hsupp k))
    have := h.complexMGF_integral hi (.of_forall hC) I
    rwa [complexMGF] at this
  -- The left sides converge: almost surely `f` is integrable against `N ω`, and then
  -- `∫ sₖ dN → ∫ f dN` by dominated convergence against `N ω`.
  have hleft : Tendsto (fun k ↦ ∫ ω, cexp (I * ∫ x, s k x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ h.aestronglyMeasurable_cexp_mul_integral (s k).measurable I)
      (integrable_const 1) (fun k ↦ .of_forall fun ω ↦ (norm_exp_I_mul_ofReal _).le) ?_
    filter_upwards [(h.integrable_dichotomy hf.aestronglyMeasurable).1 hfin] with ω hω
    exact ((continuous_ofReal.tendsto _).const_mul I).cexp.comp
      (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (s k).aestronglyMeasurable) hω.norm
        (fun k ↦ .of_forall (hnorm k)) (.of_forall hlim))
  refine tendsto_nhds_unique hleft ?_
  simp_rw [hk]
  exact (continuous_exp.tendsto _).comp
    (MeasureTheory.tendsto_integral_cexp_I_mul_sub_one (fun k ↦ (s k).aestronglyMeasurable)
      hfin (fun k ↦ .of_forall (hnorm k)) (.of_forall hlim))

/-- **The characteristic functional of a Poisson random measure.** For a Poisson random measure
`N` with intensity `Λ` and an almost everywhere strongly measurable `f : X → ℝ` with
`∫ min (‖f‖, 1) dΛ < ∞`, `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`. The integrand on the
right is integrable (`MeasureTheory.AEStronglyMeasurable.integrable_cexp_I_mul_sub_one`). No
σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_cexp_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hfin' : ∫⁻ x, min ‖g x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_congr_ae (hfg.mono fun x (hx : f x = g x) ↦ by simp only [hx])).symm.trans_lt hfin
  -- Almost surely `f` and its strongly measurable modification `g` agree `N ω`-almost
  -- everywhere, as `Λ` is the intensity of `N`.
  have hN : ∀ᵐ ω ∂P, ∫ x, f x ∂N ω = ∫ x, g x ∂N ω := h.ae_integral_eq_of_ae_eq hfg
  calc ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = ∫ ω, cexp (I * ∫ x, g x ∂N ω) ∂P :=
        integral_congr_ae (hN.mono fun ω hω ↦ by simp only [hω])
    _ = cexp (∫ x, (cexp (I * g x) - 1) ∂Λ) :=
        h.integral_cexp_integral_of_stronglyMeasurable hg hfin'
    _ = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
        congr 1
        exact integral_congr_ae (hfg.mono fun x (hx : f x = g x) ↦ by simp only [hx])

/-- **The characteristic function of a Poisson integral.** For a Poisson random measure `N` with
intensity `Λ` and an almost everywhere strongly measurable `f : X → ℝ` with
`∫ min (‖f‖, 1) dΛ < ∞`, the characteristic function of `∫ f dN` at `u` is
`exp (∫ (exp (i u f) - 1) dΛ)`. -/
theorem IsPoissonRandomMeasure.charFun_map_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (u : ℝ) :
    charFun (P.map fun ω ↦ ∫ x, f x ∂N ω) u =
      cexp (∫ x, (cexp ((u * f x : ℝ) * I) - 1) ∂Λ) := by
  -- `∫ f dN` is almost surely the integral of a strongly measurable modification of `f`.
  have hY : AEMeasurable (fun ω ↦ ∫ x, f x ∂N ω) P :=
    ⟨fun ω ↦ ∫ x, hf.mk f x ∂N ω,
      (hf.stronglyMeasurable_mk.integral_measure.comp_measurable h.measurable).measurable,
      h.ae_integral_eq_of_ae_eq hf.ae_eq_mk⟩
  -- The truncated integral of `u f` is at most `max |u| 1` times that of `f`.
  have hfin' : ∫⁻ x, min ‖u * f x‖ₑ 1 ∂Λ < ∞ := by
    refine (lintegral_mono fun x ↦ ?_).trans_lt
      ((lintegral_const_mul' (max ‖u‖ₑ 1) _ (by simp)).trans_lt
        (ENNReal.mul_lt_top (by simp) hfin))
    rw [eNorm_mul, mul_min, mul_one]
    exact min_le_min (by gcongr; exact le_max_left _ _) (le_max_right _ _)
  have key := h.integral_cexp_integral (hf.const_mul u) hfin'
  rw [charFun_apply_real, integral_map hY (by fun_prop)]
  simp only [integral_const_mul, mul_comm I, ofReal_mul] at key ⊢
  exact key

/-- **The characteristic function of a Poisson integral over a set of finite intensity.** For a
Poisson random measure `N` with intensity `Λ`, a measurable set `S` with `Λ S < ∞` and a function
`f : X → ℝ` almost everywhere strongly measurable on `S`, the characteristic function of
`∫_S f dN` at `u` is `exp (∫_S (exp (i u f) - 1) dΛ)`. No integrability of `f` is needed. -/
theorem IsPoissonRandomMeasure.charFun_map_setIntegral (h : IsPoissonRandomMeasure P N Λ)
    {S : Set X} (hf : AEStronglyMeasurable f (Λ.restrict S)) (hS : MeasurableSet S)
    (hΛ : Λ S < ∞) (u : ℝ) :
    charFun (P.map fun ω ↦ ∫ x in S, f x ∂N ω) u =
      cexp (∫ x in S, (cexp ((u * f x : ℝ) * I) - 1) ∂Λ) :=
  (h.restrict hS).charFun_map_integral hf
    ((lintegral_mono fun _ ↦ min_le_right _ _).trans_lt (by simpa using hΛ)) u

/-- **The compensated characteristic functional.** For a Poisson random measure `N` with
intensity `Λ` and `f` integrable against `Λ`,
`𝔼 exp (i (∫ f dN - ∫ f dΛ)) = exp (∫ (exp (i f) - 1 - i f) dΛ)`. -/
theorem IsPoissonRandomMeasure.integral_cexp_integral_sub_integral
    (h : IsPoissonRandomMeasure P N Λ) (hf : Integrable f Λ) :
    ∫ ω, cexp (I * ((∫ x, f x ∂N ω) - ∫ x, f x ∂Λ : ℝ)) ∂P =
      cexp (∫ x, (cexp (I * f x) - 1 - I * f x) ∂Λ) := by
  have hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_mono fun x ↦ min_le_left _ _).trans_lt hf.hasFiniteIntegral
  have hint : Integrable (fun x ↦ I * (f x : ℂ)) Λ := hf.ofReal.const_mul I
  rw [integral_sub (hf.aestronglyMeasurable.integrable_cexp_I_mul_sub_one hfin) hint,
    integral_const_mul, integral_complex_ofReal, Complex.exp_sub,
    ← h.integral_cexp_integral hf.aestronglyMeasurable hfin, ← integral_div]
  simp only [ofReal_sub, mul_sub, Complex.exp_sub]

end TauCeti.Probability
