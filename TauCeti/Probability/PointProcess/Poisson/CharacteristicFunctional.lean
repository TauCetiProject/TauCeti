/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.MeasureTheory.Integral.Exp.TruncatedIntegrand
import TauCeti.MeasureTheory.Integral.Bind
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The characteristic functional of a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`, and let
`f : X → ℝ` satisfy `∫ min (|f|, 1) dΛ < ∞`, the condition under which `f` is almost surely
integrable against `N`. Then

`𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`,

where the integrand on the right is integrable because `|exp (i y) - 1| ≤ 2 min (|y|, 1)`. No
σ-finiteness of `Λ` is assumed. Applied to `u f` for real `u`, this is the characteristic
function of `∫ f dN`; it gives the laws of compensated sums of the points of `N`, such as the
compensated sums of the small jumps of a Lévy process.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral`: the characteristic
  functional `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`.

## Implementation notes

The truncations `fₖ = f · 1{1/(k+1) ≤ |f| ≤ k+1}` are bounded and vanish outside a set of finite
intensity, by Markov's inequality for `min (|f|, 1)`, so the finite-window formula
`IsPoissonRandomMeasure.complexMGF_integral` applies to them. As `k → ∞`, `fₖ → f` pointwise
with `|fₖ| ≤ |f|`. Since `f` is almost surely integrable against `N`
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

variable {Ω X : Type*}

/-- The truncation `f · 1{1/(k+1) ≤ |f| ≤ k+1}` of `f`, bounded by `k + 1` and vanishing outside
the set where `|f| ≥ 1/(k+1)`. -/
private noncomputable def truncation (f : X → ℝ) (k : ℕ) : X → ℝ :=
  {x | 1 / ((k : ℝ) + 1) ≤ |f x| ∧ |f x| ≤ k + 1}.indicator f

private theorem abs_truncation_le (f : X → ℝ) (k : ℕ) (x : X) :
    |truncation f k x| ≤ |f x| := by
  unfold truncation
  rw [Set.indicator_apply]
  split_ifs
  · rfl
  · simp

private theorem abs_truncation_le_succ (f : X → ℝ) (k : ℕ) (x : X) :
    |truncation f k x| ≤ k + 1 := by
  unfold truncation
  rw [Set.indicator_apply]
  split_ifs with hx
  · exact hx.2
  · simp only [abs_zero]
    positivity

private theorem tendsto_truncation (f : X → ℝ) (x : X) :
    Tendsto (fun k ↦ truncation f k x) atTop (𝓝 (f x)) := by
  unfold truncation
  rcases eq_or_ne (f x) 0 with hx | hx
  · simp [Set.indicator_apply, hx]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
  obtain ⟨m, hm⟩ := exists_nat_ge |f x|
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max n m, fun k hk ↦ ?_⟩)
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast (le_max_left n m).trans hk
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast (le_max_right n m).trans hk
  have hmem : x ∈ {x | 1 / ((k : ℝ) + 1) ≤ |f x| ∧ |f x| ≤ k + 1} :=
    ⟨(one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le, by linarith⟩
  exact (Set.indicator_of_mem hmem f).symm

variable [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
  {Λ : Measure X} {f : X → ℝ}

private theorem measurable_truncation (hf : Measurable f) (k : ℕ) :
    Measurable (truncation f k) :=
  hf.indicator ((measurableSet_le measurable_const (continuous_abs.measurable.comp hf)).inter
    (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const))

/-- The truncation of `f` vanishes outside a set of finite intensity when
`∫ min (‖f‖, 1) dΛ < ∞`. -/
private theorem measure_support_truncation_lt_top (hf : Measurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (k : ℕ) : Λ (support (truncation f k)) < ∞ := by
  set ε : ℝ≥0∞ := ENNReal.ofReal (1 / ((k : ℝ) + 1))
  have hε : ε ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hsub : support (truncation f k) ⊆ {x | ε ≤ min ‖f x‖ₑ 1} := by
    intro x hx
    have hmem : 1 / ((k : ℝ) + 1) ≤ |f x| := by
      by_contra hlt
      have hnot : x ∉ {x | 1 / ((k : ℝ) + 1) ≤ |f x| ∧ |f x| ≤ k + 1} := fun h ↦ hlt h.1
      exact hx (Set.indicator_of_notMem hnot f)
    refine le_min ?_ (ENNReal.ofReal_le_one.mpr ?_)
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hmem
    · rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
  calc Λ (support (truncation f k)) ≤ Λ {x | ε ≤ min ‖f x‖ₑ 1} := measure_mono hsub
    _ ≤ (∫⁻ x, min ‖f x‖ₑ 1 ∂Λ) / ε :=
        meas_ge_le_lintegral_div (hf.eNorm.min measurable_const).aemeasurable hε
          ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.div_lt_top hfin.ne hε

/-- The characteristic functional for a measurable integrand. -/
private theorem IsPoissonRandomMeasure.integral_cexp_integral_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  have hs := measurable_truncation hf
  -- The finite-window formula holds for each truncation.
  have hk (k : ℕ) : ∫ ω, cexp (I * ∫ x, truncation f k x ∂N ω) ∂P =
      cexp (∫ x, (cexp (I * truncation f k x) - 1) ∂Λ) := by
    have := h.complexMGF_integral (hs k) (abs_truncation_le_succ f k)
      (measure_support_truncation_lt_top hf hfin k) I
    rwa [complexMGF] at this
  -- The left sides converge: almost surely `f` is integrable against `N ω`, and then
  -- `∫ fₖ dN → ∫ f dN` by dominated convergence against `N ω`.
  have hleft : Tendsto (fun k ↦ ∫ ω, cexp (I * ∫ x, truncation f k x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ ((by fun_prop : Measurable fun y : ℝ ↦ cexp (I * y)).comp
        ((hs k).stronglyMeasurable.integral_kernel (κ := ⟨N, h.measurable⟩)).measurable
        ).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ .of_forall fun ω ↦ (norm_exp_I_mul_ofReal _).le) ?_
    filter_upwards [(h.integrable_dichotomy hf.aestronglyMeasurable).1 hfin] with ω hω
    exact ((continuous_ofReal.tendsto _).const_mul I).cexp.comp
      (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (hs k).aestronglyMeasurable) hω.norm
        (fun k ↦ .of_forall fun x ↦ abs_truncation_le f k x)
        (.of_forall (tendsto_truncation f)))
  refine tendsto_nhds_unique hleft ?_
  simp_rw [hk]
  exact (continuous_exp.tendsto _).comp
    (MeasureTheory.tendsto_integral_cexp_I_mul_sub_one (fun k ↦ (hs k).aestronglyMeasurable)
      hfin (fun k ↦ .of_forall (abs_truncation_le f k)) (.of_forall (tendsto_truncation f)))

/-- **The characteristic functional of a Poisson random measure.** For a Poisson random measure
`N` with intensity `Λ` and an almost everywhere strongly measurable `f : X → ℝ` with
`∫ min (‖f‖, 1) dΛ < ∞`, `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`. The integrand on the
right is integrable (`TauCeti.MeasureTheory.integrable_cexp_I_mul_sub_one`). No σ-finiteness of
`Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_cexp_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hfin' : ∫⁻ x, min ‖g x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_congr_ae (hfg.mono fun x (hx : f x = g x) ↦ by simp only [hx])).symm.trans_lt hfin
  -- Almost surely `f` and its strongly measurable modification `g` agree `N ω`-almost
  -- everywhere, as `Λ` is the intensity of `N`.
  have hN : ∀ᵐ ω ∂P, ∫ x, f x ∂N ω = ∫ x, g x ∂N ω := by
    have hfg' := hfg
    rw [← h.intensity_eq, Measure.intensity_def] at hfg'
    filter_upwards [Measure.ae_ae_of_ae_bind h.measurable.aemeasurable hfg'] with ω hω
    exact integral_congr_ae hω
  calc ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = ∫ ω, cexp (I * ∫ x, g x ∂N ω) ∂P :=
        integral_congr_ae (hN.mono fun ω hω ↦ by simp only [hω])
    _ = cexp (∫ x, (cexp (I * g x) - 1) ∂Λ) :=
        h.integral_cexp_integral_of_measurable hg.measurable hfin'
    _ = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
        congr 1
        exact integral_congr_ae (hfg.mono fun x (hx : f x = g x) ↦ by simp only [hx])

end TauCeti.Probability
