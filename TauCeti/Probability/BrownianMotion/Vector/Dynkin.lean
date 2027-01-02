/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.Integral
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.StdGaussian
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.TimeIntegral
import TauCeti.Probability.Process.Filtration.Version
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Probability.Process.TimeMeasure

/-!
# Dynkin's formula for Brownian motion in an inner product space

Let `W` be a pre-Brownian motion relative to a filtration `ℱ`, with values in a finite-dimensional
real inner product space `E`. The transition semigroup of `W` is the heat semigroup at half speed:
if `s ≤ t`, `g` is almost everywhere strongly measurable for the law of `x + W t`, and `g (x + W t)`
is integrable, then the conditional expectation of `g (x + W t)` given `ℱ s` is
`heatCauchyPotential g ((t - s) / 2)` at the point `x + W s`. So the generator of `W` is half the
Laplacian. If `W` is progressively measurable and `f` is a `C²` function that is bounded together
with its second derivative, then

`f (x + W t) - 2⁻¹ • ∫ s in Iic t, Δ f (x + W s) ∂nnvolume`

is an `ℱ`-martingale. For the same functions `f`, Dynkin's formula for the expectation at the time
`min t τ`, where `τ` is a stopping time, needs only that almost every path of `W` is right
continuous. It follows by stopping the martingale of an indistinguishable version of `W` with
right-continuous paths, for the filtration with the null events adjoined. The functions take values
in a Banach space.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownian.condExp_comp_add`: the Markov property, with the heat
  semigroup as transition semigroup.
* `TauCeti.Probability.IsFilteredPreBrownian.martingale_comp_add_sub_setIntegral_laplacian`: the
  martingale above, if `W` is progressively measurable.
* `TauCeti.Probability.IsFilteredPreBrownian.integral_comp_add_stoppedProcess`: Dynkin's formula for
  the process stopped at a stopping time, if almost every path of `W` is right continuous.
* `TauCeti.Probability.IsFilteredPreBrownian.integral_comp_add_stoppedProcess_of_hasCompactSupport`:
  the same formula for a `C²` function with compact support.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991, §5.4.
* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999, Chapter VII, §1.
* S. N. Ethier, T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Proposition 1.7, for the martingales of a general Markov process.
-/

public section

open Filter Laplacian MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : ℝ≥0 → Ω → E} {f g : E → F} {M₀ M₂ : ℝ}

/-- For a pre-Brownian motion `W` and `s ≤ t`, averaging `g (y + z)` over the law of the increment
`z = W t - W s` is applying the heat semigroup at time `(t - s) / 2` to `g`, at the point `y`. No
regularity of `g` is assumed. -/
theorem IsPreBrownian.integral_comp_add_map_sub (hW : IsPreBrownian W P) {s t : ℝ≥0} (hst : s ≤ t)
    (g : E → F) (y : E) :
    ∫ z, g (y + z) ∂P.map (W t - W s) = heatCauchyPotential g ((t - s) / 2) y := by
  rw [(hW.hasLaw_sub_of_le hst).map_eq, integral_comp_add_map_sqrt_smul_stdGaussian,
    NNReal.coe_sub hst]

/-- **Markov property of Brownian motion.** Let `W` be a pre-Brownian motion relative to `ℱ` and
`g` a function with values in a Banach space that is almost everywhere strongly measurable for the
law of `x + W t`, with `g (x + W t)` integrable. For `s ≤ t` the conditional expectation of
`g (x + W t)` given `ℱ s` is the value at `x + W s` of the heat semigroup at time `(t - s) / 2`
applied to `g`. -/
theorem IsFilteredPreBrownian.condExp_comp_add [CompleteSpace F] (hW : IsFilteredPreBrownian ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {x : E} (hg : AEStronglyMeasurable g (P.map fun ω ↦ x + W t ω))
    (hint : Integrable (fun ω ↦ g (x + W t ω)) P) :
    P[fun ω ↦ g (x + W t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ heatCauchyPotential g ((t - s) / 2) (x + W s ω) := by
  have := hW.isProbabilityMeasure
  have hWm (u : ℝ≥0) : Measurable (W u) := hW.adapted.measurable
  have hadd : Measurable fun p : E × E ↦ x + (p.1 + p.2) := by fun_prop
  have h := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) (hW.adapted s)
    ((hWm t).sub (hWm s)) (hW.indep_sub hst) (f := fun p : E × E ↦ g (x + (p.1 + p.2)))
    (AEStronglyMeasurable.comp_measurable (f := fun p : E × E ↦ x + (p.1 + p.2)) (g := g) (by
      rw [Measure.map_map hadd ((hWm s).prodMk ((hWm t).sub (hWm s)))]
      simpa [Function.comp_def] using hg) hadd) (by simpa using hint)
  simp only [Pi.sub_apply, add_sub_cancel] at h
  filter_upwards [h] with ω hω
  rw [hω, ← hW.integral_comp_add_map_sub hst g]
  simp only [add_assoc]

/-- If `f` is a `C²` function that is bounded together with its second derivative, then for `s ≤ t`
and on an event of `ℱ s` the expectation of `f (x + W r)` changes between the times `s` and `t` by
the integral of the expectation of `Δ f (x + W r) / 2` over `[s, t]`. -/
private theorem setIntegral_comp_sub (hW : IsFilteredPreBrownian ℱ W P) (hf : ContDiff ℝ 2 f)
    (h₀ : ∀ y, ‖f y‖ ≤ M₀) (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂) (x : E) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, f (x + W t ω) ∂P - ∫ ω in A, f (x + W s ω) ∂P =
      ∫ r in (s : ℝ)..t, (2⁻¹ : ℝ) • ∫ ω in A, Δ f (x + W r.toNNReal ω) ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hF]
  have := hW.isProbabilityMeasure
  have hΔ := hf.continuous_laplacian
  have hM (y : E) : ‖Δ f y‖ ≤ Module.finrank ℝ E * M₂ := (norm_laplacian_le f y).trans
    (mul_le_mul_of_nonneg_left (h₂ y) (Nat.cast_nonneg _))
  have hWm (u : ℝ≥0) : Measurable fun ω ↦ x + W u ω := hW.adapted.measurable.const_add x
  have hint {g : E → F} {M : ℝ} (hg : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) (u : ℝ≥0) :
      Integrable (fun ω ↦ g (x + W u ω)) P :=
    .of_bound (hg.stronglyMeasurable.comp_measurable (hWm u)).aestronglyMeasurable M
      (.of_forall fun _ ↦ hM _)
  -- By the Markov property at time `s`, the expectations at later times are heat averages at `W s`.
  have hmk {g : E → F} {M : ℝ} (hg : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) {u : ℝ≥0} (hsu : s ≤ u) :
      ∫ ω in A, g (x + W u ω) ∂P =
        ∫ ω in A, heatCauchyPotential g ((u - s) / 2) (x + W s ω) ∂P := by
    rw [← setIntegral_condExp (ℱ.le s) (hint hg hM u) hA]
    exact setIntegral_congr_ae (ℱ.le s A hA)
      ((hW.condExp_comp_add hsu hg.aestronglyMeasurable (hint hg hM u)).mono fun _ h _ ↦ h)
  have hts : (0 : ℝ) ≤ t - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hP : Integrable (fun ω ↦ heatCauchyPotential f ((t - s) / 2) (x + W s ω)) P :=
    integrable_condExp.congr
      (hW.condExp_comp_add hst hf.continuous.aestronglyMeasurable (hint hf.continuous h₀ t))
  have hfin : IsFiniteMeasure (volume.restrict (uIoc 0 ((t : ℝ) - s))) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hswap : Integrable (Function.uncurry fun (r : ℝ) ω ↦
      (2⁻¹ : ℝ) • heatCauchyPotential (Δ f) (r / 2) (x + W s ω))
      ((volume.restrict (uIoc 0 ((t : ℝ) - s))).prod (P.restrict A)) :=
    (Integrable.of_bound ((((continuous_heatCauchyPotential hΔ hM).comp
      (f := fun p : ℝ × E ↦ (p.1 / 2, p.2)) (by fun_prop)).stronglyMeasurable.comp_measurable
        (measurable_fst.prodMk ((hWm s).comp measurable_snd))).aestronglyMeasurable) _
      (.of_forall fun _ ↦ norm_heatCauchyPotential_le hM _ _)).smul _
  rw [hmk hf.continuous h₀ hst, ← integral_sub hP.integrableOn
    (hint hf.continuous h₀ s).integrableOn]
  simp only [heatCauchyPotential_half_sub_eq_integral hf h₀ h₂ hts]
  rw [← intervalIntegral_integral_swap hswap, ← sub_self (s : ℝ),
    ← intervalIntegral.integral_comp_sub_right
      (fun r ↦ ∫ ω in A, (2⁻¹ : ℝ) • heatCauchyPotential (Δ f) (r / 2) (x + W s ω) ∂P) (s : ℝ)]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hr
  have hr' : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)
  rw [hmk hΔ hM (NNReal.le_toNNReal_of_coe_le hr.1), hr', integral_smul]

/-- **Dynkin's martingale for Brownian motion.** Let `W` be a pre-Brownian motion relative to `ℱ`
that is progressively measurable. If `f` is a `C²` function with values in a Banach space, and `f`
and its second derivative are bounded, then
`f (x + W t) - 2⁻¹ • ∫ s in Iic t, Δ f (x + W s) ∂nnvolume` is an `ℱ`-martingale for every starting
point `x`. -/
theorem IsFilteredPreBrownian.martingale_comp_add_sub_setIntegral_laplacian [CompleteSpace F]
    (hW : IsFilteredPreBrownian ℱ W P) (hWp : IsStronglyProgressive ℱ W)
    (hf : ContDiff ℝ 2 f) (h₀ : ∀ y, ‖f y‖ ≤ M₀) (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    (x : E) :
    Martingale (fun t ω ↦ f (x + W t ω) -
      (2⁻¹ : ℝ) • ∫ s in Iic t, Δ f (x + W s ω) ∂nnvolume) ℱ P := by
  have := hW.isProbabilityMeasure
  have hΔ := hf.continuous_laplacian
  have hM (y : E) : ‖Δ f y‖ ≤ Module.finrank ℝ E * M₂ := (norm_laplacian_le f y).trans
    (mul_le_mul_of_nonneg_left (h₂ y) (Nat.cast_nonneg _))
  have hp {g : E → F} (hg : Continuous g) : IsStronglyProgressive ℱ fun t ω ↦ g (x + W t ω) :=
    fun t ↦ (hg.comp (continuous_const_add x)).comp_stronglyMeasurable (hWp t)
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ f (x + W t ω)) P :=
    .of_bound (hp hf.continuous).stronglyAdapted.stronglyMeasurable.aestronglyMeasurable M₀
      (.of_forall fun _ ↦ h₀ _)
  have hfin (t : ℝ≥0) : IsFiniteMeasure (nnvolume.restrict (Iic t)) :=
    ⟨by simp⟩
  simp only [← integral_smul]
  refine (hp hf.continuous).stronglyAdapted.martingale_sub_setIntegral_Iic hint
    (hp (hΔ.const_smul (2⁻¹ : ℝ))) (fun t ↦ ?_) fun s t hst A hA ↦ ?_
  · exact (Integrable.of_bound (hp hΔ).stronglyMeasurable_uncurry.aestronglyMeasurable _
      (.of_forall fun _ ↦ hM _)).smul (2⁻¹ : ℝ)
  · rw [setIntegral_Ioc_nnvolume _ hst, setIntegral_comp_sub hW hf h₀ h₂ x hst hA]
    simp only [integral_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A `C²` function with compact support is bounded together with its second derivative. -/
private theorem exists_bounds_of_hasCompactSupport (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∃ M₀ M₂ : ℝ, (∀ y, ‖f y‖ ≤ M₀) ∧ ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂ := by
  obtain ⟨M₀, h₀⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, h₂⟩ := ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
  exact ⟨M₀, M₂, h₀, h₂⟩

/-- **Dynkin's martingale for a test function.** Let `W` be a pre-Brownian motion relative to `ℱ`
that is progressively measurable. If `f` is a `C²` function with compact support and values in a
Banach space, then `f (x + W t) - 2⁻¹ • ∫ s in Iic t, Δ f (x + W s) ∂nnvolume` is an
`ℱ`-martingale for every starting point `x`. -/
theorem IsFilteredPreBrownian.martingale_comp_add_sub_setIntegral_laplacian_of_hasCompactSupport
    [CompleteSpace F] (hW : IsFilteredPreBrownian ℱ W P) (hWp : IsStronglyProgressive ℱ W)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E) :
    Martingale (fun t ω ↦ f (x + W t ω) -
      (2⁻¹ : ℝ) • ∫ s in Iic t, Δ f (x + W s ω) ∂nnvolume) ℱ P := by
  obtain ⟨M₀, M₂, h₀, h₂⟩ := exists_bounds_of_hasCompactSupport hf hc
  exact hW.martingale_comp_add_sub_setIntegral_laplacian hWp hf h₀ h₂ x

/-- Dynkin's formula if every path is right continuous. -/
private theorem integral_comp_add_stoppedProcess_of_isRightContinuous [CompleteSpace F]
    (hW : IsFilteredPreBrownian ℱ W P) (hrc : ∀ ω, IsRightContinuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hf : ContDiff ℝ 2 f) (h₀ : ∀ y, ‖f y‖ ≤ M₀)
    (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂) (x : E) (t : ℝ≥0) :
    ∫ ω, f (x + stoppedProcess W τ t ω) ∂P = f x + (2⁻¹ : ℝ) •
      ∫ ω, ∫ s in {s | s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω}, Δ f (x + W s ω) ∂nnvolume ∂P := by
  have := hW.isProbabilityMeasure
  have hWp : IsStronglyProgressive ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc
  let D (t : ℝ≥0) (ω : Ω) : F := (2⁻¹ : ℝ) • ∫ s in Iic t, Δ f (x + W s ω) ∂nnvolume
  let N (t : ℝ≥0) (ω : Ω) : F := f (x + W t ω) - D t ω
  have hN : Martingale N ℱ P := hW.martingale_comp_add_sub_setIntegral_laplacian hWp hf h₀ h₂ x
  have hNc (ω : Ω) : IsRightContinuous (N · ω) := by
    have hD : Continuous (D · ω) := by
      have h := (continuous_integral_timeMeasure (g := fun s ↦ Δ f (x + W s ω)) fun T ↦ .of_bound
        (hf.continuous_laplacian.comp_stronglyMeasurable
          ((hrc ω).stronglyMeasurable.const_add x)).aestronglyMeasurable _
        (.of_forall fun _ ↦ (norm_laplacian_le f _).trans (mul_le_mul_of_nonneg_left (h₂ _)
          (Nat.cast_nonneg _))))
      simp only [integral_timeMeasure, ← setIntegral_Iic_nnvolume fun s ↦ Δ f (x + W s ω)] at h
      exact h.const_smul _
    exact ((hrc ω).continuous_comp (hf.continuous.comp (continuous_const_add x))).sub
      hD.isRightContinuous
  have hfi : Integrable (fun ω ↦ f (x + stoppedProcess W τ t ω)) P :=
    .of_bound ((hf.continuous.comp (continuous_const_add x)).comp_stronglyMeasurable
      (hWp.stronglyMeasurable_stoppedProcess hτ t)).aestronglyMeasurable M₀
      (.of_forall fun _ ↦ h₀ _)
  have hNi : Integrable (stoppedProcess N τ t) P :=
    hN.integrable_stoppedProcess (.of_forall hNc) hτ t
  have hN0 : ∫ ω, N ⊥ ω ∂P = f x := by
    rw [integral_congr_ae (g := fun _ ↦ f x)]
    · simp
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [N, D, hω, setIntegral_Iic_nnvolume]
  have h := hN.integral_stoppedProcess_eq (.of_forall hNc) hτ t
  rw [hN0] at h
  have hsub (ω : Ω) : (2⁻¹ : ℝ) • ∫ s in {s | s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω},
      Δ f (x + W s ω) ∂nnvolume = f (x + stoppedProcess W τ t ω) - stoppedProcess N τ t ω := by
    rw [← stoppedProcess_setIntegral_Iic nnvolume (fun s ω ↦ Δ f (x + W s ω)) τ]
    simp [stoppedProcess, N, D]
  rw [← integral_smul]
  simp only [hsub]
  rw [integral_sub hfi hNi, h, add_sub_cancel]

/-- **Dynkin's formula.** Let `W` be a pre-Brownian motion relative to `ℱ` with almost surely
right-continuous paths, and let `τ` be a stopping time. If `f` is a `C²` function with values in a
Banach space, and `f` and its second derivative are bounded, then the expectation of `f` at the
position of `x + W` at time `min t τ` is `f x` plus half the expected integral of `Δ f (x + W s)`
over the times `s` up to `min t τ`. -/
theorem IsFilteredPreBrownian.integral_comp_add_stoppedProcess [CompleteSpace F]
    (hW : IsFilteredPreBrownian ℱ W P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hf : ContDiff ℝ 2 f) (h₀ : ∀ y, ‖f y‖ ≤ M₀)
    (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂) (x : E) (t : ℝ≥0) :
    ∫ ω, f (x + stoppedProcess W τ t ω) ∂P = f x + (2⁻¹ : ℝ) •
      ∫ ω, ∫ s in {s | s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω}, Δ f (x + W s ω) ∂nnvolume ∂P := by
  -- With the null events adjoined to `ℱ`, there is an adapted version with right-continuous paths.
  obtain ⟨V, hVa, hVc, hWV⟩ :=
    StronglyAdapted.exists_ambientNullAugmentation_indist_forall_of_ae (p := IsRightContinuous)
      ⟨0, continuous_const.isRightContinuous⟩ hW.adapted.stronglyAdapted hrc
  have hV := hW.ambientNullAugmentation.congr hVa.adapted hWV.ae_eq_eval
  have h := integral_comp_add_stoppedProcess_of_isRightContinuous hV hVc
    (fun i ↦ (Filtration.ambientNullAugmentation P).le_closure ℱ i _ (hτ i)) hf h₀ h₂ x t
  convert h using 1
  · exact integral_congr_ae ((hWV.stoppedProcess τ).mono fun ω h ↦ by simp only [h])
  · congr 2
    exact integral_congr_ae (hWV.mono fun ω h ↦ by simp only [h])

/-- **Dynkin's formula for a test function.** Let `W` be a pre-Brownian motion relative to `ℱ` with
almost surely right-continuous paths, and let `τ` be a stopping time. If `f` is a `C²` function with
compact support and values in a Banach space, then the expectation of `f` at the position of `x + W`
at time `min t τ` is `f x` plus half the expected integral of `Δ f (x + W s)` over the times `s` up
to `min t τ`. -/
theorem IsFilteredPreBrownian.integral_comp_add_stoppedProcess_of_hasCompactSupport
    [CompleteSpace F] (hW : IsFilteredPreBrownian ℱ W P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E) (t : ℝ≥0) :
    ∫ ω, f (x + stoppedProcess W τ t ω) ∂P = f x + (2⁻¹ : ℝ) •
      ∫ ω, ∫ s in {s | s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω}, Δ f (x + W s ω) ∂nnvolume ∂P := by
  obtain ⟨M₀, M₂, h₀, h₂⟩ := exists_bounds_of_hasCompactSupport hf hc
  exact hW.integral_comp_add_stoppedProcess hrc hτ hf h₀ h₂ x t

end TauCeti.Probability
