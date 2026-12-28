/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.Kernel.Bessel
import TauCeti.Probability.Independence.CondExp

/-!
# The distance of Brownian motion to the origin

Let `W` be a Brownian motion in a real inner-product space of finite dimension `d`. The transition
kernels of its distance to the origin are the Bessel kernels
`TauCeti.Probability.besselTransitionKernel d`: the law of `‖x + W t‖` is
`besselTransitionKernel d t ‖x‖`, and the conditional law of `‖x + W t‖` given the events known at a
time `s ≤ t` is `besselTransitionKernel d (t - s) ‖x + W s‖`. So the prediction depends on the
present position only through its distance to the origin.

## Main results

* `TauCeti.Probability.IsPreBrownian.hasLaw_nnNorm_add`: the law of `‖x + W t‖`.
* `TauCeti.Probability.IsFilteredPreBrownian.condExp_comp_nnNorm_add`: the Markov property, for
  conditional expectations of functions of `‖ξ + W t‖`, where the starting point `ξ` may be random.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter XI, §1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {W : ℝ≥0 → Ω → E}

/-- **The law of the distance of Brownian motion to the origin.** For a pre-Brownian motion `W` in
dimension `d` and a starting point `x`, the law of `‖x + W t‖` is
`besselTransitionKernel d t ‖x‖`. -/
theorem IsPreBrownian.hasLaw_nnNorm_add (hW : IsPreBrownian W P) (x : E) (t : ℝ≥0) :
    HasLaw (fun ω ↦ ‖x + W t ω‖₊) (besselTransitionKernel (Module.finrank ℝ E) t ‖x‖₊) P := by
  rw [← map_nnNorm_add_map_sqrt_smul_stdGaussian]
  exact (hasLaw_map (X := fun z ↦ ‖x + z‖₊) (by fun_prop)).fun_comp (hW.hasLaw_eval t)

/-- The Markov property of the distance to the origin, for a strongly measurable function `f`. -/
private theorem condExp_comp_nnNorm_add_of_stronglyMeasurable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hW : IsFilteredPreBrownian ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → E} (hξ : Measurable[ℱ s] ξ) {f : ℝ≥0 → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun ω ↦ f ‖ξ ω + W t ω‖₊) P) :
    P[fun ω ↦ f ‖ξ ω + W t ω‖₊ | ℱ s] =ᵐ[P]
      fun ω ↦ ∫ y, f y ∂besselTransitionKernel (Module.finrank ℝ E) (t - s) ‖ξ ω + W s ω‖₊ := by
  have := hW.isProbabilityMeasure
  have hm (r : ℝ≥0) : Measurable (W r) := (hW.adapted r).mono (ℱ.le r) le_rfl
  have hg : Measurable fun p : E × E ↦ ‖p.1 + p.2‖₊ := by fun_prop
  have h := condExp_comp_prodMk_ae_eq_integral_of_indep (μ := P) (ℱ.le s)
    (hξ.add (hW.adapted s)) ((hm t).sub (hm s)) (hW.indep_sub hst)
    (hf.comp_measurable hg).aestronglyMeasurable (by simpa [add_assoc] using hfi)
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, add_assoc, add_sub_cancel] at h
  refine h.trans (.of_forall fun ω ↦ ?_)
  have hs := (hW.hasLaw_sub_of_le hst).map_eq
  have hn : Measurable fun z : E ↦ ‖(ξ ω + W s ω) + z‖₊ := by fun_prop
  simp only [← map_nnNorm_add_map_sqrt_smul_stdGaussian, hs]
  rw [integral_map hn.aemeasurable hf.aestronglyMeasurable]
  simp only [add_assoc]

/-- **The Markov property of the distance to the origin.** Let `W` be a pre-Brownian motion relative
to `ℱ` in dimension `d`, let `s ≤ t`, and let `ξ` be a random vector known at time `s`. Let `f` be a
function with values in a Banach space that is almost everywhere strongly measurable for the law of
`‖ξ + W t‖`. If `f ‖ξ + W t‖` is integrable, its conditional expectation given `ℱ s` is the integral
of `f` against `besselTransitionKernel d (t - s) ‖ξ + W s‖`. -/
theorem IsFilteredPreBrownian.condExp_comp_nnNorm_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hW : IsFilteredPreBrownian ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → E} (hξ : Measurable[ℱ s] ξ) {f : ℝ≥0 → F}
    (hf : AEStronglyMeasurable f (P.map fun ω ↦ ‖ξ ω + W t ω‖₊))
    (hfi : Integrable (fun ω ↦ f ‖ξ ω + W t ω‖₊) P) :
    P[fun ω ↦ f ‖ξ ω + W t ω‖₊ | ℱ s] =ᵐ[P]
      fun ω ↦ ∫ y, f y ∂besselTransitionKernel (Module.finrank ℝ E) (t - s) ‖ξ ω + W s ω‖₊ := by
  have := hW.isProbabilityMeasure
  have hX : AEMeasurable (fun ω ↦ ‖ξ ω + W t ω‖₊) P :=
    ((hξ.mono (ℱ.le s) le_rfl).add ((hW.adapted t).mono (ℱ.le t) le_rfl)).nnNorm.aemeasurable
  have hfg := ae_of_ae_map hX hf.ae_eq_mk
  refine (condExp_congr_ae hfg).trans ((condExp_comp_nnNorm_add_of_stronglyMeasurable hW hst hξ
    hf.stronglyMeasurable_mk (hfi.congr hfg)).trans ?_)
  -- The exceptional set of `f` lies in a null set `N` for the law of `‖ξ + W t‖`. By the property
  -- for the indicator of `N`, almost all the kernel measures give `N` the measure zero.
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 hf.ae_eq_mk)
  have hz : (fun ω ↦ N.indicator (1 : ℝ≥0 → ℝ) ‖ξ ω + W t ω‖₊) =ᵐ[P] 0 := by
    filter_upwards [ae_of_ae_map hX (measure_eq_zero_iff_ae_notMem.1 hN)] with ω hω
    simp [hω]
  have h := (condExp_congr_ae (m := ℱ s) hz).symm.trans
    (condExp_comp_nnNorm_add_of_stronglyMeasurable hW hst hξ (stronglyMeasurable_one.indicator hNm)
      ((integrable_zero _ _ _).congr hz.symm))
  filter_upwards [h] with ω hω
  rw [integral_indicator_one hNm] at hω
  have h0 : besselTransitionKernel (Module.finrank ℝ E) (t - s) ‖ξ ω + W s ω‖₊ N = 0 := by
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using hω.symm
  exact integral_congr_ae ((ae_iff.2 (measure_mono_null hsub h0)).mono fun y hy ↦ hy.symm)

end TauCeti.Probability
