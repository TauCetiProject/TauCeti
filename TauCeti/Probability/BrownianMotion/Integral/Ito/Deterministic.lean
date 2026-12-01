/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Deterministic
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry

/-!
# Deterministic integrands in the Itô integral

An Itô integral of a deterministic integrand `f` that is square integrable up to horizon `T`
agrees almost surely at time `T` with its deterministic Wiener integral, without assuming path
continuity of the driving pre-Brownian motion
(`TauCeti.Probability.IsItoIntegral.ae_eq_wienerIntegral`). For a measurable deterministic
integrand in `L²(timeMeasure T)` on every finite horizon, this also yields
`TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_wienerIntegral_of_isItoIntegral` and
characterizes `TauCeti.Probability.IsItoIntegral`
(`TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_wienerIntegral`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W I : ℝ≥0 → Ω → ℝ}

/-- **Deterministic-integrand comparison with the Wiener integral**: an Itô integral of a
deterministic `L²(timeMeasure T)` integrand `f` agrees almost surely at time `T` with its
deterministic Wiener integral, without assuming path continuity of `W`. -/
theorem ae_eq_wienerIntegral {f : ℝ≥0 → ℝ}
    (hI : IsItoIntegral ℱ P W (fun t _ ↦ f t) I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0} (hf : MemLp f 2 (timeMeasure T)) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T (hf.toLp f) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (hI.ae_eq_l2Integral hW (hf.comp_fst P)).trans ?_
  rw [← hW.l2Integral_compMeasurePreserving_fst T (hf.toLp f),
    Lp.toLp_compMeasurePreserving hf (ℱ.measurePreserving_fst_predictableMeasure P T)]
  rfl

end TauCeti.Probability.IsItoIntegral

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- **Deterministic L² bridge.** For a measurable deterministic integrand `h` in `L²` on every
finite horizon, any Itô integral agrees almost surely at each horizon `T` with the Wiener
integral of `h`. -/
theorem ae_eq_wienerIntegral_of_isItoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ≥0 → ℝ} {I : ℝ≥0 → Ω → ℝ} (_hm : Measurable h)
    (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T))
    (hI : IsItoIntegral ℱ P W (fun t _ ↦ h t) I) (T : ℝ≥0) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T ((hLp T).toLp h) :=
  hI.ae_eq_wienerIntegral hW (hLp T)

/-- **Deterministic L² characterization.** For a measurable deterministic integrand `h` in `L²` on
every finite horizon, an almost surely continuous process `I` is an Itô integral of `h` if and
only if `I T` agrees almost surely with the Wiener integral of `h` at every horizon `T`. -/
theorem isItoIntegral_iff_ae_eq_wienerIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ≥0 → ℝ} {I : ℝ≥0 → Ω → ℝ} (hm : Measurable h)
    (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T))
    (hIcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    IsItoIntegral ℱ P W (fun t _ ↦ h t) I ↔
      ∀ T : ℝ≥0, I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T ((hLp T).toLp h) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi := TauCeti.brownianIntegrable_fst (ℱ := ℱ) (P := P) hm hLp
  rw [hW.isItoIntegral_iff_ae_eq_l2Integral hbi hIcont]
  refine forall_congr' fun T ↦ ?_
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T)]

end TauCeti.Probability.IsFilteredPreBrownianReal
