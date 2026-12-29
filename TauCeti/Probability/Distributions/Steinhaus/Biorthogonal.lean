/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Basic
public import TauCeti.Probability.Independence.Integration

/-!
# Self-biorthogonality of independent phases

Independent uniform complex phases are their own biorthogonal tests: the expectation of
one phase times the conjugate of another is the Kronecker delta. Since phases are bounded,
they supply tests at every conjugate exponent pair in finite coefficient projections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and Remark 6.3.6, pp. 29–33.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent uniform complex phases are self-biorthogonal, on any realization and
for any index set. Thus the same phases can be used as the dual coordinate tests. -/
@[simp] theorem IndependentPhases.integral_mul_conj [DecidableEq ι] {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (i j : ι) :
    (∫ ω, (r i ω : ℂ) * (starRingEnd ℂ) (r j ω : ℂ) ∂μ) = if i = j then 1 else 0 := by
  simp only [← RCLike.star_def]
  have := hr.independent.isProbabilityMeasure
  refine integral_mul_star_eq_ite_of_identDistrib_neg (𝕜 := ℂ)
    (fun k l hkl ↦ (hr.independent.indepFun hkl).comp
      Circle.measurable_coe Circle.measurable_coe) ?_ ?_ i j
  · intro k
    have hid : IdentDistrib (fun ω ↦ (-1 : Circle) * r k ω) (r k) μ μ :=
      ⟨((measurable_const_mul _).comp (hr.measurable k)).aemeasurable,
        (hr.measurable k).aemeasurable, hr.map_mul k (-1)⟩
    simpa [Function.comp_def] using hid.comp Circle.measurable_coe
  · intro k
    exact Filter.Eventually.of_forall fun ω ↦ Circle.norm_coe _

end TauCeti
