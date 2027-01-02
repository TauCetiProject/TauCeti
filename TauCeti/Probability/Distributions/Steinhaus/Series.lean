/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Comparison
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.ProductSeries

/-!
# From phase series to sign series on real subspaces

A series of real Bochner functions may be estimated after an isometric embedding
into a complex space. If the phase series there converges, the original series
with independent real signs converges as well, and the two product norms agree
up to a factor of `π / 2` in either direction.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Section 6.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Real

namespace TauCeti

open Probability

/-- Transfer a convergent Steinhaus series to any realization of independent signs.
The isometry need only identify the individual Bochner coefficients. -/
theorem IndependentPhases.exists_tendsto_eLpNorm_sum_smul_rademacher
    {ι Ω Ω' α E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {P : Measure Ω} {Q : Measure Ω'} {μ : Measure α} [SFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ι → Ω → Circle} {ε : ι → Ω' → ℝ}
    (hr : IndependentPhases P r) (hi : iIndepFun ε Q)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure Q)
    (J : Lp E p μ →ₗᵢ[ℝ] Lp Y p μ) {f : ι → Lp E p μ} {g : ι → Lp Y p μ}
    (hJ : ∀ i, J (f i) = g i) {F : Lp Y p (P.prod μ)}
    (hF : Tendsto (fun s : Finset ι ↦ eLpNorm (fun z ↦
      (∑ i ∈ s, (r i z.1 : ℂ) • g i z.2) - F z) p (P.prod μ)) atTop (𝓝 0)) :
    ∃ G : Lp E p (Q.prod μ), Tendsto (fun s : Finset ι ↦ eLpNorm (fun z ↦
      (∑ i ∈ s, ε i z.1 • f i z.2) - G z) p (Q.prod μ)) atTop (𝓝 0) ∧
      ‖G‖ₑ ≤ ENNReal.ofReal (π / 2) * ‖F‖ₑ ∧ ‖F‖ₑ ≤ ENNReal.ofReal (π / 2) * ‖G‖ₑ := by
  have he (s : Finset ι) : rademacherMeasure.lawNorm p (fun i : s ↦ g i) =
      rademacherMeasure.lawNorm p (fun i : s ↦ f i) := by
    simp only [← hJ, J.lawNorm_comp]
  have hc : ((NNReal.pi / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (π / 2) := by
    simp [ENNReal.coe_nnreal_eq (NNReal.pi / 2)]
  rw [← hc]
  have hiℂ := hr.independent.comp (fun _ z ↦ (z : ℂ)) fun _ ↦ Circle.measurable_coe
  refine hiℂ.exists_tendsto_eLpNorm_sum_smul_prod_of_lawNorm_le
    (f := g) (g := f) hi hr.hasLaw_phaseLaw hε
    (fun i ↦ hr.memLp_comp i (f := fun z ↦ (z : ℂ)) (by fun_prop) p)
    (fun i ↦ (hε i).memLp_rademacherMeasure p) ?_ ?_ hF
  · intro s
    rw [← he, hc]
    exact Measure.lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw Fact.out _
  · intro s
    rw [← he, hc]
    exact Measure.lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure Fact.out _

end TauCeti
