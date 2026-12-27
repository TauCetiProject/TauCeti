/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.RademacherProjection
import TauCeti.Analysis.Fourier.BooleanCube.Observation
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Rademacher projection bounds on arbitrary probability spaces

An upper randomized cube bound controls the first-order projection associated with
any finite family of independent fair signs on any probability space, with the same
constant. Inputs need not be functions of the signs: conditioning on their joint
observation preserves every first-order coefficient and decreases the input norm.

Signs take values in `ℤˣ`, the existing two-element sign type used for Rademacher sums.
The observation formulation also accepts a measure-preserving map to a Boolean cube directly.
The estimates include the endpoint exponent one, require only integrability of the input,
and use no lower randomized bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 309–311.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {ι E Ω : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω}
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- An upper randomized cube bound controls the first-order projection along any
uniform Boolean observation. The input need not be measurable with respect to the
observation. -/
theorem CubeRandomBound.eLpNorm_sum_walsh_smul_integral_le
    (hC : CubeRandomBound E true p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {r : Ω → (ι → ZMod 2)} (hr : MeasurePreserving r μ (uniformOn Set.univ))
    {f : Ω → E} (hf : Integrable f μ) :
    eLpNorm (fun ω ↦ ∑ i, walsh {i} (r ω) •
      ∫ η, walsh {i} (r η) • f η ∂μ) p μ ≤ C * eLpNorm f p μ := by
  classical
  obtain ⟨g, -, hg⟩ :=
    (stronglyMeasurable_condExp : StronglyMeasurable[MeasurableSpace.comap r inferInstance]
      (μ[f | MeasurableSpace.comap r inferInstance])).exists_eq_measurable_comp
  have hcoeff (i : ι) := walshCoeff_eq_integral_of_condExp_eq_comp hr hf hg {i}
  have heq : (fun ω ↦ ∑ i, walsh {i} (r ω) •
      ∫ η, walsh {i} (r η) • f η ∂μ) = rademacherProjection g ∘ r := by
    ext ω
    simp only [Function.comp_apply, rademacherProjection_apply, hcoeff]
  rw [heq, eLpNorm_comp_measurePreserving .of_discrete hr]
  refine (hC.eLpNorm_rademacherProjection_le hp hptop g).trans ?_
  gcongr
  rw [← eLpNorm_comp_measurePreserving (.of_discrete : AEStronglyMeasurable g _) hr, ← hg]
  exact eLpNorm_condExp_le_eLpNorm f hp

/-- Independent fair signs give the Rademacher projection estimate with the upper
randomized cube constant. The estimate holds on every probability space, including
for inputs depending on additional randomness. -/
theorem CubeRandomBound.eLpNorm_sum_independent_sign_smul_integral_le
    (hC : CubeRandomBound E true p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {r : ι → Ω → ℤˣ} (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i, μ.map (r i) = uniformOn Set.univ)
    {f : Ω → E} (hf : Integrable f μ) :
    eLpNorm (fun ω ↦ ∑ i, r i ω •
      ∫ η, r i η • f η ∂μ) p μ ≤ C * eLpNorm f p μ := by
  classical
  have hmap : MeasurePreserving (fun ω i ↦ r i ω) μ (uniformOn Set.univ) := by
    refine ⟨Measurable.of_eval hr, ?_⟩
    rw [hind.map_fun_eq_pi_map (fun i ↦ (hr i).aemeasurable), Probability.uniformOn_univ_pi]
    simp only [hfair]
  have hcube := ((signCubeEquiv ι).measurePreserving_uniformOn_univ
    (.of_discrete : Measurable (signCubeEquiv ι))).comp hmap
  simpa only [Function.comp_apply, walsh_singleton_signCubeEquiv,
    Int.cast_smul_eq_zsmul, Units.smul_def] using
    hC.eLpNorm_sum_walsh_smul_integral_le hp hptop hcube hf

end TauCeti.UMD
