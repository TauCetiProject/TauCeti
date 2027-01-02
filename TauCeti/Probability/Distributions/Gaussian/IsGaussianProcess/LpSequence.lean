/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Limit

/-!
# Random elements of `ℓᵖ` with Gaussian coordinates

Let `E` be a separable real normed space, `ι` a countable index type and `1 ≤ p < ∞`. If the
coordinates of a random element `Y` of `ℓᵖ(ι, E)` form a Gaussian process, then `Y` has a Gaussian
law on `ℓᵖ(ι, E)`. Indeed, it is the almost sure limit of its finite truncations, which are linear
images of Gaussian vectors. Almost everywhere measurability of `Y` is part of
the conclusion, and neither a bound on the moments of the coordinates nor their independence is
assumed. For `p = ∞` the statement fails, since `Y` need not be measurable for the Borel σ-algebra
of `ℓ^∞(ι, E)`.

If a Gaussian process `X` itself is not in `ℓᵖ`, nonzero weights `c i` may put the family
`c i • X i` there almost surely (`MeasureTheory.exists_pos_ae_memℓp` supplies such weights). This
weighted family is then a Gaussian random element of `ℓᵖ(ι, E)`, and dividing by the weights
recovers the law of `X` on the product space `ι → E`. Hence Gaussian laws on `ι → E` can be compared
through Gaussian measures on the separable Banach space `ℓᵖ(ι, E)`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_lp`: a random element of `ℓᵖ(ι, E)` whose
  coordinates form a Gaussian process has a Gaussian law.
* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_ofCoeffs_smul_and_map_map_eq`: the weighted
  embedding of a Gaussian process in `ℓᵖ(ι, E)` has a Gaussian law, from which the law of the
  process is recovered.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable ι]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [MeasurableSpace (lp (fun _ : ι ↦ E) p)]
  [BorelSpace (lp (fun _ : ι ↦ E) p)]

/-- **Random sequences with Gaussian coordinates are Gaussian in `ℓᵖ`.** Let `1 ≤ p < ∞`, let `ι`
be countable, and let `E` be a separable real normed space. If the coordinates of
`Y : Ω → ℓᵖ(ι, E)` form a Gaussian process, then `Y` has a Gaussian law. -/
theorem IsGaussianProcess.hasGaussianLaw_lp (hp : p ≠ ∞) {Y : Ω → lp (fun _ : ι ↦ E) p}
    (hY : IsGaussianProcess (fun i ω ↦ Y ω i) P) :
    HasGaussianLaw Y P := by
  classical
  -- The truncation of `Y` to a finite set `s` is a linear image of the vector `(Y i)_{i ∈ s}`.
  have hs (s : Finset ι) : HasGaussianLaw (fun ω ↦ ∑ i ∈ s, lp.single p i (Y ω i)) P := by
    have h := (hY.hasGaussianLaw s).map_fun (∑ i : s,
      (lp.singleContinuousLinearMap ℝ (fun _ : ι ↦ E) p i).comp (.proj i))
    simpa [Finset.sum_attach s fun i ↦ lp.single p i (Y _ i)] using h
  have hlim (ω : Ω) := lp.hasSum_single hp (Y ω)
  exact hasGaussianLaw_of_ae_tendsto (l := atTop) hs
    (aemeasurable_of_tendsto_metrizable_ae _ (fun s ↦ (hs s).aemeasurable) (.of_forall hlim))
    (.of_forall hlim)

/-- **Weighted embedding of a Gaussian process in `ℓᵖ`.** Let `1 ≤ p < ∞`, let `ι` be countable,
and let `X` be a Gaussian process with values in a separable real normed space `E`. If the nonzero
weights `c i` put `(c i • X i ω)ᵢ` in `ℓᵖ` for almost every `ω`, then this weighted family has a
Gaussian law on `ℓᵖ(ι, E)`, and the image of that law under `y ↦ ((c i)⁻¹ • y i)ᵢ` is the law of `X`
on `ι → E`. -/
theorem IsGaussianProcess.hasGaussianLaw_ofCoeffs_smul_and_map_map_eq (hp : p ≠ ∞)
    {X : ι → Ω → E} (hX : IsGaussianProcess X P) {c : ι → ℝ} (hc : ∀ i, c i ≠ 0)
    (hXc : ∀ᵐ ω ∂P, Memℓp (fun i ↦ c i • X i ω) p) :
    HasGaussianLaw (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ E) p fun i ↦ c i • X i ω) P ∧
      (P.map fun ω ↦ lp.ofCoeffs (E := fun _ ↦ E) p fun i ↦ c i • X i ω).map
        (fun y i ↦ (c i)⁻¹ • y i) = P.map fun ω i ↦ X i ω := by
  have hT : HasGaussianLaw (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ E) p fun i ↦ c i • X i ω) P :=
    IsGaussianProcess.hasGaussianLaw_lp hp <|
      (hX.smul c).congr fun i ↦ hXc.mono fun ω hω ↦ (lp.ofCoeffs_apply hω i).symm
  have hG : Measurable fun (y : lp (fun _ : ι ↦ E) p) i ↦ (c i)⁻¹ • y i := .of_eval fun i ↦
    (lp.lipschitzWith_one_eval p i).continuous.measurable.const_smul _
  refine ⟨hT, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hT.aemeasurable]
  refine Measure.map_congr (hXc.mono fun ω hω ↦ ?_)
  ext i
  simp [hω, hc i]

end ProbabilityTheory
