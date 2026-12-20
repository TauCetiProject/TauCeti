/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Probability.Independence.PhaseContraction

/-!
# The contraction principle for random norms

For a coefficient law `ν` that is invariant under multiplication by every scalar of modulus one,
multiplying the vectors of a finite tuple by scalars of modulus at most `M` multiplies its random
norm `MeasureTheory.Measure.lawNorm ν s` by at most `M`, at every moment `1 ≤ s ≤ ∞`. Over `ℝ`
this covers real signs, and over `ℂ` it covers Haar phases, for complex coefficients. No moment
assumption on `ν` and no completeness of the vector space are needed.

The estimate is the special case of
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_of_phase_invariant_except_one` for the
independent coordinates of the product measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 5–10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞}

/-- **Contraction principle.** For a coefficient law invariant under all scalars of modulus one,
coefficients of modulus at most `M` multiply the random norm by at most `M`, at every moment
`1 ≤ s ≤ ∞`. -/
theorem lawNorm_smul_le_of_norm_le (hν : TauCeti.SymmetricLaw 𝕜 id ν) (hs : 1 ≤ s)
    {a : ι → 𝕜} {M : ℝ≥0} (ha : ∀ i, ‖a i‖ ≤ M) (x : ι → E) :
    lawNorm ν s (fun i ↦ a i • x i) ≤ M * lawNorm ν s x := by
  borelize E
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp
  have hcoord (i : ι) : IdentDistrib (fun z : ι → 𝕜 ↦ z i) id (Measure.pi fun _ ↦ ν) ν :=
    ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
      simp [(measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq]⟩
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i • x i) (Measure.pi fun _ ↦ ν) :=
    iIndepFun_pi (X := fun i (c : 𝕜) ↦ c • x i)
      fun i ↦ (measurable_id.smul_const (x i)).aemeasurable
  have hsymm (i : ι) (b : 𝕜) (hb : ‖b‖ = 1) : IdentDistrib (fun z : ι → 𝕜 ↦ b • (z i • x i))
      (fun z ↦ z i • x i) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
    simp_rw [← smul_assoc]
    exact ((((hcoord i).comp (measurable_const_smul b)).trans
      (TauCeti.symmetricLaw_iff.1 hν b hb)).trans
      (hcoord i).symm).comp (measurable_id.smul_const (x i))
  simp_rw [lawNorm_def, smul_comm _ (a _)]
  exact hind.eLpNorm_sum_smul_le_of_phase_invariant_except_one
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i)) j
    (fun i _ ↦ hsymm i) ha hs

end MeasureTheory.Measure
