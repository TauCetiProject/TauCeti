/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Reindexing and zero padding of random sums

Reindexing a finite tuple preserves its random norm for any coefficient law.
For probability laws, inserting zero coordinates also preserves the random norm,
including at the essential supremum and when the law has no finite moments.
These identities allow finite type and cotype tests to be transported between
index types and compared at different lengths.
Restricting to a single row of an array indexed by `ι × κ` likewise shows that the `Lᵖ`
norm of the `ℓᵖ`-valued random row sums equals the `ℓᵖ` norm of their individual `Lᵖ` norms
(`MeasureTheory.Measure.eLpNorm_toLp_sum_smul_eq_eLpNorm_count_lawNorm`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.1 and 7.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- Relabelling a finite tuple preserves its random norm for every coefficient law. -/
@[simp]
theorem lawNorm_comp_equiv (e : ι ≃ κ) (x : κ → E) :
    lawNorm ν s (x ∘ e) = lawNorm ν s x := by
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x (e i))
      (Measure.pi fun _ : ι ↦ ν) := by
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ
      fun i _ ↦
        (measurable_pi_apply i).stronglyMeasurable.smul_const (x (e i))).aestronglyMeasurable
  have h := eLpNorm_comp_measurePreserving (p := s) hm
    (TauCeti.measurePreserving_pi_comp_equiv (fun _ : κ ↦ ν) e)
  have hsum (z : κ → 𝕜) : ∑ i, z (e i) • x (e i) = ∑ j, z j • x j :=
    e.sum_comp (fun j ↦ z j • x j)
  simpa only [lawNorm_def, Function.comp_def, hsum] using h.symm

/-- Inserting zero coordinates along an injection preserves the random norm for a probability
coefficient law. No finiteness of the moment is required. -/
@[simp]
theorem lawNorm_extend_zero [IsProbabilityMeasure ν] (e : ι ↪ κ) (x : ι → E) :
    lawNorm ν s (Function.extend e x 0) = lawNorm ν s x := by
  classical
  have hsum (z : κ → 𝕜) : ∑ j, z j • Function.extend e x 0 j = ∑ i, z (e i) • x i := by
    refine (Fintype.sum_of_injective e e.injective _ _ ?_ ?_).symm
    · intro j hj
      rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, smul_zero]
    · intro i
      rw [e.injective.extend_apply]
  rw [lawNorm_def, lawNorm_def]
  simp_rw [hsum]
  exact eLpNorm_comp_measurePreserving
    (Finset.stronglyMeasurable_fun_sum Finset.univ
      fun i _ ↦ (measurable_pi_apply i).stronglyMeasurable.smul_const (x i)).aestronglyMeasurable
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : κ ↦ ν) e)

/-- The matching moment of the finite sequence of row sums is the sequence norm of
the individual row moments. Entries outside the selected row integrate out. -/
theorem eLpNorm_toLp_sum_smul_eq_eLpNorm_count_lawNorm [IsProbabilityMeasure ν]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fact (1 ≤ s)] (x : ι × κ → E) :
    eLpNorm (fun z : ι × κ → 𝕜 ↦ WithLp.toLp s (fun i ↦ ∑ j, z (i, j) • x (i, j))) s
        (Measure.pi fun _ : ι × κ ↦ ν) =
      eLpNorm (fun i ↦ lawNorm ν s (fun j ↦ x (i, j))) s Measure.count := by
  -- Pass to the real norms of the row sums, which live in a normed space.
  have hrow (i : ι) : Continuous (fun z : ι × κ → 𝕜 ↦ ∑ j, z (i, j) • x (i, j)) := by fun_prop
  have hnorm : eLpNorm (fun z : ι × κ → 𝕜 ↦ WithLp.toLp s (fun i ↦ ∑ j, z (i, j) • x (i, j))) s
        (Measure.pi fun _ : ι × κ ↦ ν) =
      eLpNorm (fun z : ι × κ → 𝕜 ↦ WithLp.toLp s (fun i ↦ ‖∑ j, z (i, j) • x (i, j)‖)) s
        (Measure.pi fun _ : ι × κ ↦ ν) :=
    eLpNorm_congr_eNorm_ae
      (by fun_prop : Continuous (fun z : ι × κ → 𝕜 ↦
        WithLp.toLp s (fun i ↦ ∑ j, z (i, j) • x (i, j)))).aestronglyMeasurable
      (by fun_prop : Continuous (fun z : ι × κ → 𝕜 ↦
        WithLp.toLp s (fun i ↦ ‖∑ j, z (i, j) • x (i, j)‖))).aestronglyMeasurable
      (.of_forall fun z ↦ by
        simp only [← ofReal_norm]
        exact congrArg ENNReal.ofReal
          (PiLp.norm_norm (WithLp.toLp s fun i ↦ ∑ j, z (i, j) • x (i, j))).symm)
  rw [hnorm, ← eLpNorm_count_eLpNorm_eval_piLp]
  congr 1
  funext i
  rw [lawNorm_def]
  refine (eLpNorm_congr_eNorm_ae (hrow i).norm.aestronglyMeasurable
    (hrow i).aestronglyMeasurable (.of_forall fun _ ↦ eNorm_norm _)).trans ?_
  exact eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous (fun z : κ → 𝕜 ↦ ∑ j, z j • x (i, j))).aestronglyMeasurable
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι × κ ↦ ν)
      (Function.Embedding.sectR i κ))

end MeasureTheory.Measure
