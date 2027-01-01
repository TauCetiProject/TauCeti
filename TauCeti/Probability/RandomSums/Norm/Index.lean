/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Reindexing and zero padding of random sums

Reindexing a finite tuple preserves its random norm for any coefficient law. Hence a comparison of
random norms on tuples indexed by `Fin n` holds on tuples with any finite index type
(`MeasureTheory.Measure.lawNorm_le_mul_of_forall_fin`).
For probability laws, inserting zero coordinates also preserves the random norm,
including at the essential supremum and when the law has no finite moments.
These identities allow finite type and cotype tests to be transported between
index types and compared at different lengths.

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

/-- A comparison of random norms on all tuples indexed by `Fin n` holds on tuples with any finite
index type, with the same multiplier. -/
theorem lawNorm_le_mul_of_forall_fin {μ : Measure 𝕜} {p q C : ℝ≥0∞}
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ q x ≤ C * lawNorm ν p x) (x : ι → E) :
    lawNorm μ q x ≤ C * lawNorm ν p x := by
  simpa only [lawNorm_comp_equiv] using h _ (x ∘ (Fintype.equivFin ι).symm)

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

end MeasureTheory.Measure
