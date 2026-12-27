/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Rademacher
import TauCeti.MeasureTheory.Function.LusinN.Hausdorff

/-!
# Immersed pieces of a rectifiable set

A countably `k`-rectifiable null-measurable subset of a Euclidean space is covered, up to a null
set, by countably many immersed measurable pieces of `ℝ^k` contained in it
(`TauCeti.CountablyRectifiable.exists_immersed_cover`). The pieces are the bilipschitz patches of
the set, without the null sets where a patch is not differentiable or its derivative is not
injective.

## References

* H. Federer, *Geometric Measure Theory*, 3.2.
* L. Simon, *Lectures on Geometric Measure Theory*, §11.
-/

public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ} {S : Set V}

/-- **Immersed pieces of a rectifiable set.** A countably `k`-rectifiable null-measurable set `S` is
the union of a `μHE[k]`-null set and of the images of countably many measurable sets `U n ⊆ ℝ^k`
under maps `f n` that are differentiable at every point of `U n`, with injective derivative. -/
theorem CountablyRectifiable.exists_immersed_cover (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ℕ → EuclideanSpace ℝ (Fin k) → V),
      (∀ n, MeasurableSet (U n)) ∧
      (∀ n, ∀ u ∈ U n, DifferentiableAt ℝ (f n) u ∧ Injective (fderiv ℝ (f n) u)) ∧
      (∀ n, f n '' U n ⊆ S) ∧ μHE[k] (S \ ⋃ n, f n '' U n) = 0 := by
  obtain ⟨B, f, K, L, hB, -, hf, -, hsub, hcov⟩ :=
    hS.exists_disjoint_measurable_bilipschitz_cover hSm
  have : IsLocallyFiniteMeasure ((μHE[k] : Measure V).restrict ∅) := by
    rw [Measure.restrict_empty]
    infer_instance
  -- Remove from `B n` a null set containing the points where `f n` is not an immersion.
  let N (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := toMeasurable volume
    {u | ¬(u ∈ B n → DifferentiableAt ℝ (f n) u ∧ Injective (fderiv ℝ (f n) u))}
  have hN (n : ℕ) : volume (N n) = 0 := by
    rw [measure_toMeasurable, ← ae_iff]
    exact (ae_regular_and_density_on_patch (E := ∅) (by simp) (hB n) (hf n).1 (hf n).2).mono
      fun u hu huB ↦ ⟨(hu huB).1, (hu huB).2.1⟩
  have hNi (n : ℕ) : μHE[k] (f n '' N n) = 0 := by
    refine hasLusinN_def.1 (LocallyLipschitzOn.hasLusinN_euclideanHausdorffMeasure
      (s := univ) (hf n).1.locallyLipschitz.locallyLipschitzOn k) _ (subset_univ _) ?_
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hN n]
  refine ⟨fun n ↦ B n \ N n, f, fun n ↦ (hB n).diff (measurableSet_toMeasurable _ _),
    fun n u hu ↦ ?_, fun n ↦ (image_mono sdiff_subset).trans (hsub n), ?_⟩
  · by_contra h
    exact hu.2 (subset_toMeasurable _ _ fun h' ↦ h (h' hu.1))
  · refine measure_mono_null (t := (S \ ⋃ n, f n '' B n) ∪ ⋃ n, f n '' N n) ?_
      (measure_union_null (ae_subset.1 hcov.symm.subset) (measure_iUnion_null hNi))
    rintro x ⟨hxS, hx⟩
    by_cases hxB : x ∈ ⋃ n, f n '' B n
    · obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.1 hxB
      refine .inr (mem_iUnion.2 ⟨n, u, by_contra fun huN ↦ hx ?_, rfl⟩)
      exact mem_iUnion.2 ⟨n, u, ⟨hu, huN⟩, rfl⟩
    · exact .inl ⟨hxS, hxB⟩

end TauCeti
