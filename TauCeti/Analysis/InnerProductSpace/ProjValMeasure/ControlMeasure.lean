/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Bases

/-!
# Finite control measures for projection-valued measures

A countable family with dense linear span detects the zero projections of a
normalized PVM through its diagonal measures. The sum of those measures is
s-finite; Mathlib's finite equivalent measure then has exactly the PVM's
almost-everywhere filter, including predicates with nonmeasurable failure sets.
A separable Hilbert space supplies such a family without a nontriviality assumption.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS, 2009, Section 3.1,
  for diagonal spectral measures and spectral null sets.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.ProjValMeasure

variable {X H J : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A total vector family detects zero measurable spectral projections through
its diagonal scalar measures. The family need not be countable or orthogonal. -/
theorem proj_eq_zero_iff_forall_diag_apply_eq_zero_of_total (P : ProjValMeasure X H)
    (u : J → H) (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    {B : Set X} (hB : MeasurableSet B) :
    P.proj B hB = 0 ↔ ∀ j, P.diag (u j) B = 0 := by
  refine ⟨fun h j => (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).1 h (u j),
    fun h => ?_⟩
  have hspan : Submodule.span ℂ (Set.range u) ≤ (P.proj B hB).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact (P.diag_apply_eq_zero_iff hB (u j)).1 (h j)
  have hclosure := (Submodule.span ℂ (Set.range u)).topologicalClosure_minimal
    hspan (P.proj B hB).isClosed_ker
  rw [htotal] at hclosure
  ext x
  change P.proj B hB x = 0
  exact hclosure (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H))

/-- Every diagonal measure is absolutely continuous with respect to the sum
of diagonal measures of a total family, even for an uncountable family. -/
theorem absolutelyContinuous_diag_sum_of_total (P : ProjValMeasure X H)
    (u : J → H) (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (x : H) : P.diag x ≪ Measure.sum (fun j => P.diag (u j)) := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hzero => ?_
  have hproj : P.proj B hB = 0 :=
    (P.proj_eq_zero_iff_forall_diag_apply_eq_zero_of_total u htotal hB).2
      ((Measure.sum_apply_eq_zero' hB).1 hzero)
  exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).1 hproj x

/-- A countable total family yields a finite measure with exactly the PVM's
null sets and almost-everywhere filter. The null-set statement covers all sets. -/
theorem exists_isFiniteMeasure_ae_eq_of_total [Countable J] (P : ProjValMeasure X H)
    (u : J → H) (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      (∀ s : Set X, ν s = 0 ↔ ∀ x : H, P.diag x s = 0) ∧ MeasureTheory.ae ν = P.ae := by
  let ρ : Measure X := Measure.sum (fun j => P.diag (u j))
  obtain ⟨ν, hfinite, hρν, hνρ⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  have hnull (s : Set X) : ν s = 0 ↔ ∀ x : H, P.diag x s = 0 := by
    refine ⟨fun hs x => ((P.absolutelyContinuous_diag_sum_of_total u htotal x).trans hρν)
      hs, fun hs => hνρ ?_⟩
    change Measure.sum (fun j => P.diag (u j)) s = 0
    exact Measure.sum_apply_eq_zero.mpr fun j => hs (u j)
  refine ⟨ν, hfinite, hnull, ?_⟩
  apply Filter.ext
  intro s
  rw [MeasureTheory.mem_ae_iff, P.mem_ae_iff]
  exact hnull sᶜ

/-- Every PVM on a separable Hilbert space has a finite measure with exactly
its null sets and almost-everywhere filter; the zero Hilbert space is included. -/
theorem exists_isFiniteMeasure_ae_eq [TopologicalSpace.SeparableSpace H]
    (P : ProjValMeasure X H) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      (∀ s : Set X, ν s = 0 ↔ ∀ x : H, P.diag x s = 0) ∧ MeasureTheory.ae ν = P.ae := by
  let u : ℕ → H := TopologicalSpace.denseSeq H
  have hdense : Dense (Set.range u) := TopologicalSpace.denseRange_denseSeq H
  have hspan : Dense (Submodule.span ℂ (Set.range u) : Set H) :=
    hdense.mono Submodule.subset_span
  exact P.exists_isFiniteMeasure_ae_eq_of_total u
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hspan)

end TauCeti.ProjValMeasure
