/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Finite control measures for projection-valued measures

A countable family with dense linear span detects the zero projections of a
normalized PVM through its diagonal measures. The sum of those measures is
s-finite; Mathlib's finite equivalent measure then has exactly the PVM's
almost-everywhere filter, including predicates with nonmeasurable failure sets.
A separable Hilbert space supplies such a family without a nontriviality assumption.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, first edition, AMS, 2009,
  Section 3.3, Lemma 3.16, for maximal spectral measures of self-adjoint operators.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.ProjValMeasure

variable {X H J : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A countable total family yields a finite measure with exactly the PVM's
null sets and almost-everywhere filter. The null-set statement covers all sets. -/
theorem exists_isFiniteMeasure_ae_eq_of_dense_span [Countable J] (P : ProjValMeasure X H)
    (u : J → H) (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      MeasureTheory.ae ν = P.ae := by
  let ρ : Measure X := Measure.sum (fun j => P.diag (u j))
  obtain ⟨ν, hfinite, hρν, hνρ⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  have hnull (s : Set X) : ν s = 0 ↔ ∀ x : H, P.diag x s = 0 := by
    refine ⟨fun hs x => ((P.absolutelyContinuous_diag_sum_of_dense_span u htotal x).trans hρν)
      hs, fun hs => hνρ ?_⟩
    dsimp only [ρ]
    exact Measure.sum_apply_eq_zero.mpr fun j => hs (u j)
  refine ⟨ν, hfinite, ?_⟩
  apply Filter.ext
  intro s
  rw [MeasureTheory.mem_ae_iff, P.mem_ae_iff]
  exact hnull sᶜ

/-- Every PVM on a separable Hilbert space has a finite measure with exactly
its null sets and almost-everywhere filter; the zero Hilbert space is included. -/
theorem exists_isFiniteMeasure_ae_eq [TopologicalSpace.SeparableSpace H]
    (P : ProjValMeasure X H) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      MeasureTheory.ae ν = P.ae := by
  let u : ℕ → H := TopologicalSpace.denseSeq H
  have hdense : Dense (Set.range u) := TopologicalSpace.denseRange_denseSeq H
  have hspan : Dense (Submodule.span ℂ (Set.range u) : Set H) :=
    hdense.mono Submodule.subset_span
  exact P.exists_isFiniteMeasure_ae_eq_of_dense_span u
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hspan)

end TauCeti.ProjValMeasure
