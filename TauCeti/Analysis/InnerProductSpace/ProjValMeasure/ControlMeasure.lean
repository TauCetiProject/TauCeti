/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MaximalVector

/-!
# Finite control measures for projection-valued measures

A countable family with dense linear span detects the zero projections of a
normalized PVM through its diagonal measures. The diagonal measure of a maximal spectral
vector is a finite measure with exactly the PVM's almost-everywhere filter, including
predicates with nonmeasurable failure sets.
A separable Hilbert space supplies such a family without a nontriviality assumption.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, first edition, AMS, 2009,
  Sections 3.1 and 3.3, Lemma 3.16, for spectral and maximal spectral measures.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.ProjValMeasure

variable {X H J : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A countable total family yields a finite measure with exactly the PVM's
null sets and almost-everywhere filter. -/
theorem exists_isFiniteMeasure_ae_eq_of_dense_span [Countable J] (P : ProjValMeasure X H)
    (u : J → H) (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      MeasureTheory.ae ν = P.ae := by
  obtain ⟨ψ, hψ⟩ := P.exists_isMaximalSpectralVector_of_dense_span u htotal
  exact ⟨P.diag ψ, inferInstance, (P.isMaximalSpectralVector_iff_ae_diag_eq_ae ψ).1 hψ⟩

/-- Every PVM on a separable Hilbert space has a finite measure with exactly
its null sets and almost-everywhere filter; the zero Hilbert space is included. -/
theorem exists_isFiniteMeasure_ae_eq [TopologicalSpace.SeparableSpace H]
    (P : ProjValMeasure X H) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      MeasureTheory.ae ν = P.ae := by
  obtain ⟨ψ, hψ⟩ := P.exists_isMaximalSpectralVector
  exact ⟨P.diag ψ, inferInstance, (P.isMaximalSpectralVector_iff_ae_diag_eq_ae ψ).1 hψ⟩

end TauCeti.ProjValMeasure
