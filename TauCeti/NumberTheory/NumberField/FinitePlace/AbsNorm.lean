/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Finite places of large norm

A number field has infinitely many finite places (the `Infinite (HeightOneSpectrum (𝓞 K))`
instance of `FinitePlace/Basic.lean`) but only finitely many of norm at most a given bound
(Mathlib's `Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le`). So outside any finite
set of finite places there is one of norm above any bound
(`NumberField.HeightOneSpectrum.exists_notMem_lt_absNorm`).
-/

public section

open IsDedekindDomain

namespace NumberField.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- Outside a finite set `S` of finite places there is a finite place of absolute norm larger
than any given bound `N`. -/
theorem exists_notMem_lt_absNorm {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (N : ℕ) :
    ∃ v ∉ S, N < Ideal.absNorm v.asIdeal := by
  obtain ⟨v, hv⟩ := (hS.union
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le N)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hv
  exact ⟨v, hv.1, hv.2⟩

end NumberField.HeightOneSpectrum
