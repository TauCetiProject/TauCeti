/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The norm of a finite place

A number field has infinitely many finite places (the `Infinite (HeightOneSpectrum (𝓞 K))`
instance of `FinitePlace/Basic.lean`) but only finitely many of norm at most a given bound
(Mathlib's `Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le`). So outside any finite
set of finite places there is one of norm above any bound
(`NumberField.HeightOneSpectrum.exists_notMem_lt_absNorm`).

The norm of a finite place is greater than `1`, hence so is its square root
(`IsDedekindDomain.HeightOneSpectrum.one_lt_sqrt_absNorm`), by whose powers Satake parameters are
normalized. As for the bounds on the norm in Mathlib's file on finite places, only the finiteness of
the quotients matters here.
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

/-- The square root of the norm of a prime `v` of a Dedekind domain with finite quotients, such as
the ring of integers of a number field, is greater than `1`. -/
theorem IsDedekindDomain.HeightOneSpectrum.one_lt_sqrt_absNorm {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Ring.HasFiniteQuotients R] (v : HeightOneSpectrum R) :
    1 < Real.sqrt (Ideal.absNorm v.asIdeal) :=
  Real.lt_sqrt_of_sq_lt (by simpa using Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top)
