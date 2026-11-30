/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.RingTheory.Ideal.Pointwise
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Splitting in a CM field

A prime of the maximal real subfield splits in the CM field exactly when complex conjugation
moves a prime above it. This criterion needs no unramifiedness assumption.
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

namespace Ideal

/-- A prime of the maximal real subfield has two primes above it exactly when complex conjugation
moves a given prime above it. -/
theorem ncard_primesOver_under_maximalRealSubfield_eq_two_iff
    {K : Type*} [Field K] [NumberField K] [IsCMField K] (P : Ideal (𝓞 K)) [P.IsPrime] :
    ((P.under (𝓞 (maximalRealSubfield K))).primesOver (𝓞 K)).ncard = 2 ↔ complexConj K • P ≠ P := by
  rw [← Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K,
    NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot (maximalRealSubfield K) K _ P]
  constructor
  · intro h hc
    have hmem := MulAction.mem_stabilizer_iff.mpr hc
    exact complexConj_ne_one K (Subgroup.mem_bot.mp (h ▸ hmem))
  · intro h
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq _ _
      (complexConj_ne_one K) g with h₁ | hc
    · exact h₁
    · exact (h (MulAction.mem_stabilizer_iff.mp (hc ▸ hg))).elim

end Ideal
