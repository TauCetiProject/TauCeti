/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Elements supported at one finite place

Since the class group of a number field is finite, a power of every prime of its ring of integers
is principal. A generator of the power of the prime of a finite place `w` with exponent the class
number has absolute value less than `1` at `w` and `1` at every other finite place. Comparing the
values of two families of absolute values at such an element isolates their members at `w`.

## Main results

* `NumberField.FinitePlace.exists_apply_lt_one_and_forall_ne_apply_eq_one`: an element with
  absolute value less than `1` at a given finite place and `1` at every other one.
-/

public section

open IsDedekindDomain NumberField

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- For each finite place `w` of a number field, some nonzero element has absolute value less than
`1` at `w` and `1` at every other finite place: a generator of the power of the prime of `w` with
exponent the class number. -/
theorem exists_apply_lt_one_and_forall_ne_apply_eq_one (w : FinitePlace K) :
    ∃ y : K, y ≠ 0 ∧ w y < 1 ∧ ∀ w', w' ≠ w → w' y = 1 := by
  set 𝔓 := w.maximalIdeal
  have hw : FinitePlace.mk 𝔓 = w := w.mk_maximalIdeal
  obtain ⟨g, hg⟩ := (ClassGroup.isPrincipal_pow_card 𝔓.asIdeal).principal
  have hh : Nat.card (ClassGroup (𝓞 K)) ≠ 0 := Nat.card_pos.ne'
  have hmem : g ∈ 𝔓.asIdeal ^ Nat.card (ClassGroup (𝓞 K)) :=
    hg ▸ Submodule.mem_span_singleton_self g
  refine ⟨g, ?_, ?_, fun w' hw' ↦ ?_⟩
  · exact RingOfIntegers.coe_ne_zero_iff.mpr (𝔓.ne_zero_of_span_singleton_eq_pow hg.symm)
  · rw [← hw, mk_apply_coe_lt_one_iff]
    exact Ideal.pow_le_self hh hmem
  · rw [← w'.mk_maximalIdeal, mk_apply_coe_eq_one_iff]
    intro hgw
    have hle : 𝔓.asIdeal ≤ w'.maximalIdeal.asIdeal := by
      refine w'.maximalIdeal.isPrime.le_of_pow_le (n := Nat.card (ClassGroup (𝓞 K))) ?_
      rw [hg]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hgw
    refine hw' ?_
    rw [← hw, ← w'.mk_maximalIdeal,
      HeightOneSpectrum.ext (𝔓.isMaximal.eq_of_le w'.maximalIdeal.isPrime.ne_top hle)]

end NumberField.FinitePlace
