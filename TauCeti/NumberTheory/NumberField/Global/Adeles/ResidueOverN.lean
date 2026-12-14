/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# The finite adele `y / N` supported on a finite set of places

Let `E` be a number field, `P` a finite set of finite places of `E` and `N` a natural number. For
`y : P → ZMod N` the finite adele `y / N` (`TauCeti.residueOverN`) is `y_w / N` at each place `w`
of `P` and `0` at the other places, with `y_w` read as an integer in `[0, N)`.

## Main results

* `TauCeti.residueOverN_apply_of_mem`: at a place `w` of `P`, `y / N` is `y_w / N`.
* `TauCeti.indicatorOne_mul_residueOverN`: `y / N` is supported on `P`, and
  `TauCeti.residueOverN_apply_of_notMem`: it vanishes outside `P`.

## Provenance

Adapted from `New.residueOverN` in `src/New/UpperBound/Objects/LiftLawsModuloN.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

/-- The finite adele `y / N` for `y : P → ZMod N`: at each place `w` of `P` it is `y_w / N`, with
`y_w` read as an integer in `[0, N)`, and at the other places it is `0`. -/
noncomputable def residueOverN (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (y : P → ZMod N) :
    𝔸ᶠ[E] :=
  ∑ w : P, indicatorOne {(w : HeightOneSpectrum (𝓞 E))} *
    algebraMap E 𝔸ᶠ[E] (((y w).val : E) / N)

variable {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}

/-- `y / N` is the sum over the places `w` of `P` of `y_w / N` times the indicator of `w`. -/
theorem residueOverN_def (y : P → ZMod N) : residueOverN P N y =
    ∑ w : P, indicatorOne {(w : HeightOneSpectrum (𝓞 E))} *
      algebraMap E 𝔸ᶠ[E] (((y w).val : E) / N) :=
  (rfl)

/-- `0 / N = 0`. -/
@[simp]
theorem residueOverN_zero : residueOverN P N 0 = 0 := by
  simp [residueOverN_def]

/-- `y / N` is supported on `P`: the indicator of `P` fixes it. -/
theorem indicatorOne_mul_residueOverN (y : P → ZMod N) :
    indicatorOne (P : Set (HeightOneSpectrum (𝓞 E))) * residueOverN P N y = residueOverN P N y := by
  simp only [residueOverN_def, Finset.mul_sum, ← mul_assoc, indicatorOne_mul_indicatorOne]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 w.property)]

/-- `y / N` vanishes at every place outside `P`. -/
@[simp]
theorem residueOverN_apply_of_notMem (y : P → ZMod N) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ P) :
    residueOverN P N y v = 0 := by
  rw [← indicatorOne_mul_residueOverN, FiniteAdeleRing.mul_apply,
    indicatorOne_apply_of_notMem (by simpa), zero_mul]

/-- At a place `w` of `P`, `y / N` is `y_w / N`. -/
@[simp]
theorem residueOverN_apply_of_mem (y : P → ZMod N) (w : P) :
    residueOverN P N y w =
      algebraMap E ((w : HeightOneSpectrum (𝓞 E)).adicCompletion E) (((y w).val : E) / N) := by
  have h : indicatorOne {(w : HeightOneSpectrum (𝓞 E))} * residueOverN P N y =
      indicatorOne {(w : HeightOneSpectrum (𝓞 E))} * algebraMap E 𝔸ᶠ[E] (((y w).val : E) / N) := by
    rw [residueOverN_def, Finset.mul_sum, Finset.sum_eq_single w]
    · rw [← mul_assoc, indicatorOne_mul_indicatorOne, Set.inter_self]
    · intro w' _ hw'
      rw [← mul_assoc, indicatorOne_mul_indicatorOne, Set.singleton_inter_eq_empty.2
        fun h ↦ hw' (Subtype.ext (Set.mem_singleton_iff.1 h).symm), indicatorOne_empty, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ w)).elim
  have hw := congrArg (· (w : HeightOneSpectrum (𝓞 E))) h
  simp only [FiniteAdeleRing.mul_apply, indicatorOne_apply_of_mem (Set.mem_singleton _),
    one_mul] at hw
  exact hw

end TauCeti
