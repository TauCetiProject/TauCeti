/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import TauCeti.NumberTheory.Enclosure.Archimedean

/-!
# Recovering an integer from an interval

The integers in a closed interval `[a, b]` of an ordered floor ring are those from `⌈a⌉` to
`⌊b⌋`. So the interval contains exactly one integer precisely when `⌈a⌉ = ⌊b⌋`, and
`uniqueInteger` returns that integer in this case and `none` otherwise. For a rational interval
this is an exact, finite test.

Validated numerics uses it to read off an integer from an enclosure. This needs the enclosed real
number to be known in advance to be an integer: `uniqueInteger` only says which integer the
interval contains, not that the enclosed number is one. In particular an enclosure around `0`
does not prove that an arbitrary real number vanishes.

## Main definitions

* `NonemptyInterval.uniqueInteger I`: the unique integer in the interval `I`, if there is exactly
  one.

## Main results

* `NonemptyInterval.uniqueInteger_def`: the definition, restated.
* `NonemptyInterval.uniqueInteger_eq_some_iff`: `I.uniqueInteger = some z` exactly when `z` is the
  only integer in `I`.
* `NonemptyInterval.uniqueInteger_eq_none_iff`: `I.uniqueInteger = none` exactly when `I` does not
  contain exactly one integer.
* `NonemptyInterval.uniqueInteger_mem`: a returned integer lies in `I`.
* `NonemptyInterval.uniqueInteger_pure_intCast`: the singleton interval at an integer returns that
  integer.
* `TauCeti.RealEnclosure.eq_of_uniqueInteger_eq_some`: if an integer `z` has a real enclosure on
  which `uniqueInteger` returns `w`, then `z = w`.

The file ends with computed checks: `[3/4, 5/4]` returns `1`; `[0, 1]` and the singleton `1/2`
return `none`.

## References

* F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*,
  arXiv:1611.02831, §2.3, pp. 3–4.
-/

public section

namespace NonemptyInterval

variable {α : Type*} [Ring α] [LinearOrder α] [FloorRing α]

/-- The unique integer in the closed interval `I`, if `I` contains exactly one integer: this is
`⌈I.fst⌉` when `⌈I.fst⌉ = ⌊I.snd⌋`, and `none` otherwise. -/
def uniqueInteger (I : NonemptyInterval α) : Option ℤ :=
  if ⌈I.fst⌉ = ⌊I.snd⌋ then some ⌈I.fst⌉ else none

/-- `I.uniqueInteger` is `⌈I.fst⌉` when `⌈I.fst⌉ = ⌊I.snd⌋`, and `none` otherwise. -/
theorem uniqueInteger_def (I : NonemptyInterval α) :
    I.uniqueInteger = if ⌈I.fst⌉ = ⌊I.snd⌋ then some ⌈I.fst⌉ else none := (rfl)

/-- `I.uniqueInteger = some z` exactly when `z` is the only integer in `I`. -/
theorem uniqueInteger_eq_some_iff {I : NonemptyInterval α} {z : ℤ} :
    I.uniqueInteger = some z ↔ (z : α) ∈ I ∧ ∀ w : ℤ, (w : α) ∈ I → w = z := by
  have hmem (w : ℤ) : (w : α) ∈ I ↔ ⌈I.fst⌉ ≤ w ∧ w ≤ ⌊I.snd⌋ := by
    rw [NonemptyInterval.mem_def, Int.ceil_le, Int.le_floor]
  simp only [hmem, uniqueInteger]
  split_ifs with h
  · refine ⟨?_, fun ⟨_, hu⟩ ↦ congrArg some (hu _ ⟨le_rfl, h.le⟩)⟩
    rintro ⟨⟩
    exact ⟨⟨le_rfl, h.le⟩, fun w hw ↦ by omega⟩
  · refine ⟨nofun, fun ⟨hz, hu⟩ ↦ (h ?_).elim⟩
    exact (hu _ ⟨le_rfl, hz.1.trans hz.2⟩).trans (hu _ ⟨hz.1.trans hz.2, le_rfl⟩).symm

/-- `I.uniqueInteger = none` exactly when `I` does not contain exactly one integer. -/
theorem uniqueInteger_eq_none_iff {I : NonemptyInterval α} :
    I.uniqueInteger = none ↔ ¬ ∃! z : ℤ, (z : α) ∈ I := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, uniqueInteger_eq_some_iff]
  exact ⟨fun h ⟨z, hz, hu⟩ ↦ h z ⟨hz, hu⟩, fun h z hz ↦ h ⟨z, hz.1, hz.2⟩⟩

/-- An integer returned by `uniqueInteger` lies in the interval. -/
theorem uniqueInteger_mem {I : NonemptyInterval α} {z : ℤ} (h : I.uniqueInteger = some z) :
    (z : α) ∈ I :=
  (uniqueInteger_eq_some_iff.1 h).1

/-- The singleton interval at an integer `z` returns `z`. -/
@[simp]
theorem uniqueInteger_pure_intCast (z : ℤ) :
    (NonemptyInterval.pure (z : α)).uniqueInteger = some z := by
  simp [uniqueInteger]

end NonemptyInterval

namespace TauCeti.RealEnclosure

/-- If an integer `z` has a real enclosure on whose interval `uniqueInteger` returns `w`, then
`z = w`. -/
theorem eq_of_uniqueInteger_eq_some {z w : ℤ} (E : RealEnclosure (z : ℝ))
    (h : E.interval.uniqueInteger = some w) : z = w :=
  (NonemptyInterval.uniqueInteger_eq_some_iff.1 h).2 z <| E.ratCast_mem_Icc_iff.1 <| by
    rw [Rat.cast_intCast]
    exact E.mem_Icc

end TauCeti.RealEnclosure

example : (⟨(3 / 4, 5 / 4), by norm_num⟩ : NonemptyInterval ℚ).uniqueInteger = some 1 := by
  norm_num [NonemptyInterval.uniqueInteger_def]

example : (⟨(0, 1), by norm_num⟩ : NonemptyInterval ℚ).uniqueInteger = none := by
  norm_num [NonemptyInterval.uniqueInteger_def]

example : (NonemptyInterval.pure (1 / 2 : ℚ)).uniqueInteger = none := by
  norm_num [NonemptyInterval.uniqueInteger_def]
