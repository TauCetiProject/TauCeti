/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.Data.Finset.Insert

/-!
# Common left multiples in left Ore sets

The left Ore condition gives every element `s` of a left Ore set `S` and every `t ∈ S` a common
left multiple `s' * s = r * t` with `s' ∈ S`. Iterating, finitely many elements of `S` have a
common left multiple in `S` (`Finset.exists_forall_eq_mul_of_oreSet`). This is how fractions with
finitely many denominators are brought to a common denominator, for instance the coefficients of
a polynomial over an Ore localization.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Proposition 2.2, p. 421.
-/

public section

open OreLocalization

namespace Finset

variable {M : Type*} [Monoid M] {S : Submonoid M} [OreSet S]

/-- **Common left multiples in a left Ore set.** For a finite family `s` of elements of a left Ore
set `S`, some `s' ∈ S` is a left multiple `s' = rᵢ * sᵢ` of every member of the family. -/
theorem exists_forall_eq_mul_of_oreSet {ι : Type*} (t : Finset ι) (s : ι → S) :
    ∃ s' : S, ∀ i ∈ t, ∃ r : M, (s' : M) = r * s i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j t _ ih =>
    obtain ⟨s', hs'⟩ := ih
    refine ⟨oreDenom (s' : M) (s j) * s', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨oreNum (s' : M) (s i), by rw [Submonoid.coe_mul, ore_eq]⟩
    · obtain ⟨r, hr⟩ := hs' i hi
      exact ⟨oreDenom (s' : M) (s j) * r, by rw [Submonoid.coe_mul, hr, mul_assoc]⟩

end Finset
