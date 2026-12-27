/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Finset.Insert

/-!
# Common left multiples in left Ore sets, and transport of Ore sets

The left Ore condition gives every element `s` of a left Ore set `S` and every `t ∈ S` a common
left multiple `s' * s = r * t` with `s' ∈ S`. Iterating, finitely many elements of `S` have a
common left multiple in `S` (`Finset.exists_forall_eq_mul_of_oreSet`). This is how fractions with
finitely many denominators are brought to a common denominator, for instance the coefficients of
a polynomial over an Ore localization.

A monoid isomorphism `e : M ≃* M'` carries left Ore sets of `M` to left Ore sets of `M'`
(`MulEquiv.nonempty_oreSet_map`). This transfers the left Ore condition from a model of a ring,
such as an Ore extension, to an isomorphic subring.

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

namespace MulEquiv

variable {M M' : Type*} [Monoid M] [Monoid M']

/-- **Transport of left Ore sets.** The image of a left Ore set under a monoid isomorphism is a
left Ore set. -/
theorem nonempty_oreSet_map (e : M ≃* M') (S : Submonoid M) [OreSet S] :
    Nonempty (OreSet (S.map e)) := by
  let f (s : S.map e) : S := ⟨e.symm s, by
    obtain ⟨t, ht, hts⟩ := Submonoid.mem_map.1 s.property
    simpa [← hts] using ht⟩
  let g (s : S) : S.map e := ⟨e s, Submonoid.mem_map_of_mem e s.property⟩
  exact ⟨{
    ore_right_cancel r₁ r₂ s h := by
      obtain ⟨u, hu⟩ := ore_right_cancel (e.symm r₁) (e.symm r₂) (f s) <| by
        simpa [f] using congrArg e.symm h
      exact ⟨g u, by simpa [g] using congrArg e hu⟩
    oreNum r s := e (oreNum (e.symm r) (f s))
    oreDenom r s := g (oreDenom (e.symm r) (f s))
    ore_eq r s := by simpa [f, g] using congrArg e (ore_eq (e.symm r) (f s)) }⟩

end MulEquiv
