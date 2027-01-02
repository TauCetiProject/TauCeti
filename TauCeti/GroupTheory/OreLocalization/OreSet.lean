/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.GroupTheory.OreLocalization.OreSet
import Mathlib.Algebra.Group.Units.Basic

/-!
# Left Ore sets

Let `f : M → N` be an injective monoid homomorphism that sends the elements of a submonoid `S` of
`M` to units. If every element of `N` is a left fraction `(f s)⁻¹ * f r` with `s ∈ S`, then `S` is a
left Ore set (`OreLocalization.nonempty_oreSet_of_injective`).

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

namespace OreLocalization

variable {M : Type*} [Monoid M] {S : Submonoid M}

/-- **A submonoid of denominators is a left Ore set.** Let `f : M → N` be an injective monoid
homomorphism that sends the elements of `S` to units. If every element of `N` has a multiple by some
`f s` with `s ∈ S` in the range of `f`, then `S` is a left Ore set. -/
theorem nonempty_oreSet_of_injective {N F : Type*} [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (hinj : Function.Injective f) (hf : ∀ s : S, IsUnit (f s))
    (hN : ∀ t, ∃ s : S, f s * t ∈ Set.range f) : Nonempty (OreSet S) := by
  have h (r : M) (s : S) : ∃ (r' : M) (s' : S), s' * r = r' * s := by
    obtain ⟨u, hu⟩ := hf s
    obtain ⟨s', r', hr'⟩ := hN (f r * ↑u⁻¹)
    exact ⟨r', s', hinj (by
      rw [map_mul, map_mul, hr', ← hu, mul_assoc, Units.inv_mul_cancel_right])⟩
  choose num den hnd using h
  exact ⟨{
    ore_right_cancel r₁ r₂ s h := ⟨1, congrArg _ <| hinj <|
      (hf s).mul_right_cancel (by rw [← map_mul, h, map_mul])⟩
    oreNum := num
    oreDenom := den
    ore_eq := hnd }⟩

end OreLocalization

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
