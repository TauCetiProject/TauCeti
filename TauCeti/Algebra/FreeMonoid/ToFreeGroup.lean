/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Algebra.FreeMonoid.Content
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Words in letters and inverse letters

A word over the alphabet `A ⊕ A` is read as a product in the free group on `A`: the letter `inl a`
stands for the generator `a`, and the letter `inr a` for its inverse. This is the monoid
homomorphism `FreeMonoid.toFreeGroup : FreeMonoid (A ⊕ A) →* FreeGroup A`. The word `w` *reduces to*
the element `u` of the free group when `toFreeGroup w = u`. Every element is the value of some word
(`FreeMonoid.toFreeGroup_surjective`). When `A` has one element `a`, the value of a word is a power
of `a`, whose exponent is the number of letters `inl a` minus the number of letters `inr a`
(`FreeMonoid.toFreeGroup_eq_zpow`).

Mathlib's `FreeGroup.mk` reads lists over `A × Bool` in the same way
(`FreeMonoid.toFreeGroup_eq_mk`). The letter inverse to `x` is `x.swap`. The alphabet `A ⊕ A` is the
one for which series in noncommuting variables `x_a`, `y_a` are specialized at `y_a = x_a⁻¹`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Example 6.6.8, p. 205, and Section 6.7, p. 209.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The homomorphism is adapted from
  `EnumerativeCombinatorics.wordToFreeGroup` in `EnumerativeCombinatorics/Definitions.lean`, and its
  surjectivity from `EnumerativeCombinatorics.wordToFreeGroup_surjective` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean`. The values of inverse letters and
  the comparison with signed words extend `EnumerativeCombinatorics.letterToFreeGroup_swap` and
  `EnumerativeCombinatorics.letterToFreeGroup_eq_mk` in
  `EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentityLanguage.lean`. The value of a
  word with one generator is adapted from `EnumerativeCombinatorics.wordToFreeGroup_eq_zpow` in
  `EnumerativeCombinatorics/NoncommutativeSeries/DiagonalSpecialization.lean`.
-/

public section

namespace FreeMonoid

variable {A B : Type*}

/-- The value in the free group on `A` of a word in the letters `inl a`, read as the generator `a`,
and `inr a`, read as `a⁻¹`. -/
def toFreeGroup : FreeMonoid (A ⊕ A) →* FreeGroup A :=
  lift (Sum.elim FreeGroup.of fun a => (FreeGroup.of a)⁻¹)

@[simp] theorem toFreeGroup_of_inl (a : A) : toFreeGroup (of (.inl a)) = FreeGroup.of a := by
  simp [toFreeGroup]

@[simp] theorem toFreeGroup_of_inr (a : A) : toFreeGroup (of (.inr a)) = (FreeGroup.of a)⁻¹ := by
  simp [toFreeGroup]

/-- The value of the inverse letter is the inverse of the value of the letter. -/
@[simp] theorem toFreeGroup_of_swap (x : A ⊕ A) :
    toFreeGroup (of x.swap) = (toFreeGroup (of x))⁻¹ := by
  cases x <;> simp

/-- The value of a word is the product of the values of its letters. -/
theorem toFreeGroup_apply (w : FreeMonoid (A ⊕ A)) :
    toFreeGroup w = (w.toList.map (Sum.elim FreeGroup.of fun a => (FreeGroup.of a)⁻¹)).prod := by
  rw [toFreeGroup, lift_apply]

/-- The value of a word is the element represented by the signed word in which `(a, true)` stands
for `inl a` and `(a, false)` for `inr a`. -/
theorem toFreeGroup_eq_mk (w : FreeMonoid (A ⊕ A)) :
    toFreeGroup w = .mk (w.toList.map (Sum.elim (·, true) (·, false))) := by
  rw [← FreeGroup.lift_of_apply (.mk _), FreeGroup.lift_mk, toFreeGroup_apply, List.map_map]
  congr 2
  ext (a | a) <;> simp

/-- Renaming the letters of a word renames the generators in its value. -/
@[simp] theorem toFreeGroup_map (f : A → B) (w : FreeMonoid (A ⊕ A)) :
    toFreeGroup (map (Sum.map f f) w) = FreeGroup.map f (toFreeGroup w) := by
  have h : toFreeGroup.comp (map (Sum.map f f)) = (FreeGroup.map f).comp toFreeGroup :=
    hom_eq fun x => by cases x <;> simp
  exact DFunLike.congr_fun h w

/-- Every element of the free group on `A` is the value of a word in the generators and their
inverses. -/
theorem toFreeGroup_surjective : Function.Surjective (toFreeGroup (A := A)) := fun u => by
  induction u using FreeGroup.induction_on with
  | one => exact ⟨1, map_one _⟩
  | of a => exact ⟨of (.inl a), toFreeGroup_of_inl a⟩
  | inv_of a _ => exact ⟨of (.inr a), toFreeGroup_of_inr a⟩
  | mul u v hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u * v, map_mul _ _ _⟩

/-- With one generator `a`, the value of a word is the power of `a` whose exponent is the number of
letters `inl a` minus the number of letters `inr a`. -/
theorem toFreeGroup_eq_zpow [Unique A] (w : FreeMonoid (A ⊕ A)) :
    toFreeGroup w = .of default ^
      (((content w).toAdd (.inl default) : ℤ) - (content w).toAdd (.inr default)) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih =>
    rw [map_mul, ih]
    rcases x with a | a <;> obtain rfl := Unique.eq_default a
    · rw [toFreeGroup_of_inl, ← zpow_one_add]
      congr 1
      simp [add_sub_assoc]
    · rw [toFreeGroup_of_inr, ← zpow_neg_one, ← zpow_add]
      congr 1
      simp [neg_add_eq_sub, sub_add_eq_sub_sub_swap]

/-- With one generator `a`, a word reduces to `1` exactly when it has as many letters `inl a` as
letters `inr a`. -/
theorem toFreeGroup_eq_one_iff_of_unique [Unique A] {w : FreeMonoid (A ⊕ A)} :
    toFreeGroup w = 1 ↔ (content w).toAdd (.inl default) = (content w).toAdd (.inr default) := by
  rw [toFreeGroup_eq_zpow, ← FreeGroup.norm_eq_zero, FreeGroup.norm_of_zpow]
  omega

end FreeMonoid
