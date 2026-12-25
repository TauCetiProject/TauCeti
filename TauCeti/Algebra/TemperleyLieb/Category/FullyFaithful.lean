/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Bending

/-!
# Full faithfulness of monoidal functors out of the Temperley–Lieb category

Every object of the Temperley–Lieb category `TauCeti.TLCat R δ` is self-dual, so a strong monoidal
functor `F` out of it commutes with the bending of strands. Bending identifies the morphisms
`n ⟶ m` with the morphisms `0 ⟶ n + m`. If `n + m = 2 * c` these are the endomorphisms of `c`, and
if `n + m` is odd they are zero. So `F` is faithful as soon as it is injective on the
Temperley–Lieb algebras `End (TLCat.of c)`, and it is fully faithful as soon as it is bijective on
them and the target has at most one morphism from the image of `0` to the image of any odd number.

This reduces the comparison of diagrams with invariants of tensor powers to Schur–Weyl duality,
which is a statement about endomorphism algebras, and to the vanishing of the invariants of odd
tensor powers.

## Main results

* `TauCeti.TLCat.faithful_iff`: faithfulness is injectivity on endomorphisms.
* `TauCeti.TLCat.full_iff`: fullness is surjectivity on endomorphisms, together with the
  condition that there is at most one morphism from the image of `0` to the image of an odd number.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u v₁ u₁

variable {R : Type u} [CommRing R] {δ : R} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (F : TLCat R δ ⥤ D) [F.Monoidal]

/-- If `X` and `Y` have an even number of points together, then `X ⊗ Y` is the tensor square of an
object. -/
private theorem exists_tensorObj_eq_of_even {X Y : TLCat R δ} (h : Even (X.as + Y.as)) :
    ∃ c : ℕ, X ⊗ Y = of c ⊗ of c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, TLCat.ext (by simpa using hc)⟩

/-- A monoidal functor out of the Temperley–Lieb category is faithful if and only if it is injective
on the endomorphisms of every object. -/
theorem faithful_iff :
    F.Faithful ↔ ∀ c : ℕ, Function.Injective (F.map : ((of c : TLCat R δ) ⟶ of c) → _) := by
  refine ⟨fun _ c ↦ F.map_injective, fun h ↦ ⟨fun {X Y} ↦ ?_⟩⟩
  rw [F.map_injective_iff_tensorUnit X X Y]
  by_cases hXY : Even (X.as + Y.as)
  · obtain ⟨c, hc⟩ := exists_tensorObj_eq_of_even hXY
    rw [hc, ← F.map_injective_iff_tensorUnit (of c) (of c) (of c)]
    exact h c
  · have := subsingleton_hom_of_not_even (X := 𝟙_ (TLCat R δ)) (Y := X ⊗ Y)
      (by simpa using hXY)
    exact Function.injective_of_subsingleton _

/-- A monoidal functor out of the Temperley–Lieb category is full if and only if it is surjective on
the endomorphisms of every object and there is at most one morphism from the image of `0` to the
image of an odd number. In a preadditive category the last condition says that these morphisms are
zero. -/
theorem full_iff :
    F.Full ↔ (∀ c : ℕ, Function.Surjective (F.map : ((of c : TLCat R δ) ⟶ of c) → _)) ∧
      ∀ n : ℕ, ¬ Even n → Subsingleton (F.obj (of 0) ⟶ F.obj (of n)) := by
  refine ⟨fun _ ↦ ⟨fun c ↦ F.map_surjective, fun n hn ↦ ?_⟩, fun ⟨h, h0⟩ ↦ ⟨fun {X Y} ↦ ?_⟩⟩
  · have := subsingleton_hom_of_not_even (X := (of 0 : TLCat R δ)) (Y := of n) (by simpa using hn)
    exact (F.map_surjective (X := of 0) (Y := of n)).subsingleton
  rw [F.map_surjective_iff_tensorUnit X X Y]
  by_cases hXY : Even (X.as + Y.as)
  · obtain ⟨c, hc⟩ := exists_tensorObj_eq_of_even hXY
    rw [hc, ← F.map_surjective_iff_tensorUnit (of c) (of c) (of c)]
    exact h c
  · have : Subsingleton (F.obj (𝟙_ (TLCat R δ)) ⟶ F.obj (X ⊗ Y)) := by
      simpa only [tensorUnit_eq, of_as] using h0 (X ⊗ Y).as (by simpa using hXY)
    exact fun g ↦ ⟨0, Subsingleton.elim _ _⟩

end TauCeti.TLCat
