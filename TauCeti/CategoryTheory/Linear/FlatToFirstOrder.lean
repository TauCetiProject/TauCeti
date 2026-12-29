/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Flatness to first order

Let `R` be a commutative ring and `e` an element with `e * e = 0`. Multiplication by `e` on an
object `Y` of an `R`-linear category squares to zero, and `Y` is called flat to first order along
`e` if the kernel of this endomorphism is its image. For a module `Y` over the dual numbers
`S[ε]` and `e = ε` this says that `Tor₁(S, Y) = 0`, equivalently that `y ↦ ε y` induces an
isomorphism of `Y / ε Y` with `ε Y`; it is weaker than flatness of `Y` over `S[ε]`, which also
asks that `Y / ε Y` be flat over `S`.

The condition refers to the `R`-linear category only. It is therefore preserved by linear functors
which preserve homology, in particular by linear equivalences between abelian categories.

## Main definitions

* `TauCeti.IsFlatToFirstOrder`: the condition, for an object of a linear category.

## Main results

* `TauCeti.IsFlatToFirstOrder.map` and `TauCeti.isFlatToFirstOrder_map_iff`: the behaviour under
  linear functors.
* `TauCeti.isFlatToFirstOrder_moduleCat_iff`: the condition on elements, for modules.

## References

* R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Section 2, for flatness
  over the dual numbers.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace TauCeti

variable {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C] [Linear R C] {e : R}

/-- The short complex `Y ⟶ Y ⟶ Y` whose two maps are multiplication by a scalar `e` with
`e * e = 0`. -/
@[expose, simps] def scalarSquareZeroComplex (he : e * e = 0) (Y : C) : ShortComplex C :=
  ShortComplex.mk (e • 𝟙 Y) (e • 𝟙 Y) (by simp [smul_smul, he])

/-- Let `e` be a scalar with `e * e = 0`. An object `Y` of an `R`-linear category is *flat to first
order* along `e` if the kernel of multiplication by `e` on `Y` is its image, that is, if
`Y ⟶ Y ⟶ Y` with both maps equal to `e` is exact. For the dual numbers `R = S[ε]`, `e = ε` and an
`R`-module `Y`, this is the vanishing of `Tor₁` of `S` and `Y` over `R`. -/
def IsFlatToFirstOrder (he : e * e = 0) (Y : C) : Prop := (scalarSquareZeroComplex he Y).Exact

variable (he : e * e = 0)

/-- Flatness to first order is exactness of `TauCeti.scalarSquareZeroComplex`. -/
theorem isFlatToFirstOrder_iff (Y : C) :
    IsFlatToFirstOrder he Y ↔ (scalarSquareZeroComplex he Y).Exact := Iff.rfl

variable {he} in
/-- Flatness to first order is invariant under isomorphisms. -/
theorem IsFlatToFirstOrder.of_iso {Y Z : C} (h : IsFlatToFirstOrder he Y) (i : Y ≅ Z) :
    IsFlatToFirstOrder he Z :=
  have hi : i.hom ≫ (e • 𝟙 Z) = (e • 𝟙 Y) ≫ i.hom := by simp
  (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk i i i hi hi)).1 h

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] (F : C ⥤ D) [F.Additive]
  [F.Linear R]

/-- A linear functor carries multiplication by `e` to multiplication by `e`. -/
private def scalarSquareZeroComplexMapIso (Y : C) :
    (scalarSquareZeroComplex he Y).map F ≅ scalarSquareZeroComplex he (F.obj Y) :=
  have h : 𝟙 (F.obj Y) ≫ (e • 𝟙 (F.obj Y)) = F.map (e • 𝟙 Y) ≫ 𝟙 (F.obj Y) := by
    simp [F.map_smul]
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) h h

variable {he} in
/-- A linear functor which preserves homology, for instance a linear equivalence of abelian
categories, preserves flatness to first order. -/
theorem IsFlatToFirstOrder.map [F.PreservesHomology] {Y : C} (h : IsFlatToFirstOrder he Y) :
    IsFlatToFirstOrder he (F.obj Y) :=
  (ShortComplex.exact_iff_of_iso (scalarSquareZeroComplexMapIso he F Y)).1
    (ShortComplex.Exact.map h F)

/-- A faithful linear functor which preserves homology, for instance the inclusion of a full abelian
subcategory, preserves and reflects flatness to first order. -/
theorem isFlatToFirstOrder_map_iff [F.PreservesHomology] [CategoryWithHomology C] [F.Faithful]
    {Y : C} :
    IsFlatToFirstOrder he (F.obj Y) ↔ IsFlatToFirstOrder he Y :=
  (ShortComplex.exact_iff_of_iso (scalarSquareZeroComplexMapIso he F Y)).symm.trans
    (ShortComplex.exact_map_iff_of_faithful _ F)

/-- A module is flat to first order along `e` if every element killed by `e` is a multiple of
`e`. -/
theorem isFlatToFirstOrder_moduleCat_iff {B : Type*} [Ring B] [Algebra R B] (Y : ModuleCat B) :
    IsFlatToFirstOrder he Y ↔ ∀ y : Y, e • y = 0 → ∃ x : Y, e • x = y := by
  have h (y : Y) : (e • 𝟙 Y).hom y = e • y := by simp
  rw [isFlatToFirstOrder_iff, ShortComplex.moduleCat_exact_iff]
  -- Both maps of the complex are `e • 𝟙 Y`, by `scalarSquareZeroComplex_f` and
  -- `scalarSquareZeroComplex_g`.
  exact forall_congr' fun y ↦ imp_congr (Eq.congr_left (h y))
    (exists_congr fun x ↦ Eq.congr_left (h x))

end TauCeti
