/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact tensor functors are faithful

Let `C` be a monoidal abelian category with simple tensor unit, and `F : C ⥤ D` a strong monoidal
functor to a monoidal preadditive category whose unit is not a zero object. If `F` preserves
monomorphisms, then it does not kill a nonzero object `X` with a right dual: the coevaluation
`𝟙_ C ⟶ X ⊗ Xᘁ` is a nonzero morphism out of a simple object, hence a monomorphism, and `F` sends
it to the coevaluation of `F.obj X`, up to the comparisons of `F`
(`CategoryTheory.Functor.isZero_obj_iff_of_monoidal`). So if `C` is right rigid, an exact strong
monoidal functor of this kind is faithful (`CategoryTheory.Functor.faithful_of_monoidal`).

The hypothesis on the unit of `D` is needed: every functor to modules over the zero ring is strong
monoidal and exact. So is simplicity of the unit of `C`: the projections of a product of two
categories kill the objects of the other factor.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 1.19.
* P. Deligne, *Catégories tannakiennes*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math. 87
  (1990), 2.10.
-/

public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace CategoryTheory.Functor

/-- A strong monoidal functor that preserves zero morphisms and monomorphisms, from a category with
simple unit to a category whose unit is not a zero object, does not send a nonzero object with a
right dual to a zero object. -/
theorem isZero_obj_iff_of_monoidal {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [Preadditive C] [HasKernels C] [HasZeroMorphisms D]
    [Simple (𝟙_ C)] (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [F.PreservesMonomorphisms] (hD : ¬IsZero (𝟙_ D)) {X : C} [HasRightDual X] :
    IsZero (F.obj X) ↔ IsZero X := by
  refine ⟨fun hX ↦ by_contra fun h ↦ hD ?_, F.map_isZero⟩
  have : Mono (η_ X Xᘁ) := mono_of_ne_zero_from_simple (TauCeti.coevaluation_ne_zero h)
  -- The coevaluation of `F.obj X` for the image pairing is zero.
  have h0 := @TauCeti.coevaluation_eq_zero_of_isZero_left _ _ _ _ _ _ (F.mapExactPairing X Xᘁ) hX
  rw [mapExactPairing_coevaluation, ← Category.assoc] at h0
  refine IsZero.of_mono_eq_zero (ε F ≫ F.map (η_ X Xᘁ)) ?_
  rwa [← cancel_mono (δ F X Xᘁ), zero_comp]

/-- **Exact tensor functors are faithful**: an additive strong monoidal functor that preserves
monomorphisms and epimorphisms, from a right rigid abelian category with simple unit to a
preadditive category whose unit is not a zero object, is faithful. -/
theorem faithful_of_monoidal {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [Abelian C] [Preadditive D] [RightRigidCategory C] [Simple (𝟙_ C)]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (hD : ¬IsZero (𝟙_ D)) : F.Faithful :=
  F.faithful_of_forall_isZero fun _ ↦ (F.isZero_obj_iff_of_monoidal hD).1

end CategoryTheory.Functor
