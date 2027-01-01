/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import TauCeti.Algebra.Homology.DerivedCategory.Plus.Functor
import TauCeti.CategoryTheory.Shift.ShiftMap

/-!
# The shift sequence of the cohomology of a functor to the bounded below derived category

Let `C` be an abelian category, `T` a category with a shift by `ℤ` and `K : T ⥤ D⁺(C)` a functor
which commutes with the shift. Mathlib gives the composite `H⁰ ∘ K` a shift sequence, whose `n`th
functor is `Hⁿ ∘ K` by definition. The isomorphism
`CategoryTheory.Functor.compPlusHomologyFunctorShiftIso` records this. Composing with it gives maps
whose source and target are the functors `Hⁿ ∘ K`, to which the rules for whiskered natural
transformations apply.
-/

public section

noncomputable section

open DerivedCategory

universe w

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  {T : Type*} [Category* T] [HasShift T ℤ] (K : T ⥤ Plus C) [K.CommShift ℤ]

/-- For a functor `K` to the bounded below derived category which commutes with the shift, the
`n`th shift of `H⁰ ∘ K` is `Hⁿ ∘ K`. The two functors agree by definition of the shift sequence of a
composite, so this isomorphism is the identity. -/
def compPlusHomologyFunctorShiftIso (n : ℤ) :
    (K ⋙ Plus.homologyFunctor C 0).shift n ≅ K ⋙ Plus.homologyFunctor C n :=
  Iso.refl _

/-- The forward components of `compPlusHomologyFunctorShiftIso` are identities. -/
lemma compPlusHomologyFunctorShiftIso_hom_app (n : ℤ) (X : T) :
    (K.compPlusHomologyFunctorShiftIso n).hom.app X = 𝟙 _ :=
  (rfl)

/-- The inverse components of `compPlusHomologyFunctorShiftIso` are identities. -/
lemma compPlusHomologyFunctorShiftIso_inv_app (n : ℤ) (X : T) :
    (K.compPlusHomologyFunctorShiftIso n).inv.app X = 𝟙 _ :=
  (rfl)

end CategoryTheory.Functor

namespace CategoryTheory.ShiftedHom

open DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- On bounded below complexes, localization carries the cohomology map of a shifted morphism
to the cohomology map in the derived category under the localization isomorphisms.
The unbounded form is Mathlib's `DerivedCategory.shiftMap_homologyFunctor_map_Q`. -/
@[reassoc]
lemma shiftMap_homologyFunctor_map_plusQ {K L : CochainComplex.Plus C} {i : ℤ}
    (f : ShiftedHom K L i) (a b : ℤ) (h : i + a = b := by lia) :
    (Plus.homologyFunctor C 0).shiftMap (f.map Plus.Q) a b h =
      (homologyFunctorFactors C a).hom.app K.obj ≫
        (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          (f.map (CochainComplex.Plus.ι C)) a b h ≫
        (homologyFunctorFactors C b).inv.app L.obj := by
  have eq := Functor.comp_shiftMap Plus.ι (DerivedCategory.homologyFunctor C 0)
    (f.map Plus.Q) a b h
  rw [ShiftedHom.map_Q_map_ι, DerivedCategory.shiftMap_homologyFunctor_map_Q _ a b h] at eq
  -- Bounded below cohomology is the composite of inclusion and cohomology.
  exact eq

end CategoryTheory.ShiftedHom
