/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Tensor adjunctions for marked mapping simplicial sets

The mapping spaces `Map♭(X, Y)` and `Map♯(X, Y)` represent maps into `Y` from tensors
`K♭ ⊗ X` and `K♯ ⊗ X`, respectively. The adjunctions follow from the restricted Yoneda construction
using the colimit preservation results in `Marked.Limits`.

## Main results

* `mapFlat.adjunction` and `mapSharp.adjunction` provide the two tensor adjunctions.
* `mapFlat.objEquiv_homEquiv` and `mapSharp.objEquiv_homEquiv` compute the transposes
  at an arbitrary simplex.
* `mapSharp.homEquiv_mapSharpToMapFlat` identifies the inclusion of sharp into flat
  mapping spaces with restriction along the marking change `K♭ ⟶ K♯`.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace TauCeti.MarkedSSet

variable (X : MarkedSSet.{u})

/-- Tensoring with `X` after flat marking is left adjoint to `Map♭(X, -)`. -/
noncomputable def mapFlat.adjunction : flat ⋙ tensorRight X ⊣ mapFlat X :=
  Presheaf.restrictedULiftYonedaAdjunction.{0} (L := flat ⋙ tensorRight X)
    (A := uliftYoneda.{u} ⋙ flat ⋙ tensorRight X) (𝟙 _)

/-- Tensoring with `X` after sharp marking is left adjoint to `Map♯(X, -)`. -/
noncomputable def mapSharp.adjunction : sharp ⋙ tensorRight X ⊣ mapSharp X :=
  Presheaf.restrictedULiftYonedaAdjunction.{0} (L := sharp ⋙ tensorRight X)
    (A := uliftYoneda.{u} ⋙ sharp ⋙ tensorRight X) (𝟙 _)

instance : (mapFlat X).IsRightAdjoint := (mapFlat.adjunction X).isRightAdjoint

instance : (mapSharp X).IsRightAdjoint := (mapSharp.adjunction X).isRightAdjoint

variable {X} {Y : MarkedSSet.{u}} {K : SSet.{u}}

private lemma transpose_app (L : SSet.{u} ⥤ MarkedSSet.{u})
    [PreservesColimitsOfSize.{0, u} L] {n : ℕ} (f : L.obj K ⟶ Y) (z : K _⦋n⦌) :
    dsimp% (((Presheaf.restrictedULiftYonedaAdjunction.{0} (L := L)
      (A := uliftYoneda.{u} ⋙ L) (𝟙 _)).homEquiv K Y f).app _ z).down =
        L.map (SSet.yonedaEquiv.symm z) ≫ f := by
  have h := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0} (L := L)
    (A := uliftYoneda.{u} ⋙ L) (𝟙 _) f z
  rw [NatTrans.id_app, Category.id_comp] at h
  exact congrArg ULift.down h

/-- The flat transpose at a simplex is restriction along that simplex. -/
@[simp]
lemma mapFlat.objEquiv_homEquiv {n : ℕ} (f : flat.obj K ⊗ X ⟶ Y) (z : K _⦋n⦌) :
    dsimp% objEquiv (((adjunction X).homEquiv K Y f).app _ z) =
      flat.map (SSet.yonedaEquiv.symm z) ▷ X ≫ f := by
  rw [objEquiv_apply]
  exact transpose_app (flat ⋙ tensorRight X) f z

/-- The sharp transpose at a simplex is restriction along that simplex. -/
@[simp]
lemma mapSharp.objEquiv_homEquiv {n : ℕ} (f : sharp.obj K ⊗ X ⟶ Y) (z : K _⦋n⦌) :
    dsimp% objEquiv (((adjunction X).homEquiv K Y f).app _ z) =
      sharp.map (SSet.yonedaEquiv.symm z) ▷ X ≫ f := by
  rw [objEquiv_apply]
  exact transpose_app (sharp ⋙ tensorRight X) f z

/-- The inclusion from the sharp to the flat mapping space is adjoint to restriction
along `K♭ ⟶ K♯`. -/
@[reassoc]
lemma mapSharp.homEquiv_mapSharpToMapFlat (f : sharp.obj K ⊗ X ⟶ Y) :
    (adjunction X).homEquiv K Y f ≫ (mapSharpToMapFlat X).app Y =
      (mapFlat.adjunction X).homEquiv K Y (flatToSharp.app K ▷ X ≫ f) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro z
  apply mapFlat.objEquiv.injective
  rw [NatTrans.comp_app_apply, mapFlat.objEquiv_mapSharpToMapFlat, objEquiv_homEquiv,
    mapFlat.objEquiv_homEquiv, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    flatToSharp.naturality]

end TauCeti.MarkedSSet
