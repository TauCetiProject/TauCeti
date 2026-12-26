/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Over

/-!
# Points of a scheme over a ring with values in an algebra

For a scheme `X` over `Spec K` and a `K`-algebra `F`, `TauCeti.AlgebraicGeometry.SpecPoints K X F`
is the type of morphisms `Spec F ⟶ X` over `Spec K`, that is the set `X(F)`.

A morphism `f : X' ⟶ X` over `Spec K' ⟶ Spec K`, for a `K`-algebra `K'`, defines a map
`X'(F) → X(F)` for every `K'`-algebra `F`
(`TauCeti.AlgebraicGeometry.SpecPoints.mapOfAlgebra`). If `X'` is the base change of `X` to
`K'`, this map is bijective (`TauCeti.AlgebraicGeometry.SpecPoints.mapOfAlgebra_bijective`).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- The points of a scheme `X` over `K` with values in a `K`-algebra `F`: the morphisms
`Spec F ⟶ X` over `Spec K`. For an abelian variety this is the type underlying
`AbelianVariety.Points`. -/
abbrev SpecPoints (K : Type u) [CommRing K] (X : Scheme.{u}) [X.Over (Spec (.of K))] (F : Type u)
    [CommRing F] [Algebra K F] : Type u :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K F))) ⟶ X.asOver (Spec (.of K))

/-- The morphism of schemes `Spec F ⟶ X` of a point of `X` over `K` with values in `F`. -/
noncomputable abbrev SpecPoints.toHom {K : Type u} [CommRing K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {F : Type u} [CommRing F] [Algebra K F] (x : SpecPoints K X F) :
    Spec (.of F) ⟶ X :=
  x.left

@[reassoc]
theorem SpecPoints.toHom_over {K : Type u} [CommRing K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {F : Type u} [CommRing F] [Algebra K F] (x : SpecPoints K X F) :
    x.toHom ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
  Over.w x

/-- Let `X` be a scheme over `K`, `X'` a scheme over a `K`-algebra `K'`, and `f : X' ⟶ X` a morphism
over `Spec K' ⟶ Spec K`, for instance the projection of a base change. The map `x ↦ x ≫ f` from the
points of `X'` over `K'` to the points of `X` over `K`, with values in a `K'`-algebra `F`. -/
noncomputable def SpecPoints.mapOfAlgebra {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K']
    {X X' : Scheme.{u}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {F : Type u} [CommRing F]
    [Algebra K F] [Algebra K' F] [IsScalarTower K K' F] (f : X' ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) =
      (X' ↘ Spec (.of K')) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')))
    (x : SpecPoints K' X' F) : SpecPoints K X F :=
  Over.homMk (x.toHom ≫ f) <| by
    -- The structure morphisms of `Over.mk` and of `asOver` are by definition the given ones.
    change (x.toHom ≫ f) ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K F))
    rw [Category.assoc, hf, x.toHom_over_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]

section MapOfAlgebra

variable {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K'] {X X' : Scheme.{u}}
  [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {F : Type u} [CommRing F] [Algebra K F]
  [Algebra K' F] [IsScalarTower K K' F] {f : X' ⟶ X}

@[simp]
theorem SpecPoints.toHom_mapOfAlgebra (hf : f ≫ (X ↘ Spec (.of K)) =
      (X' ↘ Spec (.of K')) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')))
    (x : SpecPoints K' X' F) : (x.mapOfAlgebra f hf).toHom = x.toHom ≫ f :=
  (rfl)

/-- If `X'` is the base change of `X` to `K'`, the points of `X'` over `K'` are the points of `X`
over `K`, with values in any `K'`-algebra `F`. -/
theorem SpecPoints.mapOfAlgebra_bijective (h : IsPullback f (X' ↘ Spec (.of K'))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K K')))) :
    Function.Bijective (SpecPoints.mapOfAlgebra (F := F) f h.w) := by
  refine ⟨fun x y hxy ↦ Over.OverMorphism.ext (h.hom_ext ?_ ?_), fun x ↦ ?_⟩
  · simpa using congrArg SpecPoints.toHom hxy
  · exact x.toHom_over.trans y.toHom_over.symm
  · have hw : x.toHom ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K' F)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
      rw [x.toHom_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact ⟨Over.homMk (h.lift _ _ hw) (h.lift_snd _ _ hw),
      Over.OverMorphism.ext (h.lift_fst _ _ hw)⟩

end MapOfAlgebra

end TauCeti.AlgebraicGeometry
