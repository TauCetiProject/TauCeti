/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Base changes along a tower of rings

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a
commutative ring `k`, for instance a field. For a `k`-algebra `K`, write `X_K = Spec K ×_S X` for
the base change of `f` along `Spec K ⟶ Spec k ⟶ S`, which is a fibre of `f` when `K` is a field. A
tower `k → L → K`, for instance of field extensions, gives a morphism `X_K ⟶ X_L`, along which `X_K`
is the base change of `X_L` to `Spec K`, and a section of `X_L ⟶ Spec L` gives a section of
`X_K ⟶ Spec K`. For fields these sections are the rational points of the fibres.

## Main declarations

* `TauCeti.AlgebraicGeometry.specTowerOverHom`: the morphism `Spec K ⟶ Spec L` over `S` of a
  tower `k → L → K`;
* `TauCeti.AlgebraicGeometry.fiberTowerMap`: the morphism `X_K ⟶ X_L` between the base
  changes of `f` along a tower `k → L → K`;
* `TauCeti.AlgebraicGeometry.isPullback_fiberTowerMap`: `X_K` is the base change of `X_L` along
  `Spec K ⟶ Spec L`;
* `TauCeti.AlgebraicGeometry.isUniversalHomeomorphism_fiberTowerMap`: `X_K ⟶ X_L` is a universal
  homeomorphism when `Spec K ⟶ Spec L` is one;
* `TauCeti.AlgebraicGeometry.sectionOfTower`: the section of `X_K ⟶ Spec K` given by a
  section of `X_L ⟶ Spec L`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [CommRing k] (g : Spec (.of k) ⟶ S)

section Tower

variable (L K : Type u) [CommRing L] [CommRing K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- The morphism `Spec K ⟶ Spec L` of a tower `k → L → K`, over `S` through `g : Spec k ⟶ S`. -/
def specTowerOverHom :
    Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk (Spec.algebraMap k L ≫ g) :=
  Over.homMk (Spec.algebraMap L K) (by simp)

/-- The underlying morphism of `specTowerOverHom` is `Spec K ⟶ Spec L`. -/
@[simp]
lemma specTowerOverHom_left : (specTowerOverHom g L K).left = Spec.algebraMap L K := (rfl)

/-- The morphism `X_K ⟶ X_L` between the base changes of `f : X ⟶ S` along
`Spec K ⟶ Spec k ⟶ S` and `Spec L ⟶ Spec k ⟶ S`, for a tower `k → L → K`. For fields it is a
morphism between fibres of `f`. -/
def fiberTowerMap :
    pullback (Spec.algebraMap k K ≫ g) f ⟶ pullback (Spec.algebraMap k L ≫ g) f :=
  ((Over.pullback f).map (specTowerOverHom g L K)).left

/-- `fiberTowerMap` is the base change of `specTowerOverHom` along `f`. Not `@[simp]`: the
left-hand side is rewritten by `Over.pullback_map_left`. -/
lemma pullback_map_specTowerOverHom_left :
    ((Over.pullback f).map (specTowerOverHom g L K)).left = fiberTowerMap f g L K := (rfl)

/-- `X_K ⟶ X_L` lies over `Spec K ⟶ Spec L`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_fst :
    fiberTowerMap f g L K ≫ pullback.fst _ f = pullback.fst _ f ≫ Spec.algebraMap L K := by
  simp [fiberTowerMap]

/-- `X_K ⟶ X_L` lies over `X`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_snd : fiberTowerMap f g L K ≫ pullback.snd _ f = pullback.snd _ f := by
  simp [fiberTowerMap]

/-- `X_K` is the base change of `X_L` along `Spec K ⟶ Spec L`. -/
lemma isPullback_fiberTowerMap :
    IsPullback (fiberTowerMap f g L K) (pullback.fst _ f) (pullback.fst _ f)
      (Spec.algebraMap L K) :=
  Over.isPullback_pullback_map_left f (specTowerOverHom g L K)

/-- If `Spec K ⟶ Spec L` is a universal homeomorphism, so is its base change `X_K ⟶ X_L`. -/
instance isUniversalHomeomorphism_fiberTowerMap [IsUniversalHomeomorphism (Spec.algebraMap L K)] :
    IsUniversalHomeomorphism (fiberTowerMap f g L K) :=
  MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
    (isPullback_fiberTowerMap f g L K).flip inferInstance

/-- The morphisms `X_K ⟶ X_M ⟶ X_L` compose along a tower `k → L → M → K`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_comp_fiberTowerMap (M : Type u) [CommRing M] [Algebra k M] [Algebra L M]
    [Algebra M K] [IsScalarTower k L M] [IsScalarTower k M K] [IsScalarTower L M K] :
    fiberTowerMap f g M K ≫ fiberTowerMap f g L M = fiberTowerMap f g L K :=
  pullback.hom_ext (by simp) (by simp)

variable {L}

/-- The section of `X_K ⟶ Spec K` given by a section `s` of `X_L ⟶ Spec L`, for a tower
`k → L → K` (for fields, the `K`-rational point of the fibre `X_K` given by an `L`-rational point
of `X_L`): the graph (`graphSection`) of the point `Spec K ⟶ Spec L ⟶ X_L ⟶ X` of `X`
over `S`. Its components are `graphSection_fst` and `graphSection_snd`. -/
abbrev sectionOfTower (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    Spec (.of K) ⟶ pullback (Spec.algebraMap k K ≫ g) f :=
  graphSection (T := Over.mk (Spec.algebraMap k K ≫ g))
    (specTowerOverHom g L K ≫ Over.homMk (s ≫ pullback.snd _ f)
      (by simp [← pullback.condition, reassoc_of% hs]))

end Tower

end

end TauCeti.AlgebraicGeometry
