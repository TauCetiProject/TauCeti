/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.CategoryTheory.Comma.Over

/-!
# Fibres over a tower of field extensions

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a
field `k`. For a field extension `K / k`, write `X_K = Spec K ×_S X` for the fibre of `f` over
`Spec K ⟶ Spec k ⟶ S`. A tower `k → L → K` gives a morphism of fibres `X_K ⟶ X_L`, along which
`X_K` is the base change of `X_L` to `Spec K`, and an `L`-rational point of `X_L` gives a
`K`-rational point of `X_K`.

## Main declarations

* `TauCeti.AlgebraicGeometry.specTowerOverHom`: the morphism `Spec K ⟶ Spec L` over `S` of a
  tower `k → L → K`;
* `TauCeti.AlgebraicGeometry.fiberTowerMap`: the morphism of fibres `X_K ⟶ X_L` of a tower
  `k → L → K`;
* `TauCeti.AlgebraicGeometry.isPullback_fiberTowerMap`: `X_K` is the base change of `X_L` along
  `Spec K ⟶ Spec L`;
* `TauCeti.AlgebraicGeometry.sectionOfTower`: the `K`-rational point of `X_K` given by an
  `L`-rational point of `X_L`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)

section Tower

variable (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- The morphism `Spec K ⟶ Spec L` of a tower `k → L → K`, over `S` through `g : Spec k ⟶ S`. -/
def specTowerOverHom :
    Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk (Spec.algebraMap k L ≫ g) :=
  Over.homMk (Spec.algebraMap L K) (by simp)

/-- The underlying morphism of `specTowerOverHom` is `Spec K ⟶ Spec L`. -/
@[simp]
lemma specTowerOverHom_left : (specTowerOverHom g L K).left = Spec.algebraMap L K := (rfl)

/-- The morphism of fibres `X_K ⟶ X_L` of `f : X ⟶ S` over `Spec K ⟶ Spec k ⟶ S` and
`Spec L ⟶ Spec k ⟶ S`, for a tower `k → L → K`. -/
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

/-- The fibre `X_K` is the base change of `X_L` along `Spec K ⟶ Spec L`. -/
lemma isPullback_fiberTowerMap :
    IsPullback (fiberTowerMap f g L K) (pullback.fst _ f) (pullback.fst _ f)
      (Spec.algebraMap L K) :=
  Over.isPullback_pullback_map_left f (specTowerOverHom g L K)

/-- The morphisms of fibres compose along a tower `k → L → M → K`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_comp_fiberTowerMap (M : Type u) [Field M] [Algebra k M] [Algebra L M]
    [Algebra M K] [IsScalarTower k L M] [IsScalarTower k M K] [IsScalarTower L M K] :
    fiberTowerMap f g M K ≫ fiberTowerMap f g L M = fiberTowerMap f g L K :=
  pullback.hom_ext (by simp) (by simp)

variable {L}

/-- The `K`-rational point of the fibre `X_K` given by an `L`-rational point `s` of `X_L`, for a
tower `k → L → K`. -/
def sectionOfTower (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    Spec (.of K) ⟶ pullback (Spec.algebraMap k K ≫ g) f :=
  pullback.lift (𝟙 _) (Spec.algebraMap L K ≫ s ≫ pullback.snd _ f) (by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hs, Category.id_comp,
      Spec.algebraMap_comp_algebraMap_assoc])

/-- `sectionOfTower` is a section of `X_K ⟶ Spec K`. -/
@[reassoc (attr := simp)]
lemma sectionOfTower_fst (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    sectionOfTower f g K s hs ≫ pullback.fst _ f = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The point `sectionOfTower` of `X` is the point `s` of `X` restricted to `Spec K`. -/
@[reassoc (attr := simp)]
lemma sectionOfTower_snd (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    sectionOfTower f g K s hs ≫ pullback.snd _ f = Spec.algebraMap L K ≫ s ≫ pullback.snd _ f :=
  pullback.lift_snd _ _ _

end Tower

end

end TauCeti.AlgebraicGeometry
