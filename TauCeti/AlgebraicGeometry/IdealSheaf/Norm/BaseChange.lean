/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Norm.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Base change of norm ideals

The norm ideal of a closed subscheme under a finite morphism commutes with inverse image
along arbitrary base change.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- Norm ideals commute with arbitrary base change along a cartesian square. -/
theorem normIdeal_comap_of_isPullback {X Y X' Y' : Scheme.{u}}
    (I : X.IdealSheafData) {f : X ⟶ Y} [IsFinite f]
    {i : X' ⟶ X} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} (H : IsPullback i f' f g) :
    letI : IsFinite f' := MorphismProperty.of_isPullback H inferInstance
    (I.normIdeal f).comap g = (I.comap i).normIdeal f' := by
  have : IsFinite f' := MorphismProperty.of_isPullback H inferInstance
  let I' := I.comap i
  let j := subschemeMap I' I i (I.le_map_comap i)
  let d := I.subschemeι ≫ f
  let d' := I'.subschemeι ≫ f'
  have hs : IsPullback j d' d g := I.isPullback_subschemeMap_comap f H
  let M := (Modules.pushforward d).obj (𝟙_ I.subscheme.Modules)
  have := Modules.isIso_pushforwardBaseChange_app_of_isAffineHom hs (𝟙_ I.subscheme.Modules)
  let e : (Modules.pullback g).obj M ≅
      (Modules.pushforward d').obj (𝟙_ I'.subscheme.Modules) :=
    asIso ((Modules.pushforwardBaseChange hs.toCommSq).app (𝟙_ I.subscheme.Modules)) ≪≫
      (Modules.pushforward d').mapIso (Modules.pullbackObjUnitIso j)
  have hm : M.IsFiniteType := Modules.isFiniteType_of_finite_sections M
    fun U hU ↦ Modules.finite_sections_pushforward _ d U hU
  rw [I.normIdeal_eq_fittingIdeal f, I'.normIdeal_eq_fittingIdeal f',
    ← Modules.fittingIdeal_pullback g M 0]
  exact Modules.fittingIdeal_congr _ e 0

end AlgebraicGeometry.Scheme.IdealSheafData
