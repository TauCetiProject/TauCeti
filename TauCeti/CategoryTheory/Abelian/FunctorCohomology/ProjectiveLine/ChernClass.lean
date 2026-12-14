/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ProjectiveLine.O1Class

/-!
# The first Chern class `η` of `𝒪(1)` on the projective line

For a ring-valued functor `g : C ⥤ CommRingCat.{w}` whose unit groups
`(g ⋙ CommRingCat.additiveUnits).obj c` are `ℕ`-divisible (in particular, when every `g.obj c` is
absolutely integrally closed), the Yoneda product of the `𝒪(1)` extension class
`TauCeti.projLineO1Class g ∈ Ext¹(ℤ[g ⋙ projLine], g ⋙ G_m)` with the Kummer extension class
`CategoryTheory.Functor.tateExtClass` defines the first Chern class
`TauCeti.projLineEtaClass g ∈ Ext²(ℤ[g ⋙ projLine], 𝕋_g)` of `𝒪(1)`.

We prove compatibility of `projLineEtaClass` with restriction along any functor `φ : C' ⥤ C`,
and deduce its vanishing along any morphism pulling `projLineO1Class g` back to zero
(`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero`), yielding coboundary, unit-family,
coordinate-unit, and standard-chart vanishing corollaries directly from their `Ext¹` counterparts.

## Main definitions

* `TauCeti.projLineEtaClass`: the first Chern class `η = o · k` of `𝒪(1)` in
  `Ext²(ℤ[g ⋙ projLine], (g ⋙ CommRingCat.additiveUnits).tateFunctor)`, with
  `TauCeti.projLineEtaClass_def` and `TauCeti.projLineEtaClass_congr_divisibleBy`.

## Main results

* `TauCeti.mapExactFunctor_projLineEtaClass_whiskeringLeft` and
  `TauCeti.mapExactFunctor_projLineEtaClass_whiskeringLeft_of_divisibleBy`: compatibility of `η`
  with restriction along `φ : C' ⥤ C` (both for the inherited `DivisibleBy` instances and for any
  independently supplied target instances).
* `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero`: pullback vanishing of `η` from
  pullback vanishing of `o`.
* `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_coboundary`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_units`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd`,
  `TauCeti.mk₀_comp_projLineEtaClass_affineChart_eq_zero`, and
  `TauCeti.mk₀_comp_projLineEtaClass_inftyChart_eq_zero`: vanishing of `η` under coboundary and
  unit trivializations, and on the standard charts of `projLine`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.etaClass`,
`New.Variety.map_restrictAlong_etaClass`, `New.Variety.map_etaClass_eq_zero_of_coboundary`, and
`New.Variety.pullbackAlong_etaClass_eq_zero_of_isUnit`), generalized from `TestOver A` to
arbitrary functors `g : C ⥤ CommRingCat.{w}` with `ℕ`-divisible unit groups and built directly on
`TauCeti.projLineO1Class` and `CategoryTheory.Functor.tateExtClass`.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The first Chern class `η = o · k` of `𝒪(1)` in
`Ext²(ℤ[g ⋙ projLine], (g ⋙ CommRingCat.additiveUnits).tateFunctor)`: the Yoneda product of
`projLineO1Class g` with the Kummer extension class `Functor.tateExtClass`. -/
noncomputable def projLineEtaClass (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} (g ⋙ projLine ⋙ AddCommGrpCat.free)
      (g ⋙ CommRingCat.additiveUnits).tateFunctor 2 :=
  (projLineO1Class.{t} g).comp (Functor.tateExtClass.{t} (g ⋙ CommRingCat.additiveUnits)) rfl

/-- Defining equation of `TauCeti.projLineEtaClass`. -/
theorem projLineEtaClass_def (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    projLineEtaClass.{t} g =
      (projLineO1Class.{t} g).comp
        (Functor.tateExtClass.{t} (g ⋙ CommRingCat.additiveUnits)) rfl := by
  rfl

/-- `TauCeti.projLineEtaClass` is independent of the choice of `DivisibleBy` instances. -/
theorem projLineEtaClass_congr_divisibleBy (g : C ⥤ CommRingCat.{w})
    (h₁ h₂ : ∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    @projLineEtaClass.{t} _ _ g h₁ _ = @projLineEtaClass.{t} _ _ g h₂ _ := by
  rw [projLineEtaClass_def, projLineEtaClass_def,
    Functor.tateExtClass_congr_divisibleBy (g ⋙ CommRingCat.additiveUnits) h₁ h₂]

/-- Restricting `projLineEtaClass g` along `φ : C' ⥤ C` yields `projLineEtaClass (φ ⋙ g)`
with the inherited `DivisibleBy` instances. -/
@[simp]
theorem mapExactFunctor_projLineEtaClass_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [hdiv : ∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      @projLineEtaClass.{t'} _ _ (φ ⋙ g) (fun c ↦ hdiv (φ.obj c)) _ := by
  rw [projLineEtaClass_def, projLineEtaClass_def, Ext.mapExactFunctor_comp,
    mapExactFunctor_projLineO1Class_whiskeringLeft,
    Functor.mapExactFunctor_tateExtClass_whiskeringLeft]
  -- Both sides carry the same `DivisibleBy` instance `fun c ↦ hdiv (φ.obj c)` on
  -- `(φ ⋙ g ⋙ CommRingCat.additiveUnits).obj c = CommRingCat.additiveUnits.obj (g.obj (φ.obj c))`.
  rfl

/-- Restricting `projLineEtaClass g` along `φ : C' ⥤ C` yields `projLineEtaClass (φ ⋙ g)` for
any choice of `DivisibleBy` instances on `(φ ⋙ g) ⋙ CommRingCat.additiveUnits`. -/
theorem mapExactFunctor_projLineEtaClass_whiskeringLeft_of_divisibleBy (φ : C' ⥤ C)
    (g : C ⥤ CommRingCat.{w})
    [hdiv : ∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [hdiv' : ∀ c, DivisibleBy (CommRingCat.additiveUnits.obj ((φ ⋙ g).obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      projLineEtaClass.{t'} (φ ⋙ g) := by
  rw [mapExactFunctor_projLineEtaClass_whiskeringLeft,
    projLineEtaClass_congr_divisibleBy (φ ⋙ g) (fun c ↦ hdiv (φ.obj c)) hdiv']

/-- If `α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free` pulls `projLineO1Class g` back to zero, then
it pulls `projLineEtaClass g` back to zero. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free)
    (h : (Ext.mk₀ α).comp (projLineO1Class.{t} g) (zero_add 1) = 0) :
    (Ext.mk₀ α).comp (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero, h, Ext.zero_comp]

/-- If `α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free` trivializes `projLineCocycle g` as a
coboundary, then `projLineEtaClass g` pulls back to zero along `α`. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_coboundary {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free)
    (u : ∀ c : C, N.obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c)
    (hu : ∀ {c d : C} (f : c ⟶ d),
      u c ≫ (g ⋙ CommRingCat.additiveUnits).map f =
        α.app c ≫ (projLineCocycle g).component f + N.map f ≫ u d) :
    (Ext.mk₀ α).comp (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero α <| by
    rw [projLineO1Class_def]
    exact (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary α u hu

/-- The first Chern class `projLineEtaClass g` pulls back to zero along `b : Y ⟶ g ⋙ projLine`
whenever there is a family of units `v c x : (g.obj c)ˣ` satisfying the twisted naturality identity
`Units.map (g.map f) (v c x) = projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)`. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_units {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (v : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hv : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom.toMonoidHom (v c x) =
        projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_eq_zero_of_units b v hv)

/-- The first Chern class `projLineEtaClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` where the first coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst b hunit)

/-- The first Chern class `projLineEtaClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` where the second coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd b hunit)

/-- The first Chern class `projLineEtaClass g` restricts to zero on the standard affine chart
`projLine.affineChart` (where the first coordinate of `unimodularRow` is a unit). -/
@[simp]
theorem mk₀_comp_projLineEtaClass_affineChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.affineChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_affineChart_eq_zero g)

/-- The first Chern class `projLineEtaClass g` restricts to zero on the standard infinity chart
`projLine.inftyChart` (where the second coordinate of `unimodularRow` is a unit). -/
@[simp]
theorem mk₀_comp_projLineEtaClass_inftyChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.inftyChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_inftyChart_eq_zero g)

end TauCeti
