/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.Algebra.Homology.Ext.FunctorCocycle

import TauCeti.Algebra.Category.Grp.Adjunctions

/-!
# The `𝒪(1)` extension class and first Chern class `η` of the projective line

For a ring-valued functor `g : C ⥤ CommRingCat.{w}`, the transition units
`TauCeti.projLine.rowUnit` of the chosen unimodular rows of `TauCeti.projLine` assemble into a
1-cocycle `TauCeti.projLineCocycle g` from `ℤ[g ⋙ projLine]` to `g ⋙ CommRingCat.additiveUnits`.
Its extension class `TauCeti.projLineO1Class g ∈ Ext¹(ℤ[g ⋙ projLine], g ⋙ G_m)` composes with
the Kummer extension class `CategoryTheory.Functor.tateExtClass` (whenever every
`(g ⋙ CommRingCat.additiveUnits).obj c` is `ℕ`-divisible, in particular when every `g.obj c` is
absolutely integrally closed) to define the first Chern class
`TauCeti.projLineEtaClass g ∈ Ext²(ℤ[g ⋙ projLine], 𝕋_g)` of `𝒪(1)`.

Both `projLineO1Class` and `projLineEtaClass` are compatible with restriction along any functor
`φ : C' ⥤ C`, and vanish upon pullback along any map `b : Y ⟶ g ⋙ projLine` where the first
(or second) coordinate of `unimodularRow` is a unit, in particular on the standard affine and
infinity charts `projLine.affineChart` and `projLine.inftyChart`.

## Main definitions

* `TauCeti.projLineCocycle`: the 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ projLine]` to
  `g ⋙ CommRingCat.additiveUnits`, with `TauCeti.projLineCocycle_component_of` and
  `TauCeti.projLineCocycle_whiskerLeft`.
* `TauCeti.projLineO1Class`: the extension class of `projLineCocycle g` in
  `Ext¹(ℤ[g ⋙ projLine], g ⋙ CommRingCat.additiveUnits)`.
* `TauCeti.projLineEtaClass`: the first Chern class `η = o · k` of `𝒪(1)` in
  `Ext²(ℤ[g ⋙ projLine], (g ⋙ CommRingCat.additiveUnits).tateFunctor)`, with
  `TauCeti.projLineEtaClass_def`.

## Main results

* `TauCeti.mapExactFunctor_projLineO1Class_whiskeringLeft` and
  `TauCeti.mapExactFunctor_projLineEtaClass_whiskeringLeft`: compatibility of `o` and `η` with
  restriction along `φ : C' ⥤ C`.
* `TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst`,
  `TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_coboundary`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd`,
  `TauCeti.mk₀_comp_projLineEtaClass_affineChart_eq_zero`, and
  `TauCeti.mk₀_comp_projLineEtaClass_inftyChart_eq_zero`: vanishing of `o` and `η` under
  coboundary trivializations and on the standard charts of `projLine`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.projLine.cocycle`,
`New.Variety.etaClass`, `New.Variety.map_restrictAlong_etaClass`,
`New.Variety.map_etaClass_eq_zero_of_coboundary`, and
`New.Variety.pullbackAlong_etaClass_eq_zero_of_isUnit`), generalized from `TestOver A` to
arbitrary functors `g : C ⥤ CommRingCat.{w}` with `ℕ`-divisible unit groups and built directly on
`TauCeti.projLine`, `TauCeti.FunctorCocycle`, and `CategoryTheory.Functor.tateExtClass`.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-! ### The `𝒪(1)` 1-cocycle and its `Ext¹` class -/

/-- Coerce a ring unit `x : Rˣ` into `CommRingCat.additiveUnits.obj R`. -/
private def toAdditiveUnits {R : CommRingCat.{w}} (x : Rˣ) : CommRingCat.additiveUnits.obj R :=
  Additive.ofMul x

private lemma toAdditiveUnits_mul {R : CommRingCat.{w}} (x y : Rˣ) :
    toAdditiveUnits (x * y) = toAdditiveUnits x + toAdditiveUnits y :=
  rfl

private lemma additiveUnits_map_toAdditiveUnits {R S : CommRingCat.{w}} (f : R ⟶ S) (x : Rˣ) :
    CommRingCat.additiveUnits.map f (toAdditiveUnits x) =
      toAdditiveUnits (Units.map f.hom.toMonoidHom x) :=
  rfl

/-- Lift a map `α → Rˣ` to a morphism
`AddCommGrpCat.free.obj α ⟶ CommRingCat.additiveUnits.obj R`. -/
private def freeToAdditiveUnits {α : Type w} {R : CommRingCat.{w}} (φ : α → Rˣ) :
    AddCommGrpCat.free.obj α ⟶ CommRingCat.additiveUnits.obj R :=
  AddCommGrpCat.ofHom (FreeAddCommGroup.lift fun a ↦ toAdditiveUnits (φ a))

@[simp]
private lemma freeToAdditiveUnits_freeMk {α : Type w} {R : CommRingCat.{w}} (φ : α → Rˣ) (a : α) :
    freeToAdditiveUnits φ (AddCommGrpCat.freeMk a) = toAdditiveUnits (φ a) := by
  rw [AddCommGrpCat.freeMk_eq_of]
  exact FreeAddCommGroup.lift_apply_of _ a

/-- The 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ projLine]` to `g ⋙ CommRingCat.additiveUnits`, sending
a generator `q ∈ projLine(g(c))` along `f : c ⟶ d` to
`Additive.ofMul (projLine.rowUnit (g.map f) q)`. -/
noncomputable def projLineCocycle (g : C ⥤ CommRingCat.{w}) :
    FunctorCocycle (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) where
  component {c d} f := freeToAdditiveUnits (projLine.rowUnit (g.map f))
  cocycle_comp {c d e} f h := by
    refine AddCommGrpCat.free_hom_ext fun q ↦ ?_
    have hadd (a b : (g ⋙ projLine ⋙ AddCommGrpCat.free).obj c ⟶
        (g ⋙ CommRingCat.additiveUnits).obj e) (x) :
        (a + b) x = a x + b x := rfl
    rw [hadd, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      freeToAdditiveUnits_freeMk, freeToAdditiveUnits_freeMk]
    have hmap : ((g ⋙ projLine ⋙ AddCommGrpCat.free).map f) (AddCommGrpCat.freeMk q) =
        AddCommGrpCat.freeMk (projLine.map (g.map f) q) :=
      AddCommGrpCat.free_map_apply (projLine.map (g.map f)) q
    rw [hmap, freeToAdditiveUnits_freeMk, g.map_comp, Functor.comp_map,
      additiveUnits_map_toAdditiveUnits, ← toAdditiveUnits_mul]
    exact congrArg toAdditiveUnits (projLine.rowUnit_comp (g.map f) (g.map h) q)

/-- Evaluating `projLineCocycle g` on a generator `FreeAddCommGroup.of q` yields
`Additive.ofMul (projLine.rowUnit (g.map f) q)`. -/
@[simp]
theorem projLineCocycle_component_of (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    ((projLineCocycle g).component f).hom (FreeAddCommGroup.of q) =
      Additive.ofMul (projLine.rowUnit (g.map f) q) := by
  exact FreeAddCommGroup.lift_apply_of _ q

/-- Restricting `projLineCocycle g` along `φ : C' ⥤ C` yields `projLineCocycle (φ ⋙ g)`. -/
@[simp]
theorem projLineCocycle_whiskerLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w}) :
    (projLineCocycle g).whiskerLeft φ = projLineCocycle (φ ⋙ g) := by
  refine FunctorCocycle.ext (funext fun c ↦ funext fun d ↦ funext fun f ↦ ?_)
  rw [FunctorCocycle.whiskerLeft_component]
  rfl

/-- The extension class of `𝒪(1)` in `Ext¹(ℤ[g ⋙ projLine], g ⋙ CommRingCat.additiveUnits)`. -/
noncomputable def projLineO1Class (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) 1 :=
  (projLineCocycle g).extClass

/-- Restricting `projLineO1Class g` along `φ : C' ⥤ C` yields `projLineO1Class (φ ⋙ g)`. -/
theorem mapExactFunctor_projLineO1Class_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineO1Class.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      projLineO1Class.{t'} (φ ⋙ g) := by
  rw [projLineO1Class, projLineO1Class, FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft,
    projLineCocycle_whiskerLeft]

/-- The `𝒪(1)` class `projLineO1Class g` pulls back to zero along any map `b : Y ⟶ g ⋙ projLine`
whose image lands in the locus where the first coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  let u (c : C) : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c :=
    freeToAdditiveUnits fun x ↦ (hunit c x).unit
  refine (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary _ u fun {c d} f ↦ ?_
  refine AddCommGrpCat.free_hom_ext fun x ↦ ?_
  have hadd (a b : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj d) (y) :
      (a + b) y = a y + b y := rfl
  rw [hadd, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hb : ((Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom).app c) (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk (b.app c x) := by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id]
    exact AddCommGrpCat.free_map_apply (b.app c) x
  have hY : ((Y ⋙ AddCommGrpCat.free).map f) (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk (Y.map f x) :=
    AddCommGrpCat.free_map_apply (Y.map f) x
  rw [hb, hY, projLineCocycle, freeToAdditiveUnits_freeMk, freeToAdditiveUnits_freeMk,
    freeToAdditiveUnits_freeMk, Functor.comp_map, additiveUnits_map_toAdditiveUnits,
    ← toAdditiveUnits_mul]
  refine congrArg toAdditiveUnits (Units.ext ?_)
  have hfst := projLine.fst_unimodularRow_map (g.map f) (b.app c x)
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simp only [Units.val_mul, Units.coe_map, IsUnit.unit_spec]
  rw [← hnat]
  exact hfst

/-- The `𝒪(1)` class `projLineO1Class g` pulls back to zero along any map `b : Y ⟶ g ⋙ projLine`
whose image lands in the locus where the second coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  let u (c : C) : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c :=
    freeToAdditiveUnits fun x ↦ (hunit c x).unit
  refine (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary _ u fun {c d} f ↦ ?_
  refine AddCommGrpCat.free_hom_ext fun x ↦ ?_
  have hadd (a b : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj d) (y) :
      (a + b) y = a y + b y := rfl
  rw [hadd, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hb : ((Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom).app c) (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk (b.app c x) := by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id]
    exact AddCommGrpCat.free_map_apply (b.app c) x
  have hY : ((Y ⋙ AddCommGrpCat.free).map f) (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk (Y.map f x) :=
    AddCommGrpCat.free_map_apply (Y.map f) x
  rw [hb, hY, projLineCocycle, freeToAdditiveUnits_freeMk, freeToAdditiveUnits_freeMk,
    freeToAdditiveUnits_freeMk, Functor.comp_map, additiveUnits_map_toAdditiveUnits,
    ← toAdditiveUnits_mul]
  refine congrArg toAdditiveUnits (Units.ext ?_)
  have hsnd := projLine.snd_unimodularRow_map (g.map f) (b.app c x)
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simp only [Units.val_mul, Units.coe_map, IsUnit.unit_spec]
  rw [← hnat]
  exact hsnd

/-! ### The first Chern class `η` in `Ext²` -/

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

/-- Restricting `projLineEtaClass g` along `φ : C' ⥤ C` yields `projLineEtaClass (φ ⋙ g)`. -/
theorem mapExactFunctor_projLineEtaClass_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [hdiv : ∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      @projLineEtaClass.{t'} _ _ (φ ⋙ g) (fun c ↦ hdiv (φ.obj c)) _ := by
  rw [projLineEtaClass_def, projLineEtaClass_def, Ext.mapExactFunctor_comp,
    mapExactFunctor_projLineO1Class_whiskeringLeft,
    Functor.mapExactFunctor_tateExtClass_whiskeringLeft]
  rfl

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
    (Ext.mk₀ α).comp (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero,
    projLineO1Class, (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary α u hu,
    Ext.zero_comp]

/-- The first Chern class `projLineEtaClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` where the first coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero,
    mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst b hunit, Ext.zero_comp]

/-- The first Chern class `projLineEtaClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` where the second coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero,
    mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd b hunit, Ext.zero_comp]

/-- The first Chern class `projLineEtaClass g` restricts to zero on the standard affine chart
`projLine.affineChart` (where the first coordinate of `unimodularRow` is a unit). -/
theorem mk₀_comp_projLineEtaClass_affineChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.affineChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst (g.whiskerLeft projLine.affineChart.ι)
    fun _ x ↦ (projLine.mem_affineChart_iff x.val).mp x.property

/-- The first Chern class `projLineEtaClass g` restricts to zero on the standard infinity chart
`projLine.inftyChart` (where the second coordinate of `unimodularRow` is a unit). -/
theorem mk₀_comp_projLineEtaClass_inftyChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.inftyChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd (g.whiskerLeft projLine.inftyChart.ι)
    fun _ x ↦ (projLine.mem_inftyChart_iff x.val).mp x.property

end TauCeti
