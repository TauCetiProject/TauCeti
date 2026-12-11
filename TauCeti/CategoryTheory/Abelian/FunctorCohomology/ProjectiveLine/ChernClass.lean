/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.Algebra.Homology.Ext.FunctorCocycle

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
`φ : C' ⥤ C`, and vanish upon pullback along any map `b : Y ⟶ g ⋙ projLine` admitting a unit
trivialization (in particular, where the first or second coordinate of `unimodularRow` is a unit,
and on the standard affine and infinity charts `projLine.affineChart` and `projLine.inftyChart`).

## Main definitions

* `TauCeti.projLineCocycle`: the 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ projLine]` to
  `g ⋙ CommRingCat.additiveUnits`, with `TauCeti.projLineCocycle_component`,
  `TauCeti.projLineCocycle_component_freeMk`, and `TauCeti.projLineCocycle_whiskerLeft`.
* `TauCeti.projLineO1Class`: the extension class of `projLineCocycle g` in
  `Ext¹(ℤ[g ⋙ projLine], g ⋙ CommRingCat.additiveUnits)`, with `TauCeti.projLineO1Class_def`.
* `TauCeti.projLineEtaClass`: the first Chern class `η = o · k` of `𝒪(1)` in
  `Ext²(ℤ[g ⋙ projLine], (g ⋙ CommRingCat.additiveUnits).tateFunctor)`, with
  `TauCeti.projLineEtaClass_def`.

## Main results

* `TauCeti.mapExactFunctor_projLineO1Class_whiskeringLeft` and
  `TauCeti.mapExactFunctor_projLineEtaClass_whiskeringLeft`: compatibility of `o` and `η` with
  restriction along `φ : C' ⥤ C`.
* `TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_units`,
  `TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst`,
  `TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_coboundary`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_units`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst`,
  `TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd`,
  `TauCeti.mk₀_comp_projLineEtaClass_affineChart_eq_zero`, and
  `TauCeti.mk₀_comp_projLineEtaClass_inftyChart_eq_zero`: vanishing of `o` and `η` under
  unit/coboundary trivializations and on the standard charts of `projLine`.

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

/-- The 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ projLine]` to `g ⋙ CommRingCat.additiveUnits`, sending
a generator `q ∈ projLine(g(c))` along `f : c ⟶ d` to
`Additive.ofMul (projLine.rowUnit (g.map f) q)`. -/
noncomputable def projLineCocycle (g : C ⥤ CommRingCat.{w}) :
    FunctorCocycle (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) where
  component {c d} f :=
    AddCommGrpCat.freeDesc (A := (g ⋙ CommRingCat.additiveUnits).obj d) fun q ↦
      Additive.ofMul (projLine.rowUnit (g.map f) q)
  cocycle_comp {c d e} f h := by
    refine AddCommGrpCat.free_hom_ext fun q ↦ ?_
    have hL : (AddCommGrpCat.freeDesc (A := (g ⋙ CommRingCat.additiveUnits).obj e)
        fun q ↦ Additive.ofMul (projLine.rowUnit (g.map (f ≫ h)) q)) (AddCommGrpCat.freeMk q) =
        (Additive.ofMul (projLine.rowUnit (g.map (f ≫ h)) q) :
          (g ⋙ CommRingCat.additiveUnits).obj e) :=
      AddCommGrpCat.freeDesc_apply _ q
    have hR1 : (AddCommGrpCat.freeDesc (A := (g ⋙ CommRingCat.additiveUnits).obj d)
        fun q ↦ Additive.ofMul (projLine.rowUnit (g.map f) q)) (AddCommGrpCat.freeMk q) =
        (Additive.ofMul (projLine.rowUnit (g.map f) q) :
          (g ⋙ CommRingCat.additiveUnits).obj d) :=
      AddCommGrpCat.freeDesc_apply _ q
    have hmap : ((g ⋙ projLine ⋙ AddCommGrpCat.free).map f) (AddCommGrpCat.freeMk q) =
        AddCommGrpCat.freeMk (projLine.map (g.map f) q) :=
      AddCommGrpCat.free_map_apply (projLine.map (g.map f)) q
    have hR2 : (AddCommGrpCat.freeDesc (A := (g ⋙ CommRingCat.additiveUnits).obj e)
        fun q ↦ Additive.ofMul (projLine.rowUnit (g.map h) q))
          (AddCommGrpCat.freeMk (projLine.map (g.map f) q)) =
        (Additive.ofMul (projLine.rowUnit (g.map h) (projLine.map (g.map f) q)) :
          (g ⋙ CommRingCat.additiveUnits).obj e) :=
      AddCommGrpCat.freeDesc_apply _ _
    rw [AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      hL, hR1, hmap, hR2, Functor.comp_map]
    have hact : (CommRingCat.additiveUnits.map (g.map h))
          (Additive.ofMul (projLine.rowUnit (g.map f) q) : (g ⋙ CommRingCat.additiveUnits).obj d) =
        (Additive.ofMul (Units.map (g.map h).hom.toMonoidHom (projLine.rowUnit (g.map f) q)) :
          (g ⋙ CommRingCat.additiveUnits).obj e) :=
      Additive.toMul.injective (CommRingCat.additiveUnits_map_apply (g.map h) _)
    rw [hact, g.map_comp, projLine.rowUnit_comp]
    exact ofMul_mul (α := (g.obj e)ˣ) _ _

/-- Explicit formula for the component of `projLineCocycle g` along `f : c ⟶ d`. -/
theorem projLineCocycle_component (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d) :
    (projLineCocycle g).component f =
      AddCommGrpCat.freeDesc (A := (g ⋙ CommRingCat.additiveUnits).obj d) fun q ↦
        Additive.ofMul (projLine.rowUnit (g.map f) q) := by
  rfl

/-- Evaluating `projLineCocycle g` on a generator `AddCommGrpCat.freeMk q` yields
`Additive.ofMul (projLine.rowUnit (g.map f) q)`. -/
@[simp]
theorem projLineCocycle_component_freeMk (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    (projLineCocycle g).component f (AddCommGrpCat.freeMk q) =
      (Additive.ofMul (projLine.rowUnit (g.map f) q) :
        CommRingCat.additiveUnits.obj (g.obj d)) := by
  rw [projLineCocycle_component]
  exact AddCommGrpCat.freeDesc_apply _ q

/-- Restricting `projLineCocycle g` along `φ : C' ⥤ C` yields `projLineCocycle (φ ⋙ g)`. -/
@[simp]
theorem projLineCocycle_whiskerLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w}) :
    (projLineCocycle g).whiskerLeft φ = projLineCocycle (φ ⋙ g) := by
  refine FunctorCocycle.ext (funext fun c ↦ funext fun d ↦ funext fun f ↦ ?_)
  rw [FunctorCocycle.whiskerLeft_component, projLineCocycle_component, projLineCocycle_component,
    Functor.comp_map]
  -- Both sides are `freeDesc` of the same function into `CommRingCat.additiveUnits.obj _`.
  rfl

/-- The extension class of `𝒪(1)` in `Ext¹(ℤ[g ⋙ projLine], g ⋙ CommRingCat.additiveUnits)`. -/
noncomputable def projLineO1Class (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) 1 :=
  (projLineCocycle g).extClass

/-- Defining equation of `TauCeti.projLineO1Class`. -/
theorem projLineO1Class_def (g : C ⥤ CommRingCat.{w}) [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    projLineO1Class.{t} g = (projLineCocycle g).extClass := by
  rfl

/-- Restricting `projLineO1Class g` along `φ : C' ⥤ C` yields `projLineO1Class (φ ⋙ g)`. -/
theorem mapExactFunctor_projLineO1Class_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineO1Class.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      projLineO1Class.{t'} (φ ⋙ g) := by
  rw [projLineO1Class_def, projLineO1Class_def,
    FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft, projLineCocycle_whiskerLeft]

/-- The `𝒪(1)` class `projLineO1Class g` pulls back to zero along `b : Y ⟶ g ⋙ projLine` whenever
there is a family of units `v c x : (g.obj c)ˣ` satisfying the twisted naturality identity
`Units.map (g.map f) (v c x) = projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)`. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_units {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (v : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hv : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom.toMonoidHom (v c x) =
        projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  rw [projLineO1Class_def]
  let u (c : C) : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c :=
    AddCommGrpCat.freeDesc fun x ↦ Additive.ofMul (v c x)
  refine (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary _ u fun {c d} f ↦ ?_
  refine AddCommGrpCat.free_hom_ext fun x ↦ ?_
  have hb : ((Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom).app c) (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk (b.app c x) := by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id]
    exact AddCommGrpCat.free_map_apply (b.app c) x
  have hY : ((Y ⋙ AddCommGrpCat.free).map f) (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk (Y.map f x) :=
    AddCommGrpCat.free_map_apply (Y.map f) x
  have hu_c : u c (AddCommGrpCat.freeMk x) =
      (Additive.ofMul (v c x) : (g ⋙ CommRingCat.additiveUnits).obj c) :=
    AddCommGrpCat.freeDesc_apply _ x
  have hu_d : u d (AddCommGrpCat.freeMk (Y.map f x)) =
      (Additive.ofMul (v d (Y.map f x)) : (g ⋙ CommRingCat.additiveUnits).obj d) :=
    AddCommGrpCat.freeDesc_apply _ _
  rw [AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hb, hY, projLineCocycle_component_freeMk, hu_c, hu_d,
    Functor.comp_map]
  have hact : (CommRingCat.additiveUnits.map (g.map f))
        (Additive.ofMul (v c x) : (g ⋙ CommRingCat.additiveUnits).obj c) =
      (Additive.ofMul (Units.map (g.map f).hom.toMonoidHom (v c x)) :
        (g ⋙ CommRingCat.additiveUnits).obj d) :=
    Additive.toMul.injective (CommRingCat.additiveUnits_map_apply (g.map f) _)
  rw [hact, hv f x]
  exact ofMul_mul (α := (g.obj d)ˣ) _ _

/-- The `𝒪(1)` class `projLineO1Class g` pulls back to zero along any map `b : Y ⟶ g ⋙ projLine`
whose image lands in the locus where the first coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  refine mk₀_comp_projLineO1Class_eq_zero_of_units b (fun c x ↦ (hunit c x).unit) fun {c d} f x ↦
    Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simpa only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, ← hnat] using
    projLine.fst_unimodularRow_map (g.map f) (b.app c x)

/-- The `𝒪(1)` class `projLineO1Class g` pulls back to zero along any map `b : Y ⟶ g ⋙ projLine`
whose image lands in the locus where the second coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  refine mk₀_comp_projLineO1Class_eq_zero_of_units b (fun c x ↦ (hunit c x).unit) fun {c d} f x ↦
    Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simpa only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, ← hnat] using
    projLine.snd_unimodularRow_map (g.map f) (b.app c x)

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
  -- Both sides carry the same `DivisibleBy` proof `fun c ↦ hdiv (φ.obj c)` on
  -- `(φ ⋙ g ⋙ CommRingCat.additiveUnits).obj c = CommRingCat.additiveUnits.obj (g.obj (φ.obj c))`.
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
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero, projLineO1Class_def,
    (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary α u hu, Ext.zero_comp]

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
      (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero,
    mk₀_comp_projLineO1Class_eq_zero_of_units b v hv, Ext.zero_comp]

/-- The first Chern class `projLineEtaClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` where the first coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  refine mk₀_comp_projLineEtaClass_eq_zero_of_units b (fun c x ↦ (hunit c x).unit) fun {c d} f x ↦
    Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simpa only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, ← hnat] using
    projLine.fst_unimodularRow_map (g.map f) (b.app c x)

/-- The first Chern class `projLineEtaClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` where the second coordinate of `unimodularRow` is a unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [∀ c, DivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  refine mk₀_comp_projLineEtaClass_eq_zero_of_units b (fun c x ↦ (hunit c x).unit) fun {c d} f x ↦
    Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simpa only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, ← hnat] using
    projLine.snd_unimodularRow_map (g.map f) (b.app c x)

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
