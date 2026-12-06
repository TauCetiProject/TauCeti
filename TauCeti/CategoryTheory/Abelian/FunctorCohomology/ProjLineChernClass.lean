/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
import TauCeti.Algebra.Category.Grp.Adjunctions

/-!
# The `𝒪(1)` cocycle and first Chern class on the projective line functor

Given a functor `g : C ⥤ CommRingCat.{w}`, the transition units `TauCeti.projLine.rowUnit` of the
chosen unimodular rows on the projective line functor `TauCeti.projLine` assemble into a 1-cocycle
`TauCeti.projLine.cocycle g` from `(g ⋙ projLine) ⋙ AddCommGrpCat.free` to
`g ⋙ CommRingCat.additiveUnits`, representing the line bundle `𝒪(1)`.

When every ring `g.obj c` has `ℕ`-divisible unit group, composing the `Ext¹` class of
`projLine.cocycle g` with the Kummer class
`CategoryTheory.Functor.kummerClass (g ⋙ CommRingCat.additiveUnits)` yields the first
Chern class `TauCeti.projLine.firstChernClass g ∈ Ext²(ℤ[g ⋙ ℙ¹], 𝕋)`.

This file proves restriction naturality of `projLine.cocycle` and `projLine.firstChernClass` along
any functor `φ : C' ⥤ C`, coboundary trivialization of both `(projLine.cocycle g).extClass` and
`projLine.firstChernClass g`, and vanishing of both classes when pulled back into either standard
chart of `ℙ¹` (where the first or second coordinate of `unimodularRow` is a unit).

## Main definitions and results

* `TauCeti.projLine.cocycle`: the 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ ℙ¹]` to `g ⋙ G_m`, with
  `cocycle_component_of` and `cocycle_whiskerLeft`.
* `TauCeti.projLine.firstChernClass`: the degree-2 first Chern class `η ∈ Ext²(ℤ[g ⋙ ℙ¹], 𝕋)`,
  with `firstChernClass_def` and `mapExactFunctor_firstChernClass_whiskeringLeft`.
* `TauCeti.projLine.mk₀_comp_firstChernClass_eq_zero_of_mk₀_comp_cocycle_extClass`: any map killing
  `(cocycle g).extClass` also kills `firstChernClass g`.
* `TauCeti.projLine.mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit` and
  `TauCeti.projLine.mk₀_comp_firstChernClass_eq_zero_of_mul_rowUnit`: trivialization of the `𝒪(1)`
  extension class and of `firstChernClass` along any map `b : Y ⟶ g ⋙ ℙ¹` whose `rowUnit` is a
  coboundary.
* `TauCeti.projLine.mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_fst`,
  `TauCeti.projLine.mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_snd`,
  `TauCeti.projLine.mk₀_comp_firstChernClass_eq_zero_of_isUnit_fst`,
  `TauCeti.projLine.mk₀_comp_firstChernClass_eq_zero_of_isUnit_snd`: vanishing of the `𝒪(1)`
  cocycle class and of `firstChernClass` on maps landing in the affine chart or the infinity chart.

## References

* Grothendieck, *SGA 5*, Exposé VII (Jouanolou), LNM 589, Springer (1977), §2.2.
* Milne, *Étale Cohomology*, Princeton University Press (1980), Chapter VI.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.projLine.cocycle`,
`New.Variety.etaClass`, `New.Variety.map_restrictAlong_etaClass`,
`New.Variety.map_etaClass_eq_zero_of_coboundary`,
`New.Variety.pullbackAlong_etaClass_eq_zero_of_isUnit`).
-/

public section

open CategoryTheory Limits Abelian

universe t t' w v u v' u'

namespace TauCeti.projLine

section Cocycle

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

private noncomputable def cocycleComponent (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d) :
    ((g ⋙ projLine) ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj d :=
  AddCommGrpCat.freeDesc fun q ↦ (Additive.ofMul (rowUnit (g.map f) q) : Additive (g.obj d)ˣ)

private theorem additiveUnits_map_ofMul {R S : CommRingCat.{w}} (φ : R ⟶ S) (u : Rˣ) :
    (CommRingCat.additiveUnits.map φ) (Additive.ofMul u : CommRingCat.additiveUnits.obj R) =
      (Additive.ofMul (Units.map φ.hom u) : CommRingCat.additiveUnits.obj S) :=
  Additive.toMul.injective (CommRingCat.additiveUnits_map_apply φ (Additive.ofMul u))

private theorem freeDesc_ofMul_apply {R : CommRingCat.{w}} {α : Type w} (u : α → Rˣ) (a : α) :
    (AddCommGrpCat.freeDesc (A := CommRingCat.additiveUnits.obj R)
        fun x ↦ (Additive.ofMul (u x) : Additive Rˣ)) (AddCommGrpCat.freeMk a) =
      (Additive.ofMul (u a) : CommRingCat.additiveUnits.obj R) :=
  AddCommGrpCat.freeDesc_apply _ a

private theorem freeDesc_comp_additiveUnits_map {R S : CommRingCat.{w}} {α : Type w}
    (φ : R ⟶ S) (u : α → Rˣ) (a : α) :
    ((AddCommGrpCat.freeDesc (A := CommRingCat.additiveUnits.obj R)
        fun x ↦ (Additive.ofMul (u x) : Additive Rˣ)) ≫ CommRingCat.additiveUnits.map φ)
      (AddCommGrpCat.freeMk a) =
      (Additive.ofMul (Units.map φ.hom (u a)) : CommRingCat.additiveUnits.obj S) := by
  rw [ConcreteCategory.comp_apply, freeDesc_ofMul_apply, additiveUnits_map_ofMul]

private theorem free_map_comp_freeDesc {R : CommRingCat.{w}} {α β : Type w}
    (f : α ⟶ β) (u : β → Rˣ) (a : α) :
    (AddCommGrpCat.free.map f ≫
        AddCommGrpCat.freeDesc (A := CommRingCat.additiveUnits.obj R)
          fun x ↦ (Additive.ofMul (u x) : Additive Rˣ))
      (AddCommGrpCat.freeMk a) =
      (Additive.ofMul (u (f a)) : CommRingCat.additiveUnits.obj R) := by
  rw [ConcreteCategory.comp_apply, AddCommGrpCat.free_map_apply, freeDesc_ofMul_apply]

/-- The 1-cocycle of `𝒪(1)` along `g : C ⥤ CommRingCat.{w}`: on a morphism `f : c ⟶ d`, it sends a
generator `q : projLine.obj (g.obj c)` to its row-transition unit `rowUnit (g.map f) q` written
additively. -/
noncomputable def cocycle (g : C ⥤ CommRingCat.{w}) :
    FunctorCocycle ((g ⋙ projLine) ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) where
  component f := cocycleComponent g f
  cocycle_comp {c d e} f h := AddCommGrpCat.free_hom_ext fun q ↦ by
    rw [AddCommGrpCat.hom_add_apply, Functor.comp_map g CommRingCat.additiveUnits,
      Functor.comp_map (g ⋙ projLine) AddCommGrpCat.free, Functor.comp_map g projLine]
    dsimp only [cocycleComponent]
    rw [freeDesc_ofMul_apply, freeDesc_comp_additiveUnits_map, free_map_comp_freeDesc,
      g.map_comp, rowUnit_comp]
    exact ofMul_mul (α := (g.obj e)ˣ) _ _

/-- On a generator `q`, the component of `projLine.cocycle g` at `f` is `rowUnit (g.map f) q`. -/
@[simp]
theorem cocycle_component_of (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    (cocycle g).component f (FreeAddCommGroup.of q) = Additive.ofMul (rowUnit (g.map f) q) := by
  rw [← AddCommGrpCat.freeMk_eq_of]
  exact AddCommGrpCat.freeDesc_apply _ q

/-- Whiskering `projLine.cocycle g` on the left by `φ : C' ⥤ C` gives `projLine.cocycle (φ ⋙ g)`. -/
@[simp]
theorem cocycle_whiskerLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w}) :
    (cocycle g).whiskerLeft φ = cocycle (φ ⋙ g) := by
  refine FunctorCocycle.ext <| funext fun c ↦ funext fun d ↦ funext fun f ↦ ?_
  refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun q ↦ ?_
  simp only [FunctorCocycle.whiskerLeft_component]
  exact (cocycle_component_of g (φ.map f) q).trans (cocycle_component_of (φ ⋙ g) f q).symm

end Cocycle

section FirstChernClass

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The first Chern class `η ∈ Ext²(ℤ[g ⋙ ℙ¹], 𝕋)` of `𝒪(1)` along a functor
`g : C ⥤ CommRingCat.{w}` whose unit groups are `ℕ`-divisible: the Yoneda product
of the `𝒪(1)` 1-cocycle extension class in `Ext¹(ℤ[g ⋙ ℙ¹], G_m)` with the Kummer class
`CategoryTheory.Functor.kummerClass (g ⋙ CommRingCat.additiveUnits) ∈ Ext¹(G_m, 𝕋)`. -/
noncomputable def firstChernClass (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} ((g ⋙ projLine) ⋙ AddCommGrpCat.free)
      (g ⋙ CommRingCat.additiveUnits).tateFunctor 2 :=
  (cocycle g).extClass.comp (Functor.kummerClass.{t} (g ⋙ CommRingCat.additiveUnits)) rfl

/-- Defining equation of `projLine.firstChernClass`. -/
theorem firstChernClass_def (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    firstChernClass.{t} g =
      (cocycle g).extClass.comp (Functor.kummerClass.{t} (g ⋙ CommRingCat.additiveUnits)) rfl := by
  unfold firstChernClass; rfl

/-- Restricting `projLine.firstChernClass g` along a functor `φ : C' ⥤ C` yields
`projLine.firstChernClass (φ ⋙ g)`. -/
theorem mapExactFunctor_firstChernClass_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [hg : ∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    letI : ∀ c, DivisibleBy (((φ ⋙ g) ⋙ CommRingCat.additiveUnits).obj c) ℕ := fun c ↦ hg (φ.obj c)
    (firstChernClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      firstChernClass.{t'} (φ ⋙ g) := by
  let _ : ∀ c, DivisibleBy (((φ ⋙ g) ⋙ CommRingCat.additiveUnits).obj c) ℕ := fun c ↦ hg (φ.obj c)
  rw [firstChernClass_def, firstChernClass_def, Ext.mapExactFunctor_comp,
    FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft, cocycle_whiskerLeft,
    Functor.mapExactFunctor_kummerClass_whiskeringLeft]
  -- `((φ ⋙ g) ⋙ additiveUnits).tateFunctor` is definitionally
  -- `W.obj (g ⋙ additiveUnits).tateFunctor` (`Functor.tateFunctor_whiskerLeft`), and both sides
  -- share the same `DivisibleBy` instance `fun c ↦ hg (φ.obj c)`.
  rfl

end FirstChernClass

section Vanishing

variable {C : Type u} [Category.{v} C]

/-- Any morphism `α : F' ⟶ ℤ[g ⋙ ℙ¹]` killing the `𝒪(1)` 1-cocycle class also kills
`projLine.firstChernClass g`. -/
theorem mk₀_comp_firstChernClass_eq_zero_of_mk₀_comp_cocycle_extClass (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F' : C ⥤ AddCommGrpCat.{w}} (α : F' ⟶ (g ⋙ projLine) ⋙ AddCommGrpCat.free)
    (h : (Ext.mk₀ α).comp (cocycle g).extClass (zero_add 1) = 0) :
    (Ext.mk₀ α).comp (firstChernClass.{t} g) (zero_add 2) = 0 := by
  rw [firstChernClass_def, ← Ext.comp_assoc _ _ _ (zero_add 1) rfl (zero_add 2), h, Ext.zero_comp]

/-- If a natural transformation `b : Y ⟶ g ⋙ projLine` admits a family of units `u c x : (g.obj c)ˣ`
trivializing `rowUnit` along every morphism `f : c ⟶ d`, then pulling back `(cocycle g).extClass`
along `ℤ[b]` gives zero in `Ext¹(ℤ[Y], g ⋙ G_m)`. -/
theorem mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (u : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hu : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom (u c x) = rowUnit (g.map f) (b.app c x) * u d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (cocycle g).extClass (zero_add 1) = 0 := by
  let uHom (c : C) : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c :=
    AddCommGrpCat.freeDesc fun x ↦ (Additive.ofMul (u c x) : Additive (g.obj c)ˣ)
  refine (cocycle g).mk₀_comp_extClass_eq_zero_of_coboundary
    (Functor.whiskerRight b AddCommGrpCat.free) uHom fun {c d} f ↦
      AddCommGrpCat.free_hom_ext fun x ↦ by
        rw [AddCommGrpCat.hom_add_apply, Functor.comp_map g CommRingCat.additiveUnits,
          Functor.comp_map Y AddCommGrpCat.free, Functor.whiskerRight_app]
        dsimp only [cocycle, cocycleComponent, uHom]
        rw [freeDesc_comp_additiveUnits_map, free_map_comp_freeDesc, free_map_comp_freeDesc]
        exact (congrArg Additive.ofMul (hu f x)).trans (ofMul_mul (α := (g.obj d)ˣ) _ _)

/-- If a natural transformation `b : Y ⟶ g ⋙ projLine` admits a family of units
`u c x : (g.obj c)ˣ` trivializing `rowUnit` along every morphism `f : c ⟶ d`, then pulling back
`firstChernClass g` along `ℤ[b]` gives zero in `Ext²(ℤ[Y], 𝕋)`. -/
theorem mk₀_comp_firstChernClass_eq_zero_of_mul_rowUnit (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine) (u : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hu : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom (u c x) = rowUnit (g.map f) (b.app c x) * u d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_firstChernClass_eq_zero_of_mk₀_comp_cocycle_extClass g _
    (mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit g b u hu)

private theorem isUnit_coord_mul_rowUnit (g : C ⥤ CommRingCat.{w}) {Y : C ⥤ Type w}
    (b : Y ⟶ g ⋙ projLine) (coord : ∀ {R : CommRingCat.{w}}, R × R → R)
    (hcoord : ∀ {R S : CommRingCat.{w}} (φ : R ⟶ S) (q : projLine.obj R),
      φ.hom (coord (unimodularRow q)) =
        (rowUnit φ q : S) * coord (unimodularRow (projLine.map φ q)))
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (coord (unimodularRow (b.app c x))))
    {c d : C} (f : c ⟶ d) (x : Y.obj c) :
    Units.map (g.map f).hom (hb c x).unit =
      rowUnit (g.map f) (b.app c x) * (hb d (Y.map f x)).unit :=
  Units.ext <| by
    have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
      (ConcreteCategory.congr_hom (b.naturality f) x).symm
    rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, IsUnit.unit_spec,
      ← hnat]
    exact hcoord (g.map f) (b.app c x)

/-- The `𝒪(1)` 1-cocycle class pulls back to zero along any map `b : Y ⟶ g ⋙ projLine` landing in
the affine chart (where the first coordinate of `unimodularRow` is a unit). -/
theorem mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_fst (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (cocycle g).extClass (zero_add 1) = 0 :=
  mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit g b (fun c x ↦ (hb c x).unit)
    (isUnit_coord_mul_rowUnit g b Prod.fst (fun φ q ↦ fst_unimodularRow_map φ q) hb)

/-- The `𝒪(1)` 1-cocycle class pulls back to zero along any map `b : Y ⟶ g ⋙ projLine` landing in
the infinity chart (where the second coordinate of `unimodularRow` is a unit). -/
theorem mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_snd (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (cocycle g).extClass (zero_add 1) = 0 :=
  mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit g b (fun c x ↦ (hb c x).unit)
    (isUnit_coord_mul_rowUnit g b Prod.snd (fun φ q ↦ snd_unimodularRow_map φ q) hb)

/-- The first Chern class `projLine.firstChernClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` landing in the affine chart (where the first coordinate of `unimodularRow`
is a unit). -/
theorem mk₀_comp_firstChernClass_eq_zero_of_isUnit_fst (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_firstChernClass_eq_zero_of_mk₀_comp_cocycle_extClass g _
    (mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_fst g b hb)

/-- The first Chern class `projLine.firstChernClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` landing in the infinity chart (where the second coordinate of
`unimodularRow` is a unit). -/
theorem mk₀_comp_firstChernClass_eq_zero_of_isUnit_snd (g : C ⥤ CommRingCat.{w})
    [∀ c, DivisibleBy ((g ⋙ CommRingCat.additiveUnits).obj c) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_firstChernClass_eq_zero_of_mk₀_comp_cocycle_extClass g _
    (mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_snd g b hb)

end Vanishing

end TauCeti.projLine
