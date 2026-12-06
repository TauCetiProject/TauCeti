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

/-!
# The `𝒪(1)` cocycle and first Chern class on the projective line functor

Given a functor `g : C ⥤ CommRingCat.{w}`, the transition units `TauCeti.projLine.rowUnit` of the
chosen unimodular rows on the projective line functor `TauCeti.projLine` assemble into a 1-cocycle
`TauCeti.projLine.cocycle g` from `(g ⋙ projLine) ⋙ AddCommGrpCat.free` to
`g ⋙ CommRingCat.additiveUnits`, representing the line bundle `𝒪(1)`.

When every ring `g.obj c` is absolutely integrally closed, the Kummer sequence
`0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0` (`CategoryTheory.Functor.kummerShortComplex_shortExact`) is short
exact, and composing the `Ext¹` class of `projLine.cocycle g` with the Kummer extension class yields
the first Chern class
`TauCeti.projLine.firstChernClass g ∈ Ext²(ℤ[g ⋙ ℙ¹], 𝕋)`.

This file proves restriction naturality of `projLine.cocycle` and `projLine.firstChernClass` along
any functor `φ : C' ⥤ C`, coboundary trivialization of both `(projLine.cocycle g).extClass` and
`projLine.firstChernClass g` by a family of units multiplying with `rowUnit`, and vanishing of both
classes when pulled back into either standard chart of `ℙ¹` (where the first or second coordinate
of `unimodularRow` is a unit).

## Main definitions and results

* `TauCeti.projLine.cocycleComponent`, `TauCeti.projLine.cocycleComponent_of`: component map of the
  `𝒪(1)` 1-cocycle on a morphism `f : c ⟶ d`, sending `q` to `rowUnit (g.map f) q`.
* `TauCeti.projLine.cocycle`: the 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ ℙ¹]` to `g ⋙ G_m`, with
  `cocycle_component_of` and `cocycle_whiskerLeft`.
* `TauCeti.projLine.firstChernClass`: the degree-2 first Chern class `η ∈ Ext²(ℤ[g ⋙ ℙ¹], 𝕋)`,
  with `firstChernClass_def` and `mapExactFunctor_firstChernClass_whiskeringLeft`.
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

/-- The component of the `𝒪(1)` 1-cocycle along `g : C ⥤ CommRingCat.{w}` at a morphism
`f : c ⟶ d`, sending a generator `q` to `Additive.ofMul (rowUnit (g.map f) q)`. -/
noncomputable def cocycleComponent (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d) :
    ((g ⋙ projLine) ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj d :=
  AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun q ↦ Additive.ofMul (rowUnit (g.map f) q)

/-- Evaluation of `cocycleComponent` on a generator `q : projLine.obj (g.obj c)`. -/
@[simp]
theorem cocycleComponent_of (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    (cocycleComponent g f).hom (FreeAddCommGroup.of q) = Additive.ofMul (rowUnit (g.map f) q) :=
  FreeAddCommGroup.lift_apply_of _ q

/-- The 1-cocycle of `𝒪(1)` along `g : C ⥤ CommRingCat.{w}`: on a morphism `f : c ⟶ d`, it sends a
generator `q : projLine.obj (g.obj c)` to its row-transition unit `rowUnit (g.map f) q` written
additively. -/
noncomputable def cocycle (g : C ⥤ CommRingCat.{w}) :
    FunctorCocycle ((g ⋙ projLine) ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) where
  component f := cocycleComponent g f
  cocycle_comp {c d e} f h := by
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun q ↦ ?_
    have h₁ : (cocycleComponent g (f ≫ h)).hom (FreeAddCommGroup.of q) =
        Additive.ofMul (rowUnit (g.map (f ≫ h)) q) :=
      cocycleComponent_of g (f ≫ h) q
    have h₂ : (cocycleComponent g f ≫ (g ⋙ CommRingCat.additiveUnits).map h +
        ((g ⋙ projLine) ⋙ AddCommGrpCat.free).map f ≫ cocycleComponent g h).hom
          (FreeAddCommGroup.of q) =
        Additive.ofMul (Units.map (g.map h).hom (rowUnit (g.map f) q)) +
          Additive.ofMul (rowUnit (g.map h) (projLine.map (g.map f) q)) := by
      refine congrArg₂ (HAdd.hAdd (α := (g ⋙ CommRingCat.additiveUnits).obj e)) ?_ ?_
      · exact congrArg ((g ⋙ CommRingCat.additiveUnits).map h).hom (cocycleComponent_of g f q)
      · exact (congrArg (cocycleComponent g h).hom (FreeAddCommGroup.map_of_apply q)).trans
          (cocycleComponent_of g h _)
    have h₃ : Additive.ofMul (rowUnit (g.map (f ≫ h)) q) =
        Additive.ofMul (Units.map (g.map h).hom (rowUnit (g.map f) q)) +
          Additive.ofMul (rowUnit (g.map h) (projLine.map (g.map f) q)) := by
      rw [g.map_comp, rowUnit_comp, ofMul_mul]
    exact h₁.trans (h₃.trans h₂.symm)

/-- On a generator `q`, the component of `projLine.cocycle g` at `f` is `rowUnit (g.map f) q`. -/
@[simp]
theorem cocycle_component_of (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    (cocycle g).component f (FreeAddCommGroup.of q) = Additive.ofMul (rowUnit (g.map f) q) :=
  cocycleComponent_of g f q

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
`g : C ⥤ CommRingCat.{w}` taking values in absolutely integrally closed rings: the Yoneda product
of the `𝒪(1)` 1-cocycle extension class in `Ext¹(ℤ[g ⋙ ℙ¹], G_m)` with the Kummer extension class
in `Ext¹(G_m, 𝕋)`. -/
noncomputable def firstChernClass (g : C ⥤ CommRingCat.{w})
    [∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} ((g ⋙ projLine) ⋙ AddCommGrpCat.free)
      (g ⋙ CommRingCat.additiveUnits).tateFunctor 2 :=
  (cocycle g).extClass.comp
    ((Ext.mk₀ (eqToHom (Functor.tateShortComplex_X₃ (g ⋙ CommRingCat.additiveUnits)).symm)).comp
      ((Functor.kummerShortComplex_shortExact g).extClass.comp
        (Ext.mk₀ (eqToHom (Functor.tateShortComplex_X₁ (g ⋙ CommRingCat.additiveUnits))))
        (add_zero 1))
      (zero_add 1))
    rfl

/-- Defining equation of `projLine.firstChernClass`. -/
theorem firstChernClass_def (g : C ⥤ CommRingCat.{w})
    [∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    firstChernClass.{t} g =
      (cocycle g).extClass.comp
        ((Ext.mk₀
            (eqToHom (Functor.tateShortComplex_X₃ (g ⋙ CommRingCat.additiveUnits)).symm)).comp
          ((Functor.kummerShortComplex_shortExact g).extClass.comp
            (Ext.mk₀ (eqToHom (Functor.tateShortComplex_X₁ (g ⋙ CommRingCat.additiveUnits))))
            (add_zero 1))
          (zero_add 1))
        rfl := by
  simp [firstChernClass]

/-- Restricting `projLine.firstChernClass g` along a functor `φ : C' ⥤ C` yields
`projLine.firstChernClass (φ ⋙ g)`. -/
theorem mapExactFunctor_firstChernClass_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [hg : ∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    letI : ∀ c, IsAbsolutelyIntegrallyClosed ((φ ⋙ g).obj c) := fun c ↦ hg (φ.obj c)
    (firstChernClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      firstChernClass.{t'} (φ ⋙ g) := by
  let _ : ∀ c, IsAbsolutelyIntegrallyClosed ((φ ⋙ g).obj c) := fun c ↦ hg (φ.obj c)
  let W := (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
  let G := g ⋙ CommRingCat.additiveUnits
  let G' := (φ ⋙ g) ⋙ CommRingCat.additiveUnits
  have hS : W.mapShortComplex.obj G.tateShortComplex = G'.tateShortComplex :=
    Functor.mapShortComplex_whiskeringLeft_tateShortComplex φ G
  have hnat := ((Functor.kummerShortComplex_shortExact g).map_of_exact W).extClass_naturality
    (Functor.kummerShortComplex_shortExact (φ ⋙ g)) (eqToHom hS)
  have hτ₁ : ∀ {S₁ S₂ : ShortComplex (C' ⥤ AddCommGrpCat.{w})} (h : S₁ = S₂),
      (eqToHom h).τ₁ = eqToHom (congrArg ShortComplex.X₁ h) := by rintro S _ rfl; simp
  have hτ₃ : ∀ {S₁ S₂ : ShortComplex (C' ⥤ AddCommGrpCat.{w})} (h : S₁ = S₂),
      (eqToHom h).τ₃ = eqToHom (congrArg ShortComplex.X₃ h) := by rintro S _ rfl; simp
  have h₁ : (Ext.mk₀ (eqToHom hS).τ₁).comp
      (Ext.mk₀ (eqToHom ((Functor.tateShortComplex_X₁ G').trans
        (Functor.tateFunctor_whiskerLeft φ G).symm))) (zero_add 0) =
      Ext.mk₀ (W.map (eqToHom (Functor.tateShortComplex_X₁ G))) := by
    rw [Ext.mk₀_comp_mk₀, hτ₁ hS, eqToHom_trans, eqToHom_map]
  have h₃ : (Ext.mk₀ (W.map (eqToHom (Functor.tateShortComplex_X₃ G).symm))).comp
      (Ext.mk₀ (eqToHom hS).τ₃) (zero_add 0) =
      Ext.mk₀ (eqToHom (Functor.tateShortComplex_X₃ G').symm) := by
    rw [Ext.mk₀_comp_mk₀, hτ₃ hS, eqToHom_map, eqToHom_trans]
  rw [firstChernClass_def, firstChernClass_def, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft,
    cocycle_whiskerLeft, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass]
  refine congrArg ((cocycle (φ ⋙ g)).extClass.comp · rfl) ?_
  rw [← h₁, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1), hnat,
    Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (zero_add 1),
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), h₃]
  -- `G'.tateFunctor` is definitionally `W.obj G.tateFunctor` (`Functor.tateFunctor_whiskerLeft`).
  rfl

end FirstChernClass

section Vanishing

variable {C : Type u} [Category.{v} C]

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
    AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦ Additive.ofMul (u c x)
  refine (cocycle g).mk₀_comp_extClass_eq_zero_of_coboundary
    (Functor.whiskerRight b AddCommGrpCat.free) uHom fun {c d} f ↦ ?_
  refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun x ↦ ?_
  have h₁ : (uHom c ≫ (g ⋙ CommRingCat.additiveUnits).map f).hom (FreeAddCommGroup.of x) =
      Additive.ofMul (Units.map (g.map f).hom (u c x)) :=
    congrArg ((g ⋙ CommRingCat.additiveUnits).map f).hom (FreeAddCommGroup.lift_apply_of _ x)
  have h₂ : ((Functor.whiskerRight b AddCommGrpCat.free).app c ≫ (cocycle g).component f +
      (Y ⋙ AddCommGrpCat.free).map f ≫ uHom d).hom (FreeAddCommGroup.of x) =
      Additive.ofMul (rowUnit (g.map f) (b.app c x)) + Additive.ofMul (u d (Y.map f x)) := by
    refine congrArg₂ (HAdd.hAdd (α := (g ⋙ CommRingCat.additiveUnits).obj d)) ?_ ?_
    · exact (congrArg ((cocycle g).component f).hom (FreeAddCommGroup.map_of_apply x)).trans
        (cocycle_component_of g f _)
    · exact (congrArg (uHom d).hom (FreeAddCommGroup.map_of_apply x)).trans
        (FreeAddCommGroup.lift_apply_of _ _)
  have h₃ : Additive.ofMul (Units.map (g.map f).hom (u c x)) =
      Additive.ofMul (rowUnit (g.map f) (b.app c x)) + Additive.ofMul (u d (Y.map f x)) := by
    rw [hu f x, ofMul_mul]
  exact h₁.trans (h₃.trans h₂.symm)

/-- If a natural transformation `b : Y ⟶ g ⋙ projLine` admits a family of units
`u c x : (g.obj c)ˣ` trivializing `rowUnit` along every morphism `f : c ⟶ d`, then pulling back
`firstChernClass g` along `ℤ[b]` gives zero in `Ext²(ℤ[Y], 𝕋)`. -/
theorem mk₀_comp_firstChernClass_eq_zero_of_mul_rowUnit (g : C ⥤ CommRingCat.{w})
    [∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine) (u : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hu : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom (u c x) = rowUnit (g.map f) (b.app c x) * u d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 := by
  rw [firstChernClass_def, ← Ext.comp_assoc _ _ _ (zero_add 1) rfl (zero_add 2),
    mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit g b u hu, Ext.zero_comp]

/-- The `𝒪(1)` 1-cocycle class pulls back to zero along any map `b : Y ⟶ g ⋙ projLine` landing in
the affine chart (where the first coordinate of `unimodularRow` is a unit). -/
theorem mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_fst (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (cocycle g).extClass (zero_add 1) = 0 := by
  refine mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit g b (fun c x ↦ (hb c x).unit)
    fun {c d} f x ↦ Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (ConcreteCategory.congr_hom (b.naturality f) x).symm
  rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, IsUnit.unit_spec,
    ← hnat]
  exact fst_unimodularRow_map (g.map f) (b.app c x)

/-- The `𝒪(1)` 1-cocycle class pulls back to zero along any map `b : Y ⟶ g ⋙ projLine` landing in
the infinity chart (where the second coordinate of `unimodularRow` is a unit). -/
theorem mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_snd (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (cocycle g).extClass (zero_add 1) = 0 := by
  refine mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit g b (fun c x ↦ (hb c x).unit)
    fun {c d} f x ↦ Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (ConcreteCategory.congr_hom (b.naturality f) x).symm
  rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, IsUnit.unit_spec,
    ← hnat]
  exact snd_unimodularRow_map (g.map f) (b.app c x)

/-- The first Chern class `projLine.firstChernClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` landing in the affine chart (where the first coordinate of `unimodularRow`
is a unit). -/
theorem mk₀_comp_firstChernClass_eq_zero_of_isUnit_fst (g : C ⥤ CommRingCat.{w})
    [∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 := by
  refine mk₀_comp_firstChernClass_eq_zero_of_mul_rowUnit g b (fun c x ↦ (hb c x).unit)
    fun {c d} f x ↦ Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (ConcreteCategory.congr_hom (b.naturality f) x).symm
  rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, IsUnit.unit_spec,
    ← hnat]
  exact fst_unimodularRow_map (g.map f) (b.app c x)

/-- The first Chern class `projLine.firstChernClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` landing in the infinity chart (where the second coordinate of
`unimodularRow` is a unit). -/
theorem mk₀_comp_firstChernClass_eq_zero_of_isUnit_snd (g : C ⥤ CommRingCat.{w})
    [∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 := by
  refine mk₀_comp_firstChernClass_eq_zero_of_mul_rowUnit g b (fun c x ↦ (hb c x).unit)
    fun {c d} f x ↦ Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (ConcreteCategory.congr_hom (b.naturality f) x).symm
  rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, IsUnit.unit_spec,
    ← hnat]
  exact snd_unimodularRow_map (g.map f) (b.app c x)

end Vanishing

end TauCeti.projLine
