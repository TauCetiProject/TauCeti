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
any functor `φ : C' ⥤ C`, coboundary trivialization of the `𝒪(1)` extension class by a family of
units multiplying with `rowUnit`, and vanishing of both `(projLine.cocycle g).extClass` and
`projLine.firstChernClass g` when pulled back into either standard chart of `ℙ¹` (where the first
or second coordinate of `unimodularRow` is a unit).

## Main definitions and results

* `TauCeti.projLine.cocycle`: the 1-cocycle of `𝒪(1)` from `ℤ[g ⋙ ℙ¹]` to `g ⋙ G_m`, with
  `cocycle_component_of` and `cocycle_whiskerLeft`.
* `TauCeti.projLine.firstChernClass`: the degree-2 first Chern class `η ∈ Ext²(ℤ[g ⋙ ℙ¹], 𝕋)`,
  with `firstChernClass_def` and `mapExactFunctor_firstChernClass_whiskeringLeft`.
* `TauCeti.projLine.mk₀_comp_cocycle_extClass_eq_zero_of_mul_rowUnit`: trivialization of the
  `𝒪(1)` extension class along any map `b : Y ⟶ g ⋙ ℙ¹` whose `rowUnit` is a coboundary.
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

/-- The 1-cocycle of `𝒪(1)` along `g : C ⥤ CommRingCat.{w}`: on a morphism `f : c ⟶ d`, it sends a
generator `q : projLine.obj (g.obj c)` to its row-transition unit `rowUnit (g.map f) q` written
additively. -/
noncomputable def cocycle (g : C ⥤ CommRingCat.{w}) :
    FunctorCocycle ((g ⋙ projLine) ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) where
  component f := AddCommGrpCat.ofHom <|
    FreeAddCommGroup.lift fun q ↦ Additive.ofMul (rowUnit (g.map f) q)
  cocycle_comp {c d e} f h := by
    let α₁ : ((g ⋙ projLine) ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj d :=
      AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun q ↦ Additive.ofMul (rowUnit (g.map f) q)
    let α₂ : ((g ⋙ projLine) ⋙ AddCommGrpCat.free).obj d ⟶ (g ⋙ CommRingCat.additiveUnits).obj e :=
      AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun q ↦ Additive.ofMul (rowUnit (g.map h) q)
    let α₁₂ : ((g ⋙ projLine) ⋙ AddCommGrpCat.free).obj c ⟶
        (g ⋙ CommRingCat.additiveUnits).obj e :=
      AddCommGrpCat.ofHom <|
        FreeAddCommGroup.lift fun q ↦ Additive.ofMul (rowUnit (g.map (f ≫ h)) q)
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun q ↦ ?_
    have h₁ : α₁₂.hom (FreeAddCommGroup.of q) = Additive.ofMul (rowUnit (g.map (f ≫ h)) q) :=
      FreeAddCommGroup.lift_apply_of _ q
    have h₂ : (α₁ ≫ (g ⋙ CommRingCat.additiveUnits).map h +
        ((g ⋙ projLine) ⋙ AddCommGrpCat.free).map f ≫ α₂).hom (FreeAddCommGroup.of q) =
      Additive.ofMul (Units.map (g.map h).hom (rowUnit (g.map f) q)) +
        Additive.ofMul (rowUnit (g.map h) (projLine.map (g.map f) q)) := by
      refine congrArg₂ (HAdd.hAdd (α := (g ⋙ CommRingCat.additiveUnits).obj e)) ?_ ?_
      · exact congrArg ((g ⋙ CommRingCat.additiveUnits).map h).hom
          (FreeAddCommGroup.lift_apply_of _ q)
      · exact (congrArg α₂.hom (FreeAddCommGroup.map_of_apply q)).trans
          (FreeAddCommGroup.lift_apply_of _ _)
    have h₃ : Additive.ofMul (rowUnit (g.map (f ≫ h)) q) =
        Additive.ofMul (Units.map (g.map h).hom (rowUnit (g.map f) q)) +
          Additive.ofMul (rowUnit (g.map h) (projLine.map (g.map f) q)) := by
      rw [g.map_comp, rowUnit_comp, ofMul_mul]
    exact h₁.trans (h₃.trans h₂.symm)

/-- On a generator `q`, the component of `projLine.cocycle g` at `f` is `rowUnit (g.map f) q`. -/
theorem cocycle_component_of (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    (cocycle g).component f (FreeAddCommGroup.of q) = Additive.ofMul (rowUnit (g.map f) q) :=
  FreeAddCommGroup.lift_apply_of _ q

/-- Whiskering `projLine.cocycle g` on the left by `φ : C' ⥤ C` gives `projLine.cocycle (φ ⋙ g)`. -/
@[simp]
theorem cocycle_whiskerLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w}) :
    (cocycle g).whiskerLeft φ = cocycle (φ ⋙ g) := by
  refine FunctorCocycle.ext ?_
  funext c d f
  apply AddCommGrpCat.hom_ext
  apply FreeAddCommGroup.lift.symm.injective
  funext q
  simp only [FunctorCocycle.whiskerLeft_component]
  rfl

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
  have hX₁ : W.obj G.tateShortComplex.X₁ = G'.tateShortComplex.X₁ := by
    simp only [W, G, G', Functor.whiskeringLeft_obj_obj, Functor.tateShortComplex_X₁]; rfl
  have hX₂ : W.obj G.tateShortComplex.X₂ = G'.tateShortComplex.X₂ := by
    simp only [W, G, G', Functor.whiskeringLeft_obj_obj, Functor.tateShortComplex_X₂]; rfl
  have hX₃ : W.obj G.tateShortComplex.X₃ = G'.tateShortComplex.X₃ := by
    simp only [W, G, G', Functor.whiskeringLeft_obj_obj, Functor.tateShortComplex_X₃]; rfl
  have hcomm₁₂ :
      eqToHom hX₁ ≫ G'.tateShortComplex.f = W.map G.tateShortComplex.f ≫ eqToHom hX₂ := by
    refine NatTrans.ext <| funext fun c ↦ ?_
    simp only [W, G, G', Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.comp_app,
      eqToHom_app, Functor.tateShortComplex_f_app, eqToHom_trans_assoc]
    exact congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
  have hcomm₂₃ :
      eqToHom hX₂ ≫ G'.tateShortComplex.g = W.map G.tateShortComplex.g ≫ eqToHom hX₃ := by
    have heval : G'.evalOneNatTrans = W.map G.evalOneNatTrans := NatTrans.ext <| funext fun c ↦ by
      simp only [W, G, G', Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
        Functor.evalOneNatTrans_app]; rfl
    rw [Functor.tateShortComplex_g, Functor.tateShortComplex_g, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map, eqToHom_trans_assoc, Category.assoc, Category.assoc, eqToHom_trans,
      heval]; rfl
  have hnat := ((Functor.kummerShortComplex_shortExact g).map_of_exact W).extClass_naturality
    (Functor.kummerShortComplex_shortExact (φ ⋙ g))
    ⟨eqToHom hX₁, eqToHom hX₂, eqToHom hX₃, hcomm₁₂, hcomm₂₃⟩
  have h₁ : (Ext.mk₀ (eqToHom hX₁)).comp
      (Ext.mk₀ (eqToHom ((Functor.tateShortComplex_X₁ G').trans rfl :
        G'.tateShortComplex.X₁ = W.obj G.tateFunctor))) (zero_add 0) =
      Ext.mk₀ (W.map (eqToHom (Functor.tateShortComplex_X₁ G))) := by
    rw [Ext.mk₀_comp_mk₀, eqToHom_trans, ← eqToHom_map]
  have h₃ : (Ext.mk₀ (W.map (eqToHom (Functor.tateShortComplex_X₃ G).symm))).comp
      (Ext.mk₀ (eqToHom hX₃)) (zero_add 0) =
      Ext.mk₀ (eqToHom (Functor.tateShortComplex_X₃ G').symm) := by
    rw [Ext.mk₀_comp_mk₀, eqToHom_map, eqToHom_trans]
  rw [firstChernClass_def, firstChernClass_def, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft,
    cocycle_whiskerLeft, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass]
  refine congrArg ((cocycle (φ ⋙ g)).extClass.comp · rfl) ?_
  rw [← h₁, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1), hnat,
    Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (zero_add 1),
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), h₃]; rfl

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
  let D := cocycle g
  let α := Functor.whiskerRight b AddCommGrpCat.free
  let uHom (c : C) : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c :=
    AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦ Additive.ofMul (u c x)
  have huHom : ∀ {c d : C} (f : c ⟶ d),
      uHom c ≫ (g ⋙ CommRingCat.additiveUnits).map f =
        α.app c ≫ D.component f + (Y ⋙ AddCommGrpCat.free).map f ≫ uHom d := by
    intro c d f
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun x ↦ ?_
    have h₁ : (uHom c ≫ (g ⋙ CommRingCat.additiveUnits).map f).hom (FreeAddCommGroup.of x) =
        Additive.ofMul (Units.map (g.map f).hom (u c x)) :=
      congrArg ((g ⋙ CommRingCat.additiveUnits).map f).hom (FreeAddCommGroup.lift_apply_of _ x)
    have h₂ : (α.app c ≫ D.component f + (Y ⋙ AddCommGrpCat.free).map f ≫ uHom d).hom
        (FreeAddCommGroup.of x) =
        Additive.ofMul (rowUnit (g.map f) (b.app c x)) + Additive.ofMul (u d (Y.map f x)) := by
      refine congrArg₂ (HAdd.hAdd (α := (g ⋙ CommRingCat.additiveUnits).obj d)) ?_ ?_
      · exact (congrArg (D.component f).hom (FreeAddCommGroup.map_of_apply x)).trans
          (FreeAddCommGroup.lift_apply_of _ _)
      · exact (congrArg (uHom d).hom (FreeAddCommGroup.map_of_apply x)).trans
          (FreeAddCommGroup.lift_apply_of _ _)
    have h₃ : Additive.ofMul (Units.map (g.map f).hom (u c x)) =
        Additive.ofMul (rowUnit (g.map f) (b.app c x)) + Additive.ofMul (u d (Y.map f x)) := by
      rw [hu f x, ofMul_mul]
    exact h₁.trans (h₃.trans h₂.symm)
  let s : Y ⋙ AddCommGrpCat.free ⟶ D.extensionFunctor :=
    { app c := -uHom c ≫ D.extensionInl.app c + α.app c ≫ D.extensionInr c
      naturality c d f := by
        rw [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc,
          ← D.extensionInl.naturality, D.extensionInr_comp_map, Preadditive.comp_add,
          Preadditive.comp_add, Preadditive.comp_neg, ← α.naturality_assoc,
          ← Category.assoc (uHom c), huHom f, Preadditive.add_comp, Category.assoc,
          Category.assoc]
        abel }
  have hs : s ≫ D.extension.g = Functor.whiskerRight b AddCommGrpCat.free := by
    refine NatTrans.ext <| funext fun c ↦ ?_
    have hinl : D.extensionInl.app c ≫ D.extensionSnd.app c = 0 :=
      NatTrans.congr_app D.extensionInl_comp_extensionSnd c
    simp only [NatTrans.comp_app, s, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
      hinl, D.extensionInr_comp_extensionSnd, comp_zero, neg_zero, zero_add, Category.comp_id]; rfl
  rw [← hs, ← Ext.mk₀_comp_mk₀, FunctorCocycle.extClass_def,
    Ext.comp_assoc (Ext.mk₀ s) (Ext.mk₀ D.extension.g) D.shortExact_extension.extClass
      (zero_add 0) (zero_add 1) (zero_add 1),
    D.shortExact_extension.comp_extClass, Ext.comp_zero]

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
  rw [firstChernClass_def, ← Ext.comp_assoc _ _ _ (zero_add 1) rfl (zero_add 2),
    mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_fst g b hb, Ext.zero_comp]

/-- The first Chern class `projLine.firstChernClass g` pulls back to zero along any map
`b : Y ⟶ g ⋙ projLine` landing in the infinity chart (where the second coordinate of
`unimodularRow` is a unit). -/
theorem mk₀_comp_firstChernClass_eq_zero_of_isUnit_snd (g : C ⥤ CommRingCat.{w})
    [∀ c, IsAbsolutelyIntegrallyClosed (g.obj c)] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hb : ∀ (c : C) (x : Y.obj c), IsUnit (unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free)).comp
      (firstChernClass.{t} g) (zero_add 2) = 0 := by
  rw [firstChernClass_def, ← Ext.comp_assoc _ _ _ (zero_add 1) rfl (zero_add 2),
    mk₀_comp_cocycle_extClass_eq_zero_of_isUnit_snd g b hb, Ext.zero_comp]

end Vanishing

end TauCeti.projLine
