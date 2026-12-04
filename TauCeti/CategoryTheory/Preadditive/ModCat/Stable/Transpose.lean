/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Comma
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Stable

/-!
# Auslander–Bridger transpose duality over a preadditive category

For a preadditive category `C`, let `underline{mod C}` be the category `ModCat.StableFP C` of
finitely presented left `C`-modules modulo maps factoring through finitely generated projectives.
Every object is the cokernel of a presentation `f : P₁ ⟶ P₀` in `proj C`, and the
Auslander–Bridger transpose of `coker f` is the cokernel of the dual presentation
`f^∨ : P₀^∨ ⟶ P₁^∨` in `proj Cᵒᵖ`. This file shows that transposition is an equivalence
`(underline{mod C})ᵒᵖ ≌ underline{mod Cᵒᵖ}`, with no smallness, additivity or coherence
hypothesis on `C`. The transpose is the first argument of `Tor₁` in the Auslander–Bridger formula
`stable Hom(X, N) ≅ Tor₁(Tr X, N)`.

## Main definitions

* `TauCeti.ModCat.presentationCokernel`: the cokernel of a presentation, as a finitely presented
  module.
* `TauCeti.ModCat.StableFP.ofPresentationFunctor`: its class in `underline{mod C}`.
* `TauCeti.ModCat.projDualArrow`: the dual of a presentation, in `proj Cᵒᵖ`.
* `TauCeti.ModCat.stableTransposeEquivalence`: the transpose duality
  `(underline{mod C})ᵒᵖ ≌ underline{mod Cᵒᵖ}`.

## Main results

* `TauCeti.ModCat.StableFP.ofPresentationFunctor_map_eq_zero_iff`: a morphism of presentations
  `a : f ⟶ g` vanishes stably exactly when `f ≫ a.right = f ≫ s ≫ g` for some `s`.
* `TauCeti.ModCat.ofPresentationFunctorOpCompStableTransposeIso`: the transpose duality takes
  the class of `coker f` to the class of `coker f^∨`, naturally in the presentation `f`.
* `TauCeti.ModCat.exists_stableTransposeEquivalence`: the transpose duality as one equivalence
  with these values.

## Implementation notes

Presentations are the objects of `Arrow (proj C).FullSubcategory`, and
`StableFP.ofPresentationFunctor` is full and essentially surjective. The condition
`∃ s, f ≫ a.right = f ≫ s ≫ g` describing its kernel is self-dual, so dualizing presentations
preserves and reflects it. Hence `underline{mod C}ᵒᵖ` and `underline{mod Cᵒᵖ}` are both the
quotient of `(Arrow (proj C).FullSubcategory)ᵒᵖ` by the same ideal
(`MorphismIdeal.isEquivalence_lift`), and no choice of presentations is needed.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Chapter 2, §1, (2.5) and Proposition (2.6), pp. 51–52, for the transpose functor on the stable
  category of finitely generated modules over a noetherian ring and `Tr ∘ Tr ≅ 𝟭`.
-/

public section

open CategoryTheory Limits Opposite

noncomputable section

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The commuting square of a morphism of presentations, read in `ModCat C`. -/
private theorem arrow_w_hom {f g : Arrow (proj C).FullSubcategory} (a : f ⟶ g) :
    a.left.hom ≫ g.hom.hom = f.hom.hom ≫ a.right.hom :=
  congrArg InducedCategory.Hom.hom (Arrow.w a)

/-- The cokernel of a morphism between finitely generated projectives is finitely presented. -/
theorem isFinitelyPresentedFunctor_cokernel {P₁ P₀ : (proj C).FullSubcategory}
    (f : P₁ ⟶ P₀) : IsFinitelyPresentedFunctor (cokernel f.hom).obj := by
  have h := congrArg ObjectProperty.FullSubcategory.obj
    (StableFP.ofFinitelyPresented_obj_ofCokernel_as f.hom (isFinitelyGeneratedFunctor_of_proj P₁)
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 P₀.property).2)
  exact h ▸ (StableFP.ofPresentation f).as.property

variable (C) in
/-- The cokernel of a presentation by finitely generated projectives, as a finitely presented
module, functorially in the presentation. -/
@[expose, simps]
def presentationCokernel :
    Arrow (proj C).FullSubcategory ⥤ (isFinitelyPresentedFunctor C).FullSubcategory where
  obj f := ⟨(cokernel f.hom.hom).obj, isFinitelyPresentedFunctor_cokernel f.hom⟩
  map {f g} a := ObjectProperty.homMk (cokernel.map f.hom.hom g.hom.hom a.left.hom a.right.hom
    (congrArg InducedCategory.Hom.hom (Arrow.w a))).hom
  map_id f := by
    have h : cokernel.map f.hom.hom f.hom.hom (Arrow.Hom.left (𝟙 f)).hom
        (Arrow.Hom.right (𝟙 f)).hom (arrow_w_hom (𝟙 f)) = 𝟙 (cokernel f.hom.hom) := by
      refine coequalizer.hom_ext ?_
      simp
    exact ObjectProperty.hom_ext _
      (congrArg (fun φ : cokernel f.hom.hom ⟶ cokernel f.hom.hom ↦ φ.hom) h)
  map_comp {f g k} a b := by
    have h : cokernel.map f.hom.hom k.hom.hom (Arrow.Hom.left (a ≫ b)).hom
        (Arrow.Hom.right (a ≫ b)).hom (arrow_w_hom (a ≫ b)) =
          cokernel.map f.hom.hom g.hom.hom a.left.hom a.right.hom (arrow_w_hom a) ≫
            cokernel.map g.hom.hom k.hom.hom b.left.hom b.right.hom (arrow_w_hom b) := by
      refine coequalizer.hom_ext ?_
      simp
    exact ObjectProperty.hom_ext _
      (congrArg (fun φ : cokernel f.hom.hom ⟶ cokernel k.hom.hom ↦ φ.hom) h)

instance : (presentationCokernel C).Additive where
  map_add {f g} {a b} := by
    have h : cokernel.map f.hom.hom g.hom.hom (Arrow.Hom.left (a + b)).hom
        (Arrow.Hom.right (a + b)).hom (arrow_w_hom (a + b)) =
          cokernel.map f.hom.hom g.hom.hom a.left.hom a.right.hom (arrow_w_hom a) +
            cokernel.map f.hom.hom g.hom.hom b.left.hom b.right.hom (arrow_w_hom b) := by
      refine coequalizer.hom_ext ?_
      simp only [cokernel.π_desc, Preadditive.comp_add, Arrow.Hom.add_right]
      -- The sum of two morphisms of a full subcategory has the sum of their underlying maps.
      exact Preadditive.add_comp _ _ _ _ _ _
    exact ObjectProperty.hom_ext _
      (congrArg (fun φ : cokernel f.hom.hom ⟶ cokernel g.hom.hom ↦ φ.hom) h)

namespace StableFP

variable (C) in
/-- The class in the finite stable category `underline{mod C}` of the cokernel of a
presentation by finitely generated projectives. -/
@[expose]
def ofPresentationFunctor : Arrow (proj C).FullSubcategory ⥤ StableFP C :=
  presentationCokernel C ⋙ stableFPFunctor C

/-- The class of a morphism of presentations is the class of the induced map of cokernels. -/
theorem ofPresentationFunctor_map {f g : Arrow (proj C).FullSubcategory} (a : f ⟶ g) :
    (ofPresentationFunctor C).map a = (stableFPFunctor C).map ((presentationCokernel C).map a) :=
  rfl

instance : (ofPresentationFunctor C).Additive := by
  unfold ofPresentationFunctor
  infer_instance

/-- The functor `ofPresentationFunctor` takes a presentation to the class of its cokernel. -/
theorem ofPresentationFunctor_obj (f : Arrow (proj C).FullSubcategory) :
    (ofPresentationFunctor C).obj f = ofPresentation f.hom := by
  rw [← (projInMod C).factorIdeal.quotientFunctor_obj_as (ofPresentation f.hom)]
  exact congrArg (stableFPFunctor C).obj (ObjectProperty.FullSubcategory.ext
    (congrArg ObjectProperty.FullSubcategory.obj (ofFinitelyPresented_obj_ofCokernel_as f.hom.hom
      (isFinitelyGeneratedFunctor_of_proj f.left)
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 f.right.property).2)).symm)

/-- Every stable map between cokernels of presentations is induced by a morphism of
presentations. -/
instance : (ofPresentationFunctor C).Full where
  map_surjective {f g} φ := by
    obtain ⟨m, rfl⟩ := (stableFPFunctor C).map_surjective φ
    let m' : cokernel f.hom.hom ⟶ cokernel g.hom.hom := ObjectProperty.homMk m.hom
    let a₀ := Projective.factorThru (cokernel.π f.hom.hom ≫ m') (cokernel.π g.hom.hom)
    have h₀ : (f.hom.hom ≫ a₀) ≫ cokernel.π g.hom.hom = 0 := by
      simp [a₀]
    let a₁ := (ShortComplex.exact_cokernel g.hom.hom).liftFromProjective _ h₀
    have h₁ : a₁ ≫ g.hom.hom = f.hom.hom ≫ a₀ :=
      (ShortComplex.exact_cokernel g.hom.hom).liftFromProjective_comp _ h₀
    refine ⟨Arrow.homMk (ObjectProperty.homMk a₁) (ObjectProperty.homMk a₀)
      (ObjectProperty.hom_ext _ h₁), ?_⟩
    have h : cokernel.map f.hom.hom g.hom.hom a₁ a₀ h₁ = m' := by
      refine coequalizer.hom_ext ?_
      simp [a₀]
    exact congrArg (stableFPFunctor C).map (ObjectProperty.hom_ext _
      (congrArg (fun φ : cokernel f.hom.hom ⟶ cokernel g.hom.hom ↦ φ.hom) h))

instance : (ofPresentationFunctor C).EssSurj where
  mem_essImage X := by
    obtain ⟨P₁, P₀, f, ⟨e⟩⟩ := exists_iso_ofPresentation X
    exact ⟨Arrow.mk f, ⟨eqToIso (ofPresentationFunctor_obj (Arrow.mk f)) ≪≫ e⟩⟩

/-- A morphism `a : f ⟶ g` of presentations vanishes in the finite stable category exactly when
`f ≫ a.right` factors as `f ≫ s ≫ g`, that is, when `a` is homotopic to a morphism whose right
component kills `f`. -/
theorem ofPresentationFunctor_map_eq_zero_iff {f g : Arrow (proj C).FullSubcategory}
    (a : f ⟶ g) :
    (ofPresentationFunctor C).map a = 0 ↔
      ∃ s : f.right ⟶ g.left, f.hom ≫ s ≫ g.hom = f.hom ≫ a.right := by
  have hg := ShortComplex.exact_cokernel g.hom.hom
  let m := cokernel.map f.hom.hom g.hom.hom a.left.hom a.right.hom (arrow_w_hom a)
  -- `ofPresentationFunctor` is by definition the composite of the two functors.
  have key : (ofPresentationFunctor C).map a = 0 ↔
      (stableFPFunctor C).map ((presentationCokernel C).map a) = 0 :=
    Iff.rfl
  rw [key, stableFPFunctor_map_eq_zero_iff, ObjectProperty.factorsThrough_iff]
  constructor
  · -- A factorization through a projective factors through the projective cover `P₀' ↠ coker g`.
    rintro ⟨Q, hQ, i, p, hip⟩
    rw [projInMod_iff] at hQ
    let ψ := Projective.factorThru (ObjectProperty.homMk p.hom :
      (ofFinitelyPresented C).obj Q ⟶ cokernel g.hom.hom) (cokernel.π g.hom.hom)
    let t := cokernel.π f.hom.hom ≫
      (ObjectProperty.homMk i.hom : cokernel f.hom.hom ⟶ (ofFinitelyPresented C).obj Q) ≫ ψ
    have hm : m = (ObjectProperty.homMk i.hom :
        cokernel f.hom.hom ⟶ (ofFinitelyPresented C).obj Q) ≫ ObjectProperty.homMk p.hom :=
      ObjectProperty.hom_ext _ (congrArg
        (fun φ : (presentationCokernel C).obj f ⟶ (presentationCokernel C).obj g ↦ φ.hom) hip)
    have ht : (a.right.hom - t) ≫ cokernel.π g.hom.hom = 0 := by
      have : a.right.hom ≫ cokernel.π g.hom.hom = cokernel.π f.hom.hom ≫ m := by simp [m]
      simp [t, ψ, this, hm]
    have hl : hg.liftFromProjective _ ht ≫ g.hom.hom = a.right.hom - t :=
      hg.liftFromProjective_comp _ ht
    refine ⟨ObjectProperty.homMk (hg.liftFromProjective _ ht), ObjectProperty.hom_ext _ ?_⟩
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    simp [hl, Preadditive.comp_sub, t]
  · -- Conversely `a.right - s ≫ g` kills `f`, so the map of cokernels factors through `P₀'`.
    rintro ⟨s, hs⟩
    have hs' : f.hom.hom ≫ (a.right.hom - s.hom ≫ g.hom.hom) = 0 := by
      have := congrArg InducedCategory.Hom.hom hs
      simp only [ObjectProperty.FullSubcategory.comp_hom] at this
      simp [Preadditive.comp_sub, this]
    let ψ := cokernel.desc f.hom.hom _ hs'
    let Q : (isFinitelyPresentedFunctor C).FullSubcategory := ⟨g.right.obj.obj,
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 g.right.property).2⟩
    refine ⟨Q, (projInMod_iff C Q).2 (inferInstanceAs (Projective g.right.obj)),
      ObjectProperty.homMk ψ.hom, ObjectProperty.homMk (cokernel.π g.hom.hom).hom, ?_⟩
    have h : m = ψ ≫ cokernel.π g.hom.hom := by
      refine coequalizer.hom_ext ?_
      simp [m, ψ, Preadditive.sub_comp]
    exact ObjectProperty.hom_ext _
      (congrArg (fun φ : cokernel f.hom.hom ⟶ cokernel g.hom.hom ↦ φ.hom) h)

end StableFP

open StableFP

variable (C) in
/-- Dualizing presentations: a presentation `P₁ ⟶ P₀` in `proj C` goes to the dual presentation
`P₀^∨ ⟶ P₁^∨` in `proj Cᵒᵖ`, contravariantly in the presentation. -/
@[expose, simps]
def projDualArrow :
    (Arrow (proj C).FullSubcategory)ᵒᵖ ⥤ Arrow (proj Cᵒᵖ).FullSubcategory where
  obj f :=
    { left := (projDualFunctor C).obj (op f.unop.right)
      right := (projDualFunctor C).obj (op f.unop.left)
      hom := (projDualFunctor C).map f.unop.hom.op }
  map a :=
    { left := (projDualFunctor C).map a.unop.right.op
      right := (projDualFunctor C).map a.unop.left.op
      w := by simp only [Functor.id_map, ← Functor.map_comp, ← op_comp, Arrow.w] }

instance : (projDualArrow C).Additive where
  -- After `simp` both sides are the same sum of components; the closing `rfl` identifies the
  -- addition of `Arrow` morphisms componentwise with that of the full subcategory.
  map_add {f g a b} := Arrow.hom_ext _ _ (by simp; rfl) (by simp; rfl)

instance : (projDualArrow C).Faithful where
  map_injective {f g a b} h := by
    have hl : (projDualFunctor C).map a.unop.right.op = (projDualFunctor C).map b.unop.right.op :=
      congrArg Arrow.Hom.left h
    have hr : (projDualFunctor C).map a.unop.left.op = (projDualFunctor C).map b.unop.left.op :=
      congrArg Arrow.Hom.right h
    exact Quiver.Hom.unop_inj (Arrow.hom_ext _ _
      (Quiver.Hom.op_inj ((projDualFunctor C).map_injective hr))
      (Quiver.Hom.op_inj ((projDualFunctor C).map_injective hl)))

instance : (projDualArrow C).Full where
  map_surjective {f g} b := by
    let δ := projDualFunctor C
    let u := δ.preimage b.left
    let w := δ.preimage b.right
    have hu : δ.map u = b.left := Functor.map_preimage _ _
    have hw : δ.map w = b.right := Functor.map_preimage _ _
    refine ⟨(Arrow.homMk w.unop u.unop ?_).op, Arrow.hom_ext _ _ hu hw⟩
    apply Quiver.Hom.op_inj
    apply δ.map_injective
    simp only [op_comp, Functor.map_comp, Quiver.Hom.op_unop, hu, hw]
    exact (Arrow.w b).symm

instance : (projDualArrow C).EssSurj where
  mem_essImage g := by
    let δ := projDualFunctor C
    let e₁ := δ.objObjPreimageIso g.left
    let e₀ := δ.objObjPreimageIso g.right
    let h := δ.preimage (e₁.hom ≫ g.hom ≫ e₀.inv)
    have hh : (projDualFunctor C).map h = e₁.hom ≫ g.hom ≫ e₀.inv := Functor.map_preimage _ _
    refine ⟨op (Arrow.mk h.unop), ⟨Arrow.isoMk e₁ e₀ ?_⟩⟩
    -- The dual of `Arrow.mk h.unop` is `δ.map h` up to `op_unop`, which `rw` cannot reach
    -- inside the dependent type of the composite.
    change e₁.hom ≫ g.hom = (projDualFunctor C).map h ≫ e₀.hom
    simp [hh]

/-- A morphism of presentations vanishes in the finite stable category exactly when its dual
does. -/
theorem ofPresentationFunctor_map_projDualArrow_map_eq_zero_iff
    {f g : (Arrow (proj C).FullSubcategory)ᵒᵖ} (a : f ⟶ g) :
    (ofPresentationFunctor Cᵒᵖ).map ((projDualArrow C).map a) = 0 ↔
      (ofPresentationFunctor C).map a.unop = 0 := by
  let δ := projDualFunctor C
  have hw : a.unop.left ≫ f.unop.hom = g.unop.hom ≫ a.unop.right := Arrow.w a.unop
  rw [ofPresentationFunctor_map_eq_zero_iff, ofPresentationFunctor_map_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(δ.preimage s).unop, ?_⟩
    have hs' : δ.map (δ.preimage s) = s := Functor.map_preimage _ _
    apply Quiver.Hom.op_inj
    apply δ.map_injective
    simp only [op_comp, Functor.map_comp, Quiver.Hom.op_unop, hs', ← hw]
    exact hs
  · rintro ⟨s, hs⟩
    refine ⟨(projDualFunctor C).map s.op, ?_⟩
    have h : (projDualFunctor C).map f.unop.hom.op ≫ (projDualFunctor C).map s.op ≫
        (projDualFunctor C).map g.unop.hom.op =
          (projDualFunctor C).map f.unop.hom.op ≫ (projDualFunctor C).map a.unop.left.op := by
      simp only [← Functor.map_comp, ← op_comp, Category.assoc, hs, hw]
    exact h

/-- The cokernel of the dual presentation and the cokernel of the presentation have the same
stably vanishing morphisms of presentations. -/
private theorem kerIdeal_projDualArrow_comp_ofPresentationFunctor :
    (projDualArrow C ⋙ ofPresentationFunctor Cᵒᵖ).kerIdeal =
      (ofPresentationFunctor C).op.kerIdeal := by
  ext f g a
  rw [Functor.mem_kerIdeal_hom, Functor.mem_kerIdeal_hom, Functor.comp_map,
    ofPresentationFunctor_map_projDualArrow_map_eq_zero_iff, Functor.op_map]
  exact ⟨fun h ↦ by rw [h, op_zero], fun h ↦ by rw [← unop_zero, ← h, Quiver.Hom.unop_op]⟩

variable (C) in
/-- **Auslander–Bridger transpose duality**: the anti-equivalence between finitely presented
left modules over `C` and over `Cᵒᵖ`, modulo maps through finitely generated projectives. It
takes the class of the cokernel of a presentation to the class of the cokernel of the dual
presentation (`ofPresentationFunctorOpCompStableTransposeIso`). -/
def stableTransposeEquivalence : (StableFP C)ᵒᵖ ≌ StableFP Cᵒᵖ :=
  let L := (ofPresentationFunctor C).op.kerIdeal
  have h := kerIdeal_projDualArrow_comp_ofPresentationFunctor (C := C)
  have := MorphismIdeal.isEquivalence_lift L (ofPresentationFunctor C).op le_rfl le_rfl
  have := MorphismIdeal.isEquivalence_lift L _ h.ge h.le
  (L.lift _ le_rfl).asEquivalence.symm.trans (L.lift _ h.ge).asEquivalence

variable (C) in
/-- The transpose duality takes the class of the cokernel of a presentation to the class of the
cokernel of the dual presentation, naturally in the presentation. -/
def ofPresentationFunctorOpCompStableTransposeIso :
    (ofPresentationFunctor C).op ⋙ (stableTransposeEquivalence C).functor ≅
      projDualArrow C ⋙ ofPresentationFunctor Cᵒᵖ := by
  let L := (ofPresentationFunctor C).op.kerIdeal
  have h := kerIdeal_projDualArrow_comp_ofPresentationFunctor (C := C)
  have := MorphismIdeal.isEquivalence_lift L (ofPresentationFunctor C).op le_rfl le_rfl
  have := MorphismIdeal.isEquivalence_lift L _ h.ge h.le
  let E₁ := (L.lift _ le_rfl).asEquivalence
  let E₂ := (L.lift (projDualArrow C ⋙ ofPresentationFunctor Cᵒᵖ) h.ge).asEquivalence
  -- Unfold the transpose duality into the two lifts from the quotient by the common kernel.
  change (ofPresentationFunctor C).op ⋙ E₁.inverse ⋙ E₂.functor ≅ _
  exact Functor.isoWhiskerRight (Quotient.lift.isLift _ _
      fun _ _ _ _ h' ↦ L.map_eq_of_rel _ le_rfl h').symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L.quotientFunctor
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E₁.unitIso.symm E₂.functor ≪≫
        Functor.leftUnitor _) ≪≫
    Quotient.lift.isLift _ _ fun _ _ _ _ h' ↦ L.map_eq_of_rel _ h.ge h'

/-- The transpose duality takes the class of `coker f` to the class of `coker f^∨`, where
`f^∨ = (projDual C).functor.map f.op` is the dual presentation. -/
def stableTransposeEquivalenceObjOfPresentationIso {P₁ P₀ : (proj C).FullSubcategory}
    (f : P₁ ⟶ P₀) :
    (stableTransposeEquivalence C).functor.obj (op (ofPresentation f)) ≅
      ofPresentation ((projDual C).functor.map f.op) :=
  have h : (ofPresentationFunctor C).obj (Arrow.mk f) = ofPresentation f :=
    ofPresentationFunctor_obj _
  eqToIso (by rw [Functor.comp_obj, Functor.op_obj, unop_op, h]) ≪≫
    (ofPresentationFunctorOpCompStableTransposeIso C).app (op (Arrow.mk f)) ≪≫
      eqToIso (by rw [Functor.comp_obj, ofPresentationFunctor_obj, projDual_functor]; rfl)

variable (C) in
/-- **Auslander–Bridger transpose duality**: one equivalence
`(underline{mod C})ᵒᵖ ≌ underline{mod Cᵒᵖ}` sending the class of every presented cokernel to the
class of the cokernel of its dual presentation. -/
theorem exists_stableTransposeEquivalence :
    ∃ E : (StableFP C)ᵒᵖ ≌ StableFP Cᵒᵖ,
      ∀ {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀),
        Nonempty (E.functor.obj (op (ofPresentation f)) ≅
          ofPresentation ((projDual C).functor.map f.op)) :=
  ⟨stableTransposeEquivalence C, fun f ↦ ⟨stableTransposeEquivalenceObjOfPresentationIso f⟩⟩

end TauCeti.ModCat
