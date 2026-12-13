/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Transpose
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

* `TauCeti.ModCat.stableTransposeEquivalence`: the transpose duality
  `(underline{mod C})ᵒᵖ ≌ underline{mod Cᵒᵖ}`.
* `TauCeti.ModCat.ofPresentationFunctorOpCompStableTransposeIso`: the transpose duality takes
  the class of `coker f` to the class of `coker f^∨`, naturally in the presentation `f`.
* `TauCeti.ModCat.transposeProjectiveStableMap`: the transpose `Tr u : Tr f ⟶ Tr g` of a stable
  map `u : coker g ⟶ coker f`, in the projective stable category of all right modules. When `u`
  is the class of a morphism of presentations, `Tr u` is the class of the induced map of
  transposes (`TauCeti.ModCat.transposeProjectiveStableMap_ofPresentationFunctor_map`).

## Main results

* `TauCeti.ModCat.ofPresentationFunctor_map_projDualArrow_map_eq_zero_iff`: a morphism of
  presentations vanishes stably exactly when its dual does.
* `TauCeti.ModCat.exists_stableTransposeEquivalence`: the transpose duality as one equivalence
  with these values.

## Implementation notes

Presentations are the objects of `Arrow (proj C).FullSubcategory`, and
`StableFP.ofPresentationFunctor` is full and essentially surjective. The condition
`∃ s, f ≫ a.right = f ≫ s ≫ g` describing its kernel
(`StableFP.ofPresentationFunctor_map_eq_zero_iff`) is self-dual, so dualizing presentations by
the equivalence `projDualArrow` preserves and reflects it. Hence `underline{mod C}ᵒᵖ` and
`underline{mod Cᵒᵖ}` are both the quotient of `(Arrow (proj C).FullSubcategory)ᵒᵖ` by the same
ideal (`MorphismIdeal.isEquivalence_lift`). Callers need not supply presentations: the
equivalence is built once, and `ofPresentationFunctorOpCompStableTransposeIso` identifies its
value on the class of every presentation.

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

open StableFP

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
/-- The opposite of the finite stable category is the quotient of the opposite category of
presentations by the kernel of `ofPresentationFunctor C`. -/
private def kerQuotientEquivStableFPOp :
    (ofPresentationFunctor C).op.kerIdeal.Quotient ≌ (StableFP C)ᵒᵖ :=
  have := MorphismIdeal.isEquivalence_lift (ofPresentationFunctor C).op.kerIdeal
    (ofPresentationFunctor C).op le_rfl le_rfl
  (MorphismIdeal.lift _ _ le_rfl).asEquivalence

variable (C) in
/-- The finite stable category over `Cᵒᵖ` is the same quotient, through the dual presentations. -/
private def kerQuotientEquivStableFPOfOp :
    (ofPresentationFunctor C).op.kerIdeal.Quotient ≌ StableFP Cᵒᵖ :=
  have h := kerIdeal_projDualArrow_comp_ofPresentationFunctor (C := C)
  have := MorphismIdeal.isEquivalence_lift (ofPresentationFunctor C).op.kerIdeal _ h.ge h.le
  (MorphismIdeal.lift _ _ h.ge).asEquivalence

variable (C) in
/-- **Auslander–Bridger transpose duality**: the anti-equivalence between finitely presented
left modules over `C` and over `Cᵒᵖ`, modulo maps through finitely generated projectives. It
takes the class of the cokernel of a presentation to the class of the cokernel of the dual
presentation (`ofPresentationFunctorOpCompStableTransposeIso`). -/
def stableTransposeEquivalence : (StableFP C)ᵒᵖ ≌ StableFP Cᵒᵖ :=
  (kerQuotientEquivStableFPOp C).symm.trans (kerQuotientEquivStableFPOfOp C)

variable (C) in
/-- The transpose duality takes the class of the cokernel of a presentation to the class of the
cokernel of the dual presentation, naturally in the presentation. -/
def ofPresentationFunctorOpCompStableTransposeIso :
    (ofPresentationFunctor C).op ⋙ (stableTransposeEquivalence C).functor ≅
      projDualArrow C ⋙ ofPresentationFunctor Cᵒᵖ :=
  let L := (ofPresentationFunctor C).op.kerIdeal
  have h := kerIdeal_projDualArrow_comp_ofPresentationFunctor (C := C)
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Iso.compInverseIso (H := kerQuotientEquivStableFPOp C)
      (Quotient.lift.isLift _ _ fun _ _ _ _ h' ↦ L.map_eq_of_rel _ le_rfl h').symm)
      (kerQuotientEquivStableFPOfOp C).functor ≪≫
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
      -- The dual of the presentation `Arrow.mk f` is `f^∨` by `projDualArrow_obj_hom`, which is
      -- `rfl`; it cannot be rewritten, as the endpoints of `f^∨` are implicit in `ofPresentation`.
      eqToIso (by rw [Functor.comp_obj, ofPresentationFunctor_obj, projDual_functor]; rfl)

section ProjectiveStable

variable (C) in
/-- In the projective stable category of all right modules, the transpose duality takes the class
of the cokernel of a presentation `f` to the stable class of the transpose `Tr f`, naturally in
the presentation. -/
def stableTransposeProjectiveStableIso :
    (ofPresentationFunctor C).op ⋙ (stableTransposeEquivalence C).functor ⋙
        stableFPToProjectiveStable Cᵒᵖ ≅
      transposeFunctor C ⋙ (ExactStructure.abelian (ModCat.{v} Cᵒᵖ)).projectiveStableFunctor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ofPresentationFunctorOpCompStableTransposeIso C) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (ofPresentationFunctorCompStableFPToProjectiveStableIso Cᵒᵖ)

variable {f g h : Arrow (proj C).FullSubcategory}

/-- The **Auslander–Bridger transpose of a stable map** `u : coker g ⟶ coker f` between cokernels
of presentations: the image of `u` under the transpose duality, as a stable map `Tr f ⟶ Tr g` of
right modules. -/
def transposeProjectiveStableMap
    (u : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) :
    (ExactStructure.abelian (ModCat.{v} Cᵒᵖ)).projectiveStableFunctor.obj (transpose f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} Cᵒᵖ)).projectiveStableFunctor.obj (transpose g.hom) :=
  (stableTransposeProjectiveStableIso C).inv.app (op f) ≫
    (stableFPToProjectiveStable Cᵒᵖ).map ((stableTransposeEquivalence C).functor.map u.op) ≫
      (stableTransposeProjectiveStableIso C).hom.app (op g)

/-- The transpose of the stable class of a morphism `a` of presentations is the stable class of
the map of transposes induced by `a`. -/
@[simp]
theorem transposeProjectiveStableMap_ofPresentationFunctor_map (a : g ⟶ f) :
    transposeProjectiveStableMap ((ofPresentationFunctor C).map a) =
      (ExactStructure.abelian (ModCat.{v} Cᵒᵖ)).projectiveStableFunctor.map
        ((transposeFunctor C).map a.op) := by
  have h := (stableTransposeProjectiveStableIso C).hom.naturality a.op
  dsimp only [Functor.comp_map, Functor.op_map] at h
  rw [Quiver.Hom.unop_op] at h
  -- The objects of the two composites agree only up to unfolding `transposeFunctor`, so the
  -- naturality square is applied by unification rather than by rewriting.
  exact (congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_app_assoc _ _ _)

/-- The transpose of the identity is the identity. -/
@[simp]
theorem transposeProjectiveStableMap_id (f : Arrow (proj C).FullSubcategory) :
    transposeProjectiveStableMap (𝟙 ((ofPresentationFunctor C).obj f)) = 𝟙 _ := by
  rw [← (ofPresentationFunctor C).map_id, transposeProjectiveStableMap_ofPresentationFunctor_map]
  simp only [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The transpose reverses composition. -/
@[simp]
theorem transposeProjectiveStableMap_comp
    (u : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f)
    (u' : (ofPresentationFunctor C).obj h ⟶ (ofPresentationFunctor C).obj g) :
    transposeProjectiveStableMap (u' ≫ u) =
      transposeProjectiveStableMap u ≫ transposeProjectiveStableMap u' := by
  obtain ⟨a, rfl⟩ := (ofPresentationFunctor C).map_surjective u
  obtain ⟨a', rfl⟩ := (ofPresentationFunctor C).map_surjective u'
  rw [← Functor.map_comp, transposeProjectiveStableMap_ofPresentationFunctor_map,
    transposeProjectiveStableMap_ofPresentationFunctor_map,
    transposeProjectiveStableMap_ofPresentationFunctor_map]
  simp only [op_comp, Functor.map_comp]
  rfl

/-- The transpose of zero is zero. -/
@[simp]
theorem transposeProjectiveStableMap_zero (f g : Arrow (proj C).FullSubcategory) :
    transposeProjectiveStableMap
        (0 : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) = 0 := by
  rw [← (ofPresentationFunctor C).map_zero, transposeProjectiveStableMap_ofPresentationFunctor_map]
  simp only [op_zero, Functor.map_zero]
  rfl

/-- The transpose preserves addition. -/
@[simp]
theorem transposeProjectiveStableMap_add
    (u u' : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) :
    transposeProjectiveStableMap (u + u') =
      transposeProjectiveStableMap u + transposeProjectiveStableMap u' := by
  obtain ⟨a, rfl⟩ := (ofPresentationFunctor C).map_surjective u
  obtain ⟨a', rfl⟩ := (ofPresentationFunctor C).map_surjective u'
  rw [← Functor.map_add, transposeProjectiveStableMap_ofPresentationFunctor_map,
    transposeProjectiveStableMap_ofPresentationFunctor_map,
    transposeProjectiveStableMap_ofPresentationFunctor_map]
  simp only [op_add, Functor.map_add]
  rfl

end ProjectiveStable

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
