/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions between separated tensor words

The strict fixed-slot tensor functors preserve adjunctions:
`CategoryTheory.Bicategory.Adjunction.mapTensorLeft` and
`CategoryTheory.Bicategory.Adjunction.mapTensorRight` have the fixed-slot tensoring words as
adjoints, with explicit unit and counit formulas. Their composite
`CategoryTheory.Bicategory.Adjunction.tensorComposite` has the standard left tensor word and
the reverse right tensor word. Transporting it along the tensorator with
`CategoryTheory.Bicategory.Adjunction.ofIsoRight` gives
`CategoryTheory.Bicategory.Adjunction.tensor`, whose right adjoint is the standard right
word: its unit uses the inverse tensorator and its counit the forward tensorator. Neither
original unit nor counit is required to be invertible. The raw comparison formulas
`CategoryTheory.Bicategory.Adjunction.tensor_unit_eq` and
`CategoryTheory.Bicategory.Adjunction.tensor_counit_eq` express the transported unit and
counit through `TauCeti.SemistrictMonoidal.tensorMap₂` and the identity and composition
comparisons.

The fixed-slot and exchange conventions are those of Baez–Neuchl, Higher-Dimensional
Algebra I (1996), Section 2.1, Definition 2 and Lemma 4, printed pages 10–12.
Preservation of adjunctions by 2-functors is described in Lack, A 2-Categories Companion,
Section 2.1, printed pages 9–10. The formulas below are derived from the landed tensor API.
-/

public section

universe w v u

open CategoryTheory Bicategory

namespace TauCeti.SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B] {a b c d : B}
  {f : a ⟶ b} {f' : b ⟶ a} {g : c ⟶ d} {g' : d ⟶ c}

/-- Slide a supplied unit-shaped 2-cell past the exchange with the second right adjoint. -/
theorem tensorator_inv_unit_slide (η : 𝟙 a ⟶ f ≫ f') :
    tensorRightMap₂ η d ▷ tensorLeftMap a g' ≫
      eqToHom (tensorRightMap_comp f f' d) ▷ tensorLeftMap a g' ≫
        (α_ (tensorRightMap f d) (tensorRightMap f' d) (tensorLeftMap a g')).hom ≫
          tensorRightMap f d ◁ (tensorator f' g').inv =
    (tensorator (𝟙 a) g').inv ≫ tensorLeftMap a g' ◁ tensorRightMap₂ η c ≫
      tensorLeftMap a g' ◁ eqToHom (tensorRightMap_comp f f' c) ≫
        (α_ (tensorLeftMap a g') (tensorRightMap f c) (tensorRightMap f' c)).inv ≫
          (tensorator f g').hom ▷ tensorRightMap f' c ≫
            (α_ (tensorRightMap f d) (tensorLeftMap b g') (tensorRightMap f' c)).hom := by
  rw [← cancel_epi (tensorator (𝟙 a) g').hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← tensorator_hom_naturality_left_assoc η g', tensorator_hom_comp_left]
  simp [Category.assoc, ← whiskerLeft_comp]

/-- Slide a supplied counit-shaped 2-cell past the exchange with the first right adjoint. -/
theorem tensorator_hom_counit_slide (ε : g' ≫ g ⟶ 𝟙 d) :
    (tensorator f' g').hom ▷ tensorLeftMap a g ≫
      (α_ (tensorRightMap f' d) (tensorLeftMap a g') (tensorLeftMap a g)).hom ≫
        tensorRightMap f' d ◁ eqToHom (tensorLeftMap_comp a g' g).symm ≫
          tensorRightMap f' d ◁ tensorLeftMap₂ a ε =
    (α_ (tensorLeftMap b g') (tensorRightMap f' c) (tensorLeftMap a g)).hom ≫
      tensorLeftMap b g' ◁ (tensorator f' g).inv ≫
        (α_ (tensorLeftMap b g') (tensorLeftMap b g) (tensorRightMap f' d)).inv ≫
          eqToHom (tensorLeftMap_comp b g' g).symm ▷ tensorRightMap f' d ≫
            tensorLeftMap₂ b ε ▷ tensorRightMap f' d ≫
              (tensorator f' (𝟙 d)).hom := by
  let p := eqToHom (tensorLeftMap_comp b g' g) ▷ tensorRightMap f' d ≫
    (α_ (tensorLeftMap b g') (tensorLeftMap b g) (tensorRightMap f' d)).hom ≫
      tensorLeftMap b g' ◁ (tensorator f' g).hom ≫
        (α_ (tensorLeftMap b g') (tensorRightMap f' c) (tensorLeftMap a g)).inv
  have : IsIso p := by dsimp [p]; infer_instance
  rw [← cancel_epi p]
  have h := tensorator_hom_naturality_right f' ε
  rw [tensorator_hom_comp_right] at h
  simpa [p, Category.assoc, ← whiskerLeft_comp] using h.symm

end TauCeti.SemistrictMonoidal

namespace CategoryTheory.Bicategory.Adjunction

open TauCeti TauCeti.SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B] {a b c d : B}
  {f : a ⟶ b} {f' : b ⟶ a} {g : c ⟶ d} {g' : d ⟶ c}

/-- The image of a supplied adjunction under left tensoring by `a`, with the fixed-slot
tensoring words as its adjoints. -/
def mapTensorLeft (a : B) (ag : g ⊣ g') : tensorLeftMap a g ⊣ tensorLeftMap a g' :=
  (tensorLeft a).mapAdjunction ag

/-- The unit of a left-tensored adjunction, with the strict identity and composition
comparisons of left tensoring. -/
@[simp]
theorem mapTensorLeft_unit (a : B) (ag : g ⊣ g') :
    (ag.mapTensorLeft a).unit = eqToHom (tensorLeftMap_id a c).symm ≫
      tensorLeftMap₂ a ag.unit ≫ eqToHom (tensorLeftMap_comp a g g') :=
  StrictPseudofunctor.mapAdjunction_unit' _ _

/-- The counit of a left-tensored adjunction, with the strict composition and identity
comparisons of left tensoring. -/
@[simp]
theorem mapTensorLeft_counit (a : B) (ag : g ⊣ g') :
    (ag.mapTensorLeft a).counit = eqToHom (tensorLeftMap_comp a g' g).symm ≫
      tensorLeftMap₂ a ag.counit ≫ eqToHom (tensorLeftMap_id a d) :=
  StrictPseudofunctor.mapAdjunction_counit' _ _

/-- The image of a supplied adjunction under right tensoring by `d`, with the fixed-slot
tensoring words as its adjoints. -/
def mapTensorRight (af : f ⊣ f') (d : B) : tensorRightMap f d ⊣ tensorRightMap f' d :=
  (tensorRight d).mapAdjunction af

/-- The unit of a right-tensored adjunction, with the strict identity and composition
comparisons of right tensoring. -/
@[simp]
theorem mapTensorRight_unit (af : f ⊣ f') (d : B) :
    (af.mapTensorRight d).unit = eqToHom (tensorRightMap_id a d).symm ≫
      tensorRightMap₂ af.unit d ≫ eqToHom (tensorRightMap_comp f f' d) :=
  StrictPseudofunctor.mapAdjunction_unit' _ _

/-- The counit of a right-tensored adjunction, with the strict composition and identity
comparisons of right tensoring. -/
@[simp]
theorem mapTensorRight_counit (af : f ⊣ f') (d : B) :
    (af.mapTensorRight d).counit = eqToHom (tensorRightMap_comp f' f d).symm ≫
      tensorRightMap₂ af.counit d ≫ eqToHom (tensorRightMap_id b d) :=
  StrictPseudofunctor.mapAdjunction_counit' _ _

/-- The two fixed-slot images of supplied adjunctions compose with the reverse right tensor
word. -/
def tensorComposite (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorLeftMap a g ≫ tensorRightMap f d) ⊣
      (tensorRightMap f' d ≫ tensorLeftMap a g') :=
  (ag.mapTensorLeft a).comp (af.mapTensorRight d)

/-- The fixed-slot composite is the composite of the two mapped adjunctions. -/
theorem tensorComposite_def (af : f ⊣ f') (ag : g ⊣ g') :
    af.tensorComposite ag = (ag.mapTensorLeft a).comp (af.mapTensorRight d) := (rfl)

/-- The unit of the fixed-slot composite is the composite unit of the two mapped adjunctions. -/
@[simp]
theorem tensorComposite_unit (af : f ⊣ f') (ag : g ⊣ g') :
    (af.tensorComposite ag).unit = compUnit (ag.mapTensorLeft a) (af.mapTensorRight d) := (rfl)

/-- The counit of the fixed-slot composite is the composite counit of the two mapped
adjunctions. -/
@[simp]
theorem tensorComposite_counit (af : f ⊣ f') (ag : g ⊣ g') :
    (af.tensorComposite ag).counit = compCounit (ag.mapTensorLeft a) (af.mapTensorRight d) :=
  (rfl)

/-- Tensor two adjunctions using the standard tensor word for both legs: the fixed-slot
composite transported along the tensorator onto the standard right word. -/
def tensor (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorLeftMap a g ≫ tensorRightMap f d) ⊣
      (tensorLeftMap b g' ≫ tensorRightMap f' c) :=
  (af.tensorComposite ag).ofIsoRight (tensorator f' g')

/-- The tensored adjunction is the fixed-slot composite transported along the tensorator. -/
theorem tensor_def (af : f ⊣ f') (ag : g ⊣ g') :
    af.tensor ag = (af.tensorComposite ag).ofIsoRight (tensorator f' g') := (rfl)

/-- The transported unit uses the inverse tensorator. -/
@[simp]
theorem tensor_unit (af : f ⊣ f') (ag : g ⊣ g') :
    (af.tensor ag).unit = (af.tensorComposite ag).unit ≫
      (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv := by
  rw [tensor_def, ofIsoRight_unit]

/-- The transported counit uses the forward tensorator. -/
@[simp]
theorem tensor_counit (af : f ⊣ f') (ag : g ⊣ g') :
    (af.tensor ag).counit = (tensorator f' g').hom ▷
      (tensorLeftMap a g ≫ tensorRightMap f d) ≫ (af.tensorComposite ag).counit := by
  rw [tensor_def, ofIsoRight_counit]

-- Both comparison proofs compare a whiskered sliding identity with the goal by heterogeneous
-- equality: split whiskers of composites, turn strict coherence cells into equality 2-cells,
-- merge adjacent equality 2-cells, and strip those at either end of both sides.
local macro "tensor_heq_nf " h:ident : tactic => `(tactic| (
  simp only [whiskerLeft_comp, comp_whiskerLeft, comp_whiskerRight, whiskerRight_comp,
    whisker_assoc, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_comp_heq_iff, heq_eqToHom_comp_iff] at $h:ident ⊢
  simp only [← Category.assoc, comp_eqToHom_heq_iff, heq_comp_eqToHom_iff] at $h:ident ⊢))

/-- The transported unit is the binary tensor of the units, followed by its compositor.
The identity comparison has the inverse direction. -/
theorem tensor_unit_eq (af : f ⊣ f') (ag : g ⊣ g') :
    (af.tensor ag).unit = (tensorMapId a c).inv ≫
      tensorMap₂
        ((af.unit, ag.unit) : ((𝟙 a, 𝟙 c) : (a ⟶ a) × (c ⟶ c)) ⟶ (f ≫ f', g ≫ g')) ≫
      (tensorMapComp f f' g g').hom := by
  rw [tensor_unit, tensorComposite_def, comp_unit, compUnit_eq, mapTensorLeft_unit,
    mapTensorRight_unit, tensorMap₂_eq, tensorMapId_inv, tensorMapComp_hom,
    whiskerRight_congr (tensorRightMap_id a c) (tensorLeftMap₂ a ag.unit), whiskerRight_id,
    congr_whiskerLeft (tensorLeftMap_comp a g g') (tensorRightMap₂ af.unit c)]
  -- The cell's endpoint words differ from the composite's only by strict equalities, which
  -- `whiskerRight_congr` and `congr_whiskerLeft` transport; compare up to these equalities.
  apply eq_of_heq
  -- Left-tensor the sliding identity after the left-tensored unit, so both sides share it.
  let p : tensorLeftMap a (g ≫ g') =
      tensorLeftMap a g ≫ (tensorRightMap (𝟙 a) d ≫ tensorLeftMap a g') := by
    rw [tensorLeftMap_comp, tensorRightMap_id, Strict.id_comp]
  have h := heq_of_eq <| congrArg
    (fun η => eqToHom (tensorLeftMap_id a c).symm ≫ tensorLeftMap₂ a ag.unit ≫ eqToHom p ≫
      tensorLeftMap a g ◁ η) (tensorator_inv_unit_slide (g' := g') af.unit)
  simp only [tensorator_inv_id_left] at h
  tensor_heq_nf h
  exact h

/-- The transported counit is the inverse compositor followed by the tensor of the counits.
The identity comparison has the forward direction. -/
theorem tensor_counit_eq (af : f ⊣ f') (ag : g ⊣ g') :
    (af.tensor ag).counit = (tensorMapComp f' f g' g).inv ≫
      tensorMap₂
        ((af.counit, ag.counit) : ((f' ≫ f, g' ≫ g) : (b ⟶ b) × (d ⟶ d)) ⟶ (𝟙 b, 𝟙 d)) ≫
      (tensorMapId b d).hom := by
  rw [tensor_counit, tensorComposite_def, comp_counit, compCounit_eq, mapTensorLeft_counit,
    mapTensorRight_counit, tensorMap₂_eq, tensorMapId_hom, tensorMapComp_inv,
    whiskerRight_congr (tensorRightMap_comp f' f d) (tensorLeftMap₂ b ag.counit),
    whiskerRight_comp, congr_whiskerLeft (tensorLeftMap_id b d) (tensorRightMap₂ af.counit d),
    id_whiskerLeft]
  -- The cell's endpoint words differ from the composite's only by strict equalities, which
  -- `whiskerRight_congr` and `congr_whiskerLeft` transport; compare up to these equalities.
  apply eq_of_heq
  -- Right-tensor the sliding identity before the right-tensored counit, so both sides share it.
  let q : (tensorRightMap f' d ≫ tensorLeftMap a (𝟙 d)) ≫ tensorRightMap f d =
      tensorRightMap (f' ≫ f) d := by
    rw [tensorLeftMap_id, Strict.comp_id, ← tensorRightMap_comp]
  have h := heq_of_eq <| congrArg
    (fun η => η ▷ tensorRightMap f d ≫ eqToHom q ≫ tensorRightMap₂ af.counit d ≫
      eqToHom (tensorRightMap_id b d)) (tensorator_hom_counit_slide (f' := f') ag.counit)
  simp only [tensorator_hom_id_right, comp_whiskerRight] at h
  tensor_heq_nf h
  exact h

end CategoryTheory.Bicategory.Adjunction
