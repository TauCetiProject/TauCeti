/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions between separated tensor words

The strict fixed-slot tensor functors preserve adjunctions. Their composite has the
standard left tensor word and the reverse right tensor word. The inverse tensorator
transports its unit to the standard right word; the forward tensorator transports
its counit. Neither original unit nor counit is required to be invertible.

The fixed-slot and exchange conventions are those of Baez–Neuchl, Higher-Dimensional
Algebra I (1996), Section 2.1, Definition 2 and Lemma 4, printed pages 10–12.
Preservation of adjunctions by 2-functors is described in Lack, A 2-Categories Companion,
Section 2.1, printed pages 9–10. The formulas below are derived from the landed tensor API.
-/

public section

universe w v u

open CategoryTheory Bicategory

namespace TauCeti.SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B]

variable [SemistrictMonoidal B] {a b c d : B}
  {f : a ⟶ b} {f' : b ⟶ a} {g : c ⟶ d} {g' : d ⟶ c}

/-- The two fixed-slot adjunctions compose with the reverse right tensor word. -/
@[expose]
def tensorAdjunctionComposite (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorLeftMap a g ≫ tensorRightMap f d) ⊣
      (tensorRightMap f' d ≫ tensorLeftMap a g') :=
  ((tensorLeft a).mapAdjunction ag).comp ((tensorRight d).mapAdjunction af)

/-- The left triangle after transporting the reverse right tensor word. -/
theorem tensorAdjunction_left_triangle (af : f ⊣ f') (ag : g ⊣ g') :
    leftZigzag
      ((tensorAdjunctionComposite af ag).unit ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv)
      ((tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorAdjunctionComposite af ag).counit) =
      (λ_ (tensorLeftMap a g ≫ tensorRightMap f d)).hom ≫
        (ρ_ (tensorLeftMap a g ≫ tensorRightMap f d)).inv := by
  let l := (tensorLeftMap a g ≫ tensorRightMap f d)
  let adj := tensorAdjunctionComposite af ag
  let e := tensorator f' g'
  calc
    _ = adj.unit ▷ l ⊗≫ l ◁ ((e.inv ≫ e.hom) ▷ l) ⊗≫ l ◁ adj.counit := by
      bicategory
    _ = leftZigzag adj.unit adj.counit := by
      rw [e.inv_hom_id, id_whiskerRight, whiskerLeft_id]
      bicategory
    _ = _ := adj.left_triangle

/-- The right triangle after transporting the reverse right tensor word. -/
theorem tensorAdjunction_right_triangle (af : f ⊣ f') (ag : g ⊣ g') :
    rightZigzag
      ((tensorAdjunctionComposite af ag).unit ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv)
      ((tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorAdjunctionComposite af ag).counit) =
      (ρ_ (tensorLeftMap b g' ≫ tensorRightMap f' c)).hom ≫
        (λ_ (tensorLeftMap b g' ≫ tensorRightMap f' c)).inv := by
  let l := (tensorLeftMap a g ≫ tensorRightMap f d)
  let r := tensorRightMap f' d ≫ tensorLeftMap a g'
  let s := tensorLeftMap b g' ≫ tensorRightMap f' c
  let adj := tensorAdjunctionComposite af ag
  let e := tensorator f' g'
  calc
    _ = s ◁ adj.unit ⊗≫ ((s ≫ l) ◁ e.inv ≫ (e.hom ▷ l) ▷ s) ⊗≫
        adj.counit ▷ s := by
      unfold rightZigzag
      bicategory
    _ = (s ◁ adj.unit ≫ e.hom ▷ (l ≫ r)) ⊗≫
        ((r ≫ l) ◁ e.inv ≫ adj.counit ▷ s) := by
      rw [whisker_exchange (e.hom ▷ l) e.inv]
      bicategory
    _ = e.hom ▷ 𝟙 (a ⊠ c) ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 (b ⊠ d) ◁ e.inv := by
      rw [whisker_exchange e.hom adj.unit, whisker_exchange adj.counit e.inv]
      unfold rightZigzag
      bicategory
    _ = (ρ_ s).hom ≫ e.hom ≫ e.inv ≫ (λ_ s).inv := by
      rw [adj.right_triangle]
      bicategory
    _ = _ := by simp [s]

/-- Tensor two adjunctions using the standard tensor word for both legs. -/
@[expose]
def tensorAdjunction (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorLeftMap a g ≫ tensorRightMap f d) ⊣
      (tensorLeftMap b g' ≫ tensorRightMap f' c) where
  unit := (tensorAdjunctionComposite af ag).unit ≫
    (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv
  counit := (tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
    (tensorAdjunctionComposite af ag).counit
  left_triangle := tensorAdjunction_left_triangle af ag
  right_triangle := tensorAdjunction_right_triangle af ag

/-- The transported unit uses the inverse tensorator. -/
@[simp]
theorem tensorAdjunction_unit (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorAdjunction af ag).unit = (tensorAdjunctionComposite af ag).unit ≫
      (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv := rfl

/-- The transported counit uses the forward tensorator. -/
@[simp]
theorem tensorAdjunction_counit (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorAdjunction af ag).counit = (tensorator f' g').hom ▷
      (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorAdjunctionComposite af ag).counit := rfl

/-- The local tensor hom-functor has the prescribed whisker word, up to its boundaries. -/
theorem tensorAdjunction_map_heq {s t : (a ⟶ b) × (c ⟶ d)} (η : s ⟶ t) :
    (tensorHomFunctor a b c d).map η ≍
      tensorLeftMap₂ a η.2 ▷ tensorRightMap s.1 d ≫
        tensorLeftMap a t.2 ◁ tensorRightMap₂ η.1 d := by
  exact (tensorPrelaxFunctor_map₂_eq_map (a := (a, c)) (b := (b, d)) η).symm.trans
    (tensorPrelaxFunctor_map₂ (a := (a, c)) (b := (b, d)) η)

/-- The local tensor map between the explicit tensor words, with endpoint comparisons. -/
@[expose]
def tensorAdjunctionCell {s t : (a ⟶ b) × (c ⟶ d)} (η : s ⟶ t) :
    (tensorLeftMap a s.2 ≫ tensorRightMap s.1 d) ⟶
      (tensorLeftMap a t.2 ≫ tensorRightMap t.1 d) :=
  eqToHom (by
    have h := tensorHomFunctor_obj a b c d s
    exact (h.trans (by rfl)).symm) ≫
      (tensorHomFunctor a b c d).map η ≫
        eqToHom (by
          have h := tensorHomFunctor_obj a b c d t
          exact h.trans (by rfl))

/-- The endpoint comparisons do not change the tensor map's whisker word. -/
theorem tensorAdjunctionCell_heq {s t : (a ⟶ b) × (c ⟶ d)} (η : s ⟶ t) :
    tensorAdjunctionCell η ≍ tensorLeftMap₂ a η.2 ▷ tensorRightMap s.1 d ≫
      tensorLeftMap a t.2 ◁ tensorRightMap₂ η.1 d := by
  unfold tensorAdjunctionCell
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact tensorAdjunction_map_heq η

/-- The local tensor cell is the ordinary horizontal-composition word. -/
@[simp]
theorem tensorAdjunctionCell_eq {s t : (a ⟶ b) × (c ⟶ d)} (η : s ⟶ t) :
    tensorAdjunctionCell η = tensorLeftMap₂ a η.2 ▷ tensorRightMap s.1 d ≫
      tensorLeftMap a t.2 ◁ tensorRightMap₂ η.1 d :=
  eq_of_heq (tensorAdjunctionCell_heq η)

/-- Slide a supplied unit past the exchange with the second right adjoint. -/
theorem tensorAdjunction_unit_slide (af : f ⊣ f') :
    tensorRightMap₂ af.unit d ▷ tensorLeftMap a g' ≫
      eqToHom (tensorRightMap_comp f f' d) ▷ tensorLeftMap a g' ≫
        (α_ (tensorRightMap f d) (tensorRightMap f' d) (tensorLeftMap a g')).hom ≫
          tensorRightMap f d ◁ (tensorator f' g').inv =
    (tensorator (𝟙 a) g').inv ≫ tensorLeftMap a g' ◁ tensorRightMap₂ af.unit c ≫
      tensorLeftMap a g' ◁ eqToHom (tensorRightMap_comp f f' c) ≫
        (α_ (tensorLeftMap a g') (tensorRightMap f c) (tensorRightMap f' c)).inv ≫
          (tensorator f g').hom ▷ tensorRightMap f' c ≫
            (α_ (tensorRightMap f d) (tensorLeftMap b g') (tensorRightMap f' c)).hom := by
  rw [← cancel_epi (tensorator (𝟙 a) g').hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← tensorator_hom_naturality_left_assoc af.unit g', tensorator_hom_comp_left]
  simp [Category.assoc, ← whiskerLeft_comp]

/-- Slide a supplied counit past the exchange with the first right adjoint. -/
theorem tensorAdjunction_counit_slide (ag : g ⊣ g') :
    (tensorator f' g').hom ▷ tensorLeftMap a g ≫
      (α_ (tensorRightMap f' d) (tensorLeftMap a g') (tensorLeftMap a g)).hom ≫
        tensorRightMap f' d ◁ eqToHom (tensorLeftMap_comp a g' g).symm ≫
          tensorRightMap f' d ◁ tensorLeftMap₂ a ag.counit =
    (α_ (tensorLeftMap b g') (tensorRightMap f' c) (tensorLeftMap a g)).hom ≫
      tensorLeftMap b g' ◁ (tensorator f' g).inv ≫
        (α_ (tensorLeftMap b g') (tensorLeftMap b g) (tensorRightMap f' d)).inv ≫
          eqToHom (tensorLeftMap_comp b g' g).symm ▷ tensorRightMap f' d ≫
            tensorLeftMap₂ b ag.counit ▷ tensorRightMap f' d ≫
              (tensorator f' (𝟙 d)).hom := by
  let p := eqToHom (tensorLeftMap_comp b g' g) ▷ tensorRightMap f' d ≫
    (α_ (tensorLeftMap b g') (tensorLeftMap b g) (tensorRightMap f' d)).hom ≫
      tensorLeftMap b g' ◁ (tensorator f' g).hom ≫
        (α_ (tensorLeftMap b g') (tensorRightMap f' c) (tensorLeftMap a g)).inv
  have : IsIso p := by dsimp [p]; infer_instance
  rw [← cancel_epi p]
  have h := tensorator_hom_naturality_right f' ag.counit
  rw [tensorator_hom_comp_right] at h
  simpa [p, Category.assoc, ← whiskerLeft_comp] using h.symm

/-- The transported unit is the binary tensor of the units, followed by its compositor.
The local functor's public object formula supplies the two endpoint identifications. -/
theorem tensorAdjunction_unit_eq (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorAdjunction af ag).unit = (tensorMapId a c).inv ≫
      tensorAdjunctionCell
        ((af.unit, ag.unit) : ((𝟙 a, 𝟙 c) : (a ⟶ a) × (c ⟶ c)) ⟶
          (f ≫ f', g ≫ g')) ≫
      (tensorMapComp f f' g g').hom := by
  rw [tensorAdjunction_unit, tensorAdjunctionCell_eq]
  unfold tensorAdjunctionComposite
  dsimp only [Adjunction.comp, Adjunction.compUnit]
  rw [StrictPseudofunctor.mapAdjunction_unit', StrictPseudofunctor.mapAdjunction_unit']
  change ((eqToHom (tensorLeftMap_id a c).symm ≫ tensorLeftMap₂ a ag.unit ≫
      eqToHom (tensorLeftMap_comp a g g')) ⊗≫ tensorLeftMap a g ◁
        (eqToHom (tensorRightMap_id a d).symm ≫ tensorRightMap₂ af.unit d ≫
          eqToHom (tensorRightMap_comp f f' d)) ▷ tensorLeftMap a g' ⊗≫ 𝟙 _) ≫
      (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorator f' g').inv = _
  rw [whiskerRight_congr (tensorRightMap_id a c) (tensorLeftMap₂ a ag.unit),
    whiskerRight_id,
    congr_whiskerLeft (tensorLeftMap_comp a g g') (tensorRightMap₂ af.unit c)]
  apply eq_of_heq
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso, BicategoricalCoherence.refl,
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.tensorRight, BicategoricalCoherence.tensorRight',
    BicategoricalCoherence.left, BicategoricalCoherence.left',
    BicategoricalCoherence.right, BicategoricalCoherence.right',
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc', Iso.trans, Iso.symm,
    Iso.refl, whiskerLeftIso, whiskerRightIso]
  simp_rw (config := { failIfUnchanged := false }) [comp_whiskerLeft, whiskerRight_comp, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans, eqToHom_trans_assoc, Category.id_comp, Category.comp_id, Category.assoc]
  simp only [tensorMapId_inv, tensorMapComp_hom,
    Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

  let p : tensorLeftMap a (g ≫ g') =
      tensorLeftMap a g ≫ (tensorRightMap (𝟙 a) d ≫ tensorLeftMap a g') := by
    rw [tensorLeftMap_comp, tensorRightMap_id, Strict.id_comp]
  let q : tensorLeftMap a g ≫
      (tensorRightMap f d ≫ (tensorLeftMap b g' ≫ tensorRightMap f' c)) =
        (tensorLeftMap a g ≫ tensorRightMap f d) ≫
          (tensorLeftMap b g' ≫ tensorRightMap f' c) := (Strict.assoc _ _ _).symm
  have h := congrArg
    (fun η => (eqToHom (tensorLeftMap_id a c).symm ≫ tensorLeftMap₂ a ag.unit ≫
      eqToHom p) ≫ tensorLeftMap a g ◁ η ≫ eqToHom q)
    (tensorAdjunction_unit_slide (g' := g') af)
  have hh := heq_of_eq h
  simp_rw (config := { failIfUnchanged := false }) [tensorator_inv_id_left,
    whiskerLeft_comp, whisker_assoc, Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hh ⊢
  simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff,
    heq_eqToHom_comp_iff] at hh ⊢
  simp only [← Category.assoc, comp_eqToHom_heq_iff, heq_comp_eqToHom_iff] at hh ⊢
  exact hh

/-- The transported counit is the inverse compositor followed by the tensor of the counits.
The identity comparison has the forward direction. -/
theorem tensorAdjunction_counit_eq (af : f ⊣ f') (ag : g ⊣ g') :
    (tensorAdjunction af ag).counit = (tensorMapComp f' f g' g).inv ≫
      tensorAdjunctionCell
        ((af.counit, ag.counit) :
          ((f' ≫ f, g' ≫ g) : (b ⟶ b) × (d ⟶ d)) ⟶ (𝟙 b, 𝟙 d)) ≫
      (tensorMapId b d).hom := by
  rw [tensorAdjunction_counit, tensorAdjunctionCell_eq]
  unfold tensorAdjunctionComposite
  dsimp only [Adjunction.comp, Adjunction.compCounit]
  rw [StrictPseudofunctor.mapAdjunction_counit', StrictPseudofunctor.mapAdjunction_counit']
  change (tensorator f' g').hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
    (𝟙 _ ⊗≫ tensorRightMap f' d ◁
      (eqToHom (tensorLeftMap_comp a g' g).symm ≫ tensorLeftMap₂ a ag.counit ≫
        eqToHom (tensorLeftMap_id a d)) ▷ tensorRightMap f d ⊗≫
      (eqToHom (tensorRightMap_comp f' f d).symm ≫ tensorRightMap₂ af.counit d ≫
        eqToHom (tensorRightMap_id b d))) = _
  rw [whiskerRight_congr (tensorRightMap_comp f' f d) (tensorLeftMap₂ b ag.counit),
    whiskerRight_comp,
    congr_whiskerLeft (tensorLeftMap_id b d) (tensorRightMap₂ af.counit d),
    id_whiskerLeft]
  apply eq_of_heq
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso, BicategoricalCoherence.refl,
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.tensorRight, BicategoricalCoherence.tensorRight',
    BicategoricalCoherence.left, BicategoricalCoherence.left',
    BicategoricalCoherence.right, BicategoricalCoherence.right',
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc', Iso.trans, Iso.symm,
    Iso.refl, whiskerLeftIso, whiskerRightIso]
  simp_rw (config := { failIfUnchanged := false }) [comp_whiskerLeft, whiskerRight_comp, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans, eqToHom_trans_assoc, Category.id_comp, Category.comp_id, Category.assoc]
  simp only [tensorMapId_hom, tensorMapComp_inv,
    Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

  let p : (tensorLeftMap b g' ≫ tensorRightMap f' c) ≫
      (tensorLeftMap a g ≫ tensorRightMap f d) =
        ((tensorLeftMap b g' ≫ tensorRightMap f' c) ≫ tensorLeftMap a g) ≫
          tensorRightMap f d := (Strict.assoc _ _ _).symm
  let q : (tensorRightMap f' d ≫ tensorLeftMap a (𝟙 d)) ≫ tensorRightMap f d =
      tensorRightMap (f' ≫ f) d := by
    rw [tensorLeftMap_id, Strict.comp_id, ← tensorRightMap_comp]
  have h := congrArg
    (fun η => eqToHom p ≫ η ▷ tensorRightMap f d ≫ eqToHom q ≫
      tensorRightMap₂ af.counit d ≫ eqToHom (tensorRightMap_id b d))
    (tensorAdjunction_counit_slide (f' := f') ag)
  have hh := heq_of_eq h
  simp_rw (config := { failIfUnchanged := false }) [tensorator_hom_id_right,
    comp_whiskerRight, whisker_assoc, Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hh ⊢
  simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff,
    heq_eqToHom_comp_iff] at hh ⊢
  simp only [← Category.assoc, comp_eqToHom_heq_iff, heq_comp_eqToHom_iff] at hh ⊢
  exact hh

end TauCeti.SemistrictMonoidal
