/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Elements.WeightedColimitBaseChange

/-!
# Diagrams of weighted colimits over varying categories

Compatible weights and coefficient presheaves indexed by a coherent family of
categories define a diagram of their weighted colimits.
-/

public noncomputable section

namespace CategoryTheory.Functor.Elements

open CategoryTheory.Limits

universe w

variable {I A : Type*} [Category* I] [Category* A]
variable {C : I → Type*} [∀ i, Category (C i)]
variable (T : ∀ ⦃i j : I⦄, (i ⟶ j) → C i ⥤ C j)
variable (idIso : ∀ i, T (𝟙 i) ≅ 𝟭 (C i))
variable (compIso : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), T (a ≫ b) ≅ T a ⋙ T b)
variable (W : ∀ i, C i ⥤ Type w) (P : ∀ i, (C i)ᵒᵖ ⥤ A)
variable (weightMap : ∀ ⦃i j : I⦄ (a : i ⟶ j), W i ⟶ T a ⋙ W j)
variable (presheafMap : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ (T a).op ⋙ P j)
variable [∀ i, HasColimit ((π (W i)).op ⋙ P i)]

variable
    (weightId : ∀ i, weightMap (𝟙 i) ≫ whiskerRight (idIso i).hom (W i) = 𝟙 (W i))
    (presheafId : ∀ i, presheafMap (𝟙 i) = whiskerRight (NatTrans.op (idIso i).hom) (P i))
    (weightComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k),
      weightMap (a ≫ b) ≫ whiskerRight (compIso a b).hom (W k) =
        weightMap a ≫ whiskerLeft (T a) (weightMap b))
    (presheafComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k),
      presheafMap (a ≫ b) =
        (presheafMap a ≫ whiskerLeft (T a).op (presheafMap b)) ≫
          whiskerRight (NatTrans.op (compIso a b).hom) (P k))

/-- The weighted colimits of a coherent system of weights and presheaves define a diagram. -/
@[expose]
def weightedColimitDiagram :
    I ⥤ A where
  obj i := colimit ((π (W i)).op ⋙ P i)
  map a := mapWeightedColimit (T a) (weightMap a) (presheafMap a)
  map_id i := by
    rw [presheafId]
    have h := mapWeightedColimit_congr_base (idIso i).hom (weightMap (𝟙 i)) (𝟙 (P i))
    rw [Category.id_comp, weightId, mapWeightedColimit_id] at h
    exact h
  map_comp a b := by
    rw [mapWeightedColimit_comp, presheafComp]
    have h := mapWeightedColimit_congr_base (compIso a b).hom (weightMap (a ≫ b))
      (presheafMap a ≫ whiskerLeft (T a).op (presheafMap b))
    rw [weightComp] at h
    exact h

local notation "S" => weightedColimitDiagram T idIso compIso W P
  weightMap presheafMap weightId presheafId weightComp presheafComp

/-- The value of the diagram at a stage is its weighted colimit. -/
theorem weightedColimitDiagram_obj (i : I) :
    (S).obj i = colimit ((π (W i)).op ⋙ P i) := by
  unfold weightedColimitDiagram
  rfl

/-- The diagram map is the comparison of weighted colimits on the given stage arrow. -/
theorem weightedColimitDiagram_map {i j : I} (a : i ⟶ j) :
    eqToHom (weightedColimitDiagram_obj T idIso compIso W P
        weightMap presheafMap weightId presheafId weightComp presheafComp i).symm ≫
      (S).map a ≫ eqToHom (weightedColimitDiagram_obj T idIso compIso W P
        weightMap presheafMap weightId presheafId weightComp presheafComp j) =
      mapWeightedColimit (T a) (weightMap a) (presheafMap a) := by
  unfold weightedColimitDiagram
  -- The transported endpoints are judgmentally the two chosen colimits.
  change 𝟙 _ ≫ mapWeightedColimit (T a) (weightMap a) (presheafMap a) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end CategoryTheory.Functor.Elements
