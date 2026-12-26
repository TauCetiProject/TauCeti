/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian

/-!
# Vertical and horizontal arrows in the cartesian nerve

A morphism in `E₁` gives a grid constant along each row, and a morphism in `E₂` gives one
constant along each column. Each determines an arrow of the homotopy category of the
cartesian nerve. These assignments preserve identities and composites whenever the
composite belongs to the same class. The classes need not be closed under composition.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Introduction and Corollary 0.2.
-/

open CategoryTheory CategoryTheory.Limits ComposableArrows SSet

open scoped Simplicial

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
  [E₁.ContainsIdentities] [E₂.ContainsIdentities]

namespace IsCartesianGrid

variable {I J : Type*}

/-- A diagram in `E₁`, repeated in every column, is a cartesian grid. -/
public lemma fst_comp [PartialOrder I] [Preorder J] (F : I ⥤ C)
    (hF : ∀ ⦃i i' : I⦄ (h : i < i'), E₁ (F.map (homOfLE h.le))) :
    IsCartesianGrid E₁ E₂ (CategoryTheory.Prod.fst I J ⋙ F) where
  fst_mem i i' hi _ := by
    obtain rfl | hi := hi.eq_or_lt
    · change E₁ (F.map (𝟙 i))
      rw [F.map_id]
      exact E₁.id_mem _
    exact hF hi
  snd_mem i _ _ _ := by
    change E₂ (F.map (𝟙 i))
    rw [F.map_id]
    exact E₂.id_mem _
  isPullback i i' _ _ hi _ := by
    change IsPullback (F.map (𝟙 i)) (F.map (homOfLE hi))
      (F.map (homOfLE hi)) (F.map (𝟙 i'))
    rw [F.map_id, F.map_id]
    exact IsPullback.id_horiz _

/-- A diagram in `E₂`, repeated in every row, is a cartesian grid. -/
public lemma snd_comp [Preorder I] [PartialOrder J] (F : J ⥤ C)
    (hF : ∀ ⦃j j' : J⦄ (h : j < j'), E₂ (F.map (homOfLE h.le))) :
    IsCartesianGrid E₁ E₂ (CategoryTheory.Prod.snd I J ⋙ F) where
  fst_mem _ _ _ j := by
    change E₁ (F.map (𝟙 j))
    rw [F.map_id]
    exact E₁.id_mem _
  snd_mem _ j j' hj := by
    obtain rfl | hj := hj.eq_or_lt
    · change E₂ (F.map (𝟙 j))
      rw [F.map_id]
      exact E₂.id_mem _
    exact hF hj
  isPullback _ _ j j' _ hj := by
    change IsPullback (F.map (homOfLE hj)) (F.map (𝟙 j))
      (F.map (𝟙 j')) (F.map (homOfLE hj))
    rw [F.map_id, F.map_id]
    exact IsPullback.id_vert _

end IsCartesianGrid

namespace cartesianNerve

variable {X Y Z : C}

private lemma mk₁_mem {E : MorphismProperty C} {f : X ⟶ Y} (hf : E f)
    ⦃i j : Fin 2⦄ (h : i < j) : E ((mk₁ f).map (homOfLE h.le)) := by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by lia
  exact hf

private lemma mk₂_mem {E : MorphismProperty C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : E f) (hg : E g) (hfg : E (f ≫ g))
    ⦃i j : Fin 3⦄ (h : i < j) : E ((mk₂ f g).map (homOfLE h.le)) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 2 := by lia
  · exact hf
  · exact hg
  · exact hfg

variable (E₂) in
/-- An arrow of `E₁` gives an edge whose two horizontal arrows are identities. -/
public def vertEdge (f : X ⟶ Y) (hf : E₁ f) :
    Edge (vertexEquiv.symm X : (cartesianNerve C E₁ E₂) _⦋0⦌) (vertexEquiv.symm Y) :=
  Edge.mk ⟨_, .fst_comp (mk₁ f) (mk₁_mem hf)⟩
    ((Equiv.eq_symm_apply _).2 (by rw [vertexEquiv_apply]; rfl))
    ((Equiv.eq_symm_apply _).2 (by rw [vertexEquiv_apply]; rfl))

variable (E₁) in
/-- An arrow of `E₂` gives an edge whose two vertical arrows are identities. -/
public def horizEdge (f : X ⟶ Y) (hf : E₂ f) :
    Edge (vertexEquiv.symm X : (cartesianNerve C E₁ E₂) _⦋0⦌) (vertexEquiv.symm Y) :=
  Edge.mk ⟨_, .snd_comp (mk₁ f) (mk₁_mem hf)⟩
    ((Equiv.eq_symm_apply _).2 (by rw [vertexEquiv_apply]; rfl))
    ((Equiv.eq_symm_apply _).2 (by rw [vertexEquiv_apply]; rfl))

@[simp]
public lemma vertEdge_edge_coe (f : X ⟶ Y) (hf : E₁ f) :
    (vertEdge E₂ f hf).edge.val = CategoryTheory.Prod.fst _ _ ⋙ mk₁ f :=
  (rfl)

@[simp]
public lemma horizEdge_edge_coe (f : X ⟶ Y) (hf : E₂ f) :
    (horizEdge E₁ f hf).edge.val = CategoryTheory.Prod.snd _ _ ⋙ mk₁ f :=
  (rfl)

variable (E₂) in
/-- The vertical arrow in the homotopy category of the cartesian nerve. -/
@[expose]
public def vert (f : X ⟶ Y) (hf : E₁ f) :
    HomotopyCategory.mk (vertexEquiv.symm X : (cartesianNerve C E₁ E₂) _⦋0⦌) ⟶
      HomotopyCategory.mk (vertexEquiv.symm Y) :=
  HomotopyCategory.homMk (vertEdge E₂ f hf)

variable (E₁) in
/-- The horizontal arrow in the homotopy category of the cartesian nerve. -/
@[expose]
public def horiz (f : X ⟶ Y) (hf : E₂ f) :
    HomotopyCategory.mk (vertexEquiv.symm X : (cartesianNerve C E₁ E₂) _⦋0⦌) ⟶
      HomotopyCategory.mk (vertexEquiv.symm Y) :=
  HomotopyCategory.homMk (horizEdge E₁ f hf)

variable (E₂) in
@[simp]
public lemma vertEdge_id (X : C) :
    vertEdge E₂ (𝟙 X) (E₁.id_mem X) = Edge.id _ := by
  apply Edge.ext
  apply Subtype.ext
  rw [vertEdge_edge_coe, Edge.id_edge, ← nerve.σ₀_mk₀_eq]
  change _ = ((cartesianNerve C E₁ E₂).map (SimplexCategory.σ 0).op _).val
  rw [cartesianNerve_map_apply_coe, vertexEquiv_symm_apply_coe]
  rfl

variable (E₂) in
@[simp]
public lemma vert_id (X : C) : vert E₂ (𝟙 X) (E₁.id_mem X) = 𝟙 _ := by
  rw [vert, vertEdge_id, HomotopyCategory.homMk_id]

variable (E₂) in
/-- The vertical arrows preserve composition when all three arrows lie in `E₁`. -/
@[reassoc]
public lemma vert_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : E₁ f) (hg : E₁ g) (hfg : E₁ (f ≫ g)) :
    vert E₂ f hf ≫ vert E₂ g hg = vert E₂ (f ≫ g) hfg := by
  apply HomotopyCategory.homMk_comp_homMk
  refine Edge.CompStruct.mk ⟨_, .fst_comp (mk₂ f g) (mk₂_mem hf hg hfg)⟩ ?_ ?_ ?_
  · exact Subtype.ext (congrArg (CategoryTheory.Prod.fst (Fin 2) (Fin 2) ⋙ ·)
      (nerve.δ₂_mk₂_eq f g))
  · exact Subtype.ext (congrArg (CategoryTheory.Prod.fst (Fin 2) (Fin 2) ⋙ ·)
      (nerve.δ₀_mk₂_eq f g))
  · exact Subtype.ext (congrArg (CategoryTheory.Prod.fst (Fin 2) (Fin 2) ⋙ ·)
      (nerve.δ₁_mk₂_eq f g))

variable (E₁) in
@[simp]
public lemma horizEdge_id (X : C) :
    horizEdge E₁ (𝟙 X) (E₂.id_mem X) = Edge.id _ := by
  apply Edge.ext
  apply Subtype.ext
  rw [horizEdge_edge_coe, Edge.id_edge, ← nerve.σ₀_mk₀_eq]
  change _ = ((cartesianNerve C E₁ E₂).map (SimplexCategory.σ 0).op _).val
  rw [cartesianNerve_map_apply_coe, vertexEquiv_symm_apply_coe]
  rfl

variable (E₁) in
@[simp]
public lemma horiz_id (X : C) : horiz E₁ (𝟙 X) (E₂.id_mem X) = 𝟙 _ := by
  rw [horiz, horizEdge_id, HomotopyCategory.homMk_id]

variable (E₁) in
/-- The horizontal arrows preserve composition when all three arrows lie in `E₂`. -/
@[reassoc]
public lemma horiz_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : E₂ f) (hg : E₂ g) (hfg : E₂ (f ≫ g)) :
    horiz E₁ f hf ≫ horiz E₁ g hg = horiz E₁ (f ≫ g) hfg := by
  apply HomotopyCategory.homMk_comp_homMk
  refine Edge.CompStruct.mk ⟨_, .snd_comp (mk₂ f g) (mk₂_mem hf hg hfg)⟩ ?_ ?_ ?_
  · exact Subtype.ext (congrArg (CategoryTheory.Prod.snd (Fin 2) (Fin 2) ⋙ ·)
      (nerve.δ₂_mk₂_eq f g))
  · exact Subtype.ext (congrArg (CategoryTheory.Prod.snd (Fin 2) (Fin 2) ⋙ ·)
      (nerve.δ₀_mk₂_eq f g))
  · exact Subtype.ext (congrArg (CategoryTheory.Prod.snd (Fin 2) (Fin 2) ⋙ ·)
      (nerve.δ₁_mk₂_eq f g))

variable (E₂) in
/-- The diagonal of a vertical edge is the original morphism of `E₁`. -/
public lemma vertEdge_map (f : X ⟶ Y) (hf : E₁ f) :
    ((vertEdge E₂ f hf).map (cartesianNerveToNerve C E₁ E₂)).edge = (nerve.edgeMk f).edge := by
  rw [Edge.map_edge, cartesianNerveToNerve_app_apply, vertEdge_edge_coe, nerve.edgeMk_edge]
  rfl

variable (E₁) in
/-- The diagonal of a horizontal edge is the original morphism of `E₂`. -/
public lemma horizEdge_map (f : X ⟶ Y) (hf : E₂ f) :
    ((horizEdge E₁ f hf).map (cartesianNerveToNerve C E₁ E₂)).edge = (nerve.edgeMk f).edge := by
  rw [Edge.map_edge, cartesianNerveToNerve_app_apply, horizEdge_edge_coe, nerve.edgeMk_edge]
  rfl

end cartesianNerve

end TauCeti
