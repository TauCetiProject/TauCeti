/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

/-!
# The Čech complex of a presheaf restricted to an object

Let `C` be a category with finite products, `P : Cᵒᵖ ⥤ A` a presheaf with values in a preadditive
category with products, and `Y` an object of `C`. The restriction of `P` to `Y` is the presheaf
`P(Y × -)`. For this presheaf a family `W` may be replaced by the family `Y × W` of the products
`Y × W i`: the map `Č(W, P(Y × -)) ⟶ Č(Y × W, P(Y × -))` induced by the projections is a homotopy
equivalence (`TauCeti.CategoryTheory.cechComplexProdHomotopyEquiv`). For an open cover `W` of a
space it replaces `W` by its restriction to the open `Y`, and is an isomorphism. In general
`Y × Y × ⋯ × Y` is not `Y`, and the homotopy inverse restricts along the diagonals
`Y × W (a 0) × ⋯ × W (a n) ⟶ Y × (Y × W (a 0)) × ⋯ × (Y × W (a n))`.

If `Y` maps to a member of a family `U`, then `Y × U` and the single object `Y` map to each other,
so the augmented Čech complex of `P(Y × -)` for `U` is exact
(`TauCeti.CategoryTheory.quasiIso_cechAugmentation_prod_of_hom`).

## Main definitions

* `TauCeti.CategoryTheory.cechComplexProdHomotopyEquiv`: the homotopy equivalence between
  `Č(W, P(Y × -))` and `Č(Y × W, P(Y × -))`.

## Main results

* `TauCeti.CategoryTheory.cechComplexProdHomotopyEquiv_inv_f_comp_cechXIso_hom_π`: the components of
  its inverse.
* `TauCeti.CategoryTheory.cechComplexProdHomotopyEquiv_hom_comp_inv`: its inverse is a retraction of
  the forward map, not only up to homotopy.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_prod_of_hom`: for `Y ⟶ U i₀`, the augmented
  Čech complex of `P(Y × -)` for the family `U` is exact.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {A : Type u'} [Category.{v'} A]
  [Preadditive A] [HasProducts.{w} A]

/-- The projection from the family `Y × W` to the family `W`. -/
private abbrev prodFamilyHom (Y : C) {κ : Type w} (W : κ → C) :
    FormalCoproduct.mk _ (fun i ↦ Y ⨯ W i) ⟶ FormalCoproduct.mk _ W :=
  ⟨id, fun i ↦ (prod.snd : Y ⨯ W i ⟶ W i)⟩

section ProdFamily

variable (P : Cᵒᵖ ⥤ A) (Y : C) {κ : Type w} (W : κ → C)

/-- Restriction of `P(Y × -)` along the morphism `(y, x) ↦ (y, (y, x₀), …, (y, xₙ))` from
`Y × W (a 0) × ⋯ × W (a n)` to the product of `Y` and the objects `Y × W (a j)`. -/
private def prodDiagMap {n : ℕ} (a : Fin (n + 1) → κ) :
    ((prod.functor.obj Y).op ⋙ P).obj (op (∏ᶜ fun j ↦ Y ⨯ W (a j))) ⟶
      ((prod.functor.obj Y).op ⋙ P).obj (op (∏ᶜ fun j ↦ W (a j))) :=
  P.map (prod.lift prod.fst (Pi.lift fun j ↦ prod.map (𝟙 Y) (Pi.π _ j)) :
    Y ⨯ ∏ᶜ (fun j ↦ W (a j)) ⟶ Y ⨯ ∏ᶜ fun j ↦ Y ⨯ W (a j)).op

omit [Preadditive A] [HasProducts.{w} A] in
/-- `prodDiagMap` commutes with the face maps of the Čech complexes. -/
private lemma map_comp_prodDiagMap {n : ℕ} (k : Fin (n + 2) → κ) (m : Fin (n + 2)) :
    ((prod.functor.obj Y).op ⋙ P).map
        (Pi.lift fun x ↦ Pi.π (fun j ↦ Y ⨯ W (k j)) (m.succAbove x)).op ≫ prodDiagMap P Y W k =
      prodDiagMap P Y W (k ∘ m.succAbove) ≫ ((prod.functor.obj Y).op ⋙ P).map
        (Pi.lift fun x ↦ Pi.π (fun j ↦ W (k j)) (m.succAbove x)).op := by
  simp only [prodDiagMap, Functor.comp_map, ← P.map_comp]
  refine P.congr_map (Quiver.Hom.unop_inj (prod.hom_ext (by simp) (Pi.hom_ext _ _ fun j ↦ ?_)))
  simp

/-- The map of Čech complexes `Č(Y × W, P(Y × -)) ⟶ Č(W, P(Y × -))` which is `prodDiagMap` on each
factor. -/
private def cechProdRetraction :
    (cechComplexFunctor fun i ↦ Y ⨯ W i).obj ((prod.functor.obj Y).op ⋙ P) ⟶
      (cechComplexFunctor W).obj ((prod.functor.obj Y).op ⋙ P) where
  f n := (cechXIso _ _ n).hom ≫ Limits.Pi.map (fun a ↦ prodDiagMap P Y W a) ≫ (cechXIso _ _ n).inv
  comm' n _ h := by
    obtain rfl : n + 1 = _ := h
    rw [← cancel_mono (cechXIso W _ (n + 1)).hom]
    refine Pi.hom_ext _ _ fun k ↦ ?_
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Pi.map_π,
      cechComplexFunctor_obj_d_comp_cechXIso_hom_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc, Preadditive.sum_comp,
      Preadditive.zsmul_comp, Pi.map_π_assoc, map_comp_prodDiagMap]

/-- The factors of `cechProdRetraction`. -/
@[reassoc]
private lemma cechProdRetraction_f_π (n : ℕ) (a : Fin (n + 1) → κ) :
    (cechProdRetraction P Y W).f n ≫ (cechXIso W _ n).hom ≫ Pi.π _ a =
      (cechXIso _ _ n).hom ≫ Pi.π _ a ≫ prodDiagMap P Y W a := by
  simp [cechProdRetraction]

/-- `cechProdRetraction` is a retraction of the map induced by the projections `Y × W ⟶ W`. -/
private lemma cechComplexMap_comp_cechProdRetraction :
    cechComplexMap ((prod.functor.obj Y).op ⋙ P) (prodFamilyHom Y W) ≫ cechProdRetraction P Y W =
      𝟙 _ := by
  ext n : 1
  rw [← cancel_mono (cechXIso W _ n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have h : ((prod.functor.obj Y).op ⋙ P).map (Limits.Pi.map fun j ↦
      (prod.snd : Y ⨯ W (a j) ⟶ W (a j))).op ≫ prodDiagMap P Y W a = 𝟙 _ := by
    simp only [prodDiagMap, Functor.comp_map, ← P.map_comp]
    refine (P.congr_map (Quiver.Hom.unop_inj ?_)).trans (P.map_id _)
    exact prod.hom_ext (by simp) (Pi.hom_ext _ _ fun j ↦ by simp)
  simp only [HomologicalComplex.comp_f, Category.assoc, cechProdRetraction_f_π,
    cechComplexMap_f_comp_cechXIso_hom_π_assoc, h]
  simp

/-- The other composite is the map induced by the projections `(y, (y', x)) ↦ (y, x)`, followed by
`cechProdRetraction`. -/
private lemma cechProdRetraction_comp_cechComplexMap :
    cechProdRetraction P Y W ≫ cechComplexMap ((prod.functor.obj Y).op ⋙ P) (prodFamilyHom Y W) =
      cechComplexMap ((prod.functor.obj Y).op ⋙ P)
        (⟨id, fun _ ↦ prod.map (𝟙 Y) prod.snd⟩ : FormalCoproduct.mk _ (fun i ↦ Y ⨯ (Y ⨯ W i)) ⟶
          FormalCoproduct.mk _ fun i ↦ Y ⨯ W i) ≫ cechProdRetraction P Y fun i ↦ Y ⨯ W i := by
  ext n : 1
  rw [← cancel_mono (cechXIso (fun i ↦ Y ⨯ W i) _ n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have h : prodDiagMap P Y W a ≫ ((prod.functor.obj Y).op ⋙ P).map (Limits.Pi.map fun j ↦
      (prod.snd : Y ⨯ W (a j) ⟶ W (a j))).op =
      ((prod.functor.obj Y).op ⋙ P).map (Limits.Pi.map fun j ↦
        prod.map (𝟙 Y) (prod.snd : Y ⨯ W (a j) ⟶ W (a j))).op ≫
          prodDiagMap P Y (fun i ↦ Y ⨯ W i) a := by
    simp only [prodDiagMap, Functor.comp_map, ← P.map_comp]
    exact P.congr_map (Quiver.Hom.unop_inj
      (prod.hom_ext (by simp) (Pi.hom_ext _ _ fun j ↦ by simp)))
  simp only [HomologicalComplex.comp_f, Category.assoc, cechProdRetraction_f_π,
    cechComplexMap_f_comp_cechXIso_hom_π, cechComplexMap_f_comp_cechXIso_hom_π_assoc]
  refine (cechProdRetraction_f_π_assoc P Y W n a _).trans ?_
  rw [h]
  -- the indices `id ∘ a` and `a` agree by definition
  rfl

/-- **Replacing a family `W` by `Y × W`.** For the presheaf `P(Y × -)`, the map of Čech complexes
`Č(W, P(Y × -)) ⟶ Č(Y × W, P(Y × -))` induced by the projections `Y × W i ⟶ W i` is a homotopy
equivalence. Its inverse is restriction along the diagonals
`(y, x₀, …, xₙ) ↦ (y, (y, x₀), …, (y, xₙ))`
(`cechComplexProdHomotopyEquiv_inv_f_comp_cechXIso_hom_π`). One composite is the identity; the other
is homotopic to it because the two projections `Y × Y × W ⟶ Y × W` induce homotopic maps. -/
def cechComplexProdHomotopyEquiv :
    HomotopyEquiv ((cechComplexFunctor W).obj ((prod.functor.obj Y).op ⋙ P))
      ((cechComplexFunctor fun i ↦ Y ⨯ W i).obj ((prod.functor.obj Y).op ⋙ P)) where
  hom := cechComplexMap _ (prodFamilyHom Y W)
  inv := cechProdRetraction P Y W
  homotopyHomInvId := .ofEq (cechComplexMap_comp_cechProdRetraction P Y W)
  homotopyInvHomId := (Homotopy.ofEq (cechProdRetraction_comp_cechComplexMap P Y W)).trans <|
    ((cechComplexMapHomotopy _ _ (prodFamilyHom Y fun i ↦ Y ⨯ W i)).compRight _).trans
      (.ofEq (cechComplexMap_comp_cechProdRetraction P Y _))

/-- The forward map of `cechComplexProdHomotopyEquiv` is induced by the projections
`Y × W i ⟶ W i`. -/
@[simp]
theorem cechComplexProdHomotopyEquiv_hom :
    (cechComplexProdHomotopyEquiv P Y W).hom =
      cechComplexMap ((prod.functor.obj Y).op ⋙ P)
        (⟨id, fun i ↦ (prod.snd : Y ⨯ W i ⟶ W i)⟩ :
          FormalCoproduct.mk _ (fun i ↦ Y ⨯ W i) ⟶ FormalCoproduct.mk _ W) :=
  (rfl)

/-- The factor indexed by `a` of the inverse of `cechComplexProdHomotopyEquiv` is restriction of `P`
along `(y, x₀, …, xₙ) ↦ (y, (y, x₀), …, (y, xₙ))`, from `Y × W (a 0) × ⋯ × W (a n)` to the product
of `Y` and the objects `Y × W (a j)`. -/
@[reassoc]
theorem cechComplexProdHomotopyEquiv_inv_f_comp_cechXIso_hom_π (n : ℕ) (a : Fin (n + 1) → κ) :
    (cechComplexProdHomotopyEquiv P Y W).inv.f n ≫ (cechXIso W _ n).hom ≫ Pi.π _ a =
      (cechXIso (fun i ↦ Y ⨯ W i) ((prod.functor.obj Y).op ⋙ P) n).hom ≫ Pi.π _ a ≫
        P.map (prod.lift prod.fst (Pi.lift fun j ↦ prod.map (𝟙 Y) (Pi.π _ j)) :
          Y ⨯ ∏ᶜ (fun j ↦ W (a j)) ⟶ Y ⨯ ∏ᶜ fun j ↦ Y ⨯ W (a j)).op :=
  cechProdRetraction_f_π P Y W n a

/-- The inverse of `cechComplexProdHomotopyEquiv` is a retraction of the forward map: this composite
is equal to the identity, not only homotopic to it. -/
@[reassoc (attr := simp)]
theorem cechComplexProdHomotopyEquiv_hom_comp_inv :
    cechComplexMap ((prod.functor.obj Y).op ⋙ P)
        (⟨id, fun i ↦ (prod.snd : Y ⨯ W i ⟶ W i)⟩ :
          FormalCoproduct.mk _ (fun i ↦ Y ⨯ W i) ⟶ FormalCoproduct.mk _ W) ≫
      (cechComplexProdHomotopyEquiv P Y W).inv = 𝟙 _ :=
  cechComplexMap_comp_cechProdRetraction P Y W

variable {P} in
/-- The inverse of `cechComplexProdHomotopyEquiv` is natural in the presheaf. -/
@[reassoc]
theorem cechComplexProdHomotopyEquiv_inv_naturality {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) :
    (cechComplexFunctor fun i ↦ Y ⨯ W i).map (Functor.whiskerLeft (prod.functor.obj Y).op α) ≫
        (cechComplexProdHomotopyEquiv Q Y W).inv =
      (cechComplexProdHomotopyEquiv P Y W).inv ≫
        (cechComplexFunctor W).map (Functor.whiskerLeft (prod.functor.obj Y).op α) := by
  ext n : 1
  rw [← cancel_mono (cechXIso W _ n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc,
    cechComplexProdHomotopyEquiv_inv_f_comp_cechXIso_hom_π,
    cechComplexFunctor_map_f_comp_cechXIso_hom_π,
    cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc]
  -- the components of the whiskered transformation are those of `α` at the objects `Y × X`, by
  -- definition
  exact (_ ≫= _ ≫= (α.naturality _).symm).trans
    (cechComplexProdHomotopyEquiv_inv_f_comp_cechXIso_hom_π_assoc P Y W n a _).symm

end ProdFamily

variable [HasZeroObject A] [CategoryWithHomology A] {ι : Type w} (U : ι → C) {T : C}
  (hT : IsTerminal T) (P : Cᵒᵖ ⥤ A)

/-- **The Čech complex of a restricted presheaf.** If some member `U i₀` of the family receives a
morphism from `Y`, then the augmented Čech complex of the presheaf `P(Y × -)` for `U` is exact.
For `Y = T` this is `quasiIso_cechAugmentation_of_hom`; for an open cover of `T` and an open
`Y` contained in a member, it says that the cover restricted to `Y` is acyclic for `P`. -/
theorem quasiIso_cechAugmentation_prod_of_hom (Y : C) {i₀ : ι} (g : Y ⟶ U i₀) :
    QuasiIso (cechAugmentation U hT ((prod.functor.obj Y).op ⋙ P)) := by
  -- replacing a family `W` by `Y × W` does not change the exactness of the augmented Čech complex
  have key {κ : Type w} (W : κ → C) :
      QuasiIso (cechAugmentation (fun i ↦ Y ⨯ W i) hT ((prod.functor.obj Y).op ⋙ P)) ↔
        QuasiIso (cechAugmentation W hT ((prod.functor.obj Y).op ⋙ P)) := by
    have := (cechComplexProdHomotopyEquiv P Y W).quasiIso_hom
    rw [cechComplexProdHomotopyEquiv_hom] at this
    rw [← cechAugmentation_comp_cechComplexMap hT _ (prodFamilyHom Y W)]
    exact quasiIso_iff_comp_right _ _
  -- the families `Y × U` and `Y × T` map to each other, and replacing `Y × T` by `T` gives a
  -- family with `T` as a member
  rw [← key, quasiIso_cechAugmentation_congr hT _ (V := fun _ : PUnit.{w + 1} ↦ Y ⨯ T)
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ prod.map (𝟙 Y) (hT.from _)⟩
    ⟨fun _ ↦ i₀, fun _ ↦ prod.lift prod.fst (prod.fst ≫ g)⟩, key]
  exact quasiIso_cechAugmentation_of_hom _ hT _ (i₀ := PUnit.unit) (𝟙 T)

end TauCeti.CategoryTheory
