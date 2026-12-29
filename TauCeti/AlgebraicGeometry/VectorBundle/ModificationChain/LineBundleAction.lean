/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LineBundleAction
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic

/-!
# Line bundles act on chains of modifications by tensoring

Let `E₀ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles of rank `n` on a scheme `X`, with
`j`-th modification an isomorphism over the open `U_j`. Tensoring all bundles and modifications with
a line bundle `L` gives a chain `L ⊗ E₀ ⤳ ⋯ ⤳ L ⊗ E_k` over the same opens. This file proves that
it defines an action of the monoidal category `InvertibleSheaf X` on `ModificationChain n U`, and
that the action commutes with shrinking the opens and with pullback.

## Main declarations

* The instance `MonoidalLeftAction (InvertibleSheaf X) (ModificationChain n U)`.
* `ModificationChain.restrictActionIso`: compatibility with `ModificationChain.restrict`.
* `ModificationChain.pullbackActionIso`: compatibility with `ModificationChain.pullback`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X Y : Scheme.{u}} {n k : ℕ}

namespace ModificationChain

variable {U V : Fin k → X.Opens}

/-- Line bundles act on chains of modifications by tensoring the bundles and the modifications:
`L ⊙ₗ (E₀ ⤳ ⋯ ⤳ E_k)` is `L ⊗ E₀ ⤳ ⋯ ⤳ L ⊗ E_k`. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (ModificationChain n U) where
  actionObj L C := {
    bundle j := L ⊙ₗ C.bundle j
    modification j :=
      tensorOpenIso ((InvertibleSheaf.toFiniteLocallyFree X).obj L) (C.modification j) }
  actionHomLeft f C := {
    app j := f ⊵ₗ (C.bundle j).obj
    comm _ := by
      rw [tensorOpenIso_hom, tensorOpenIso_hom, actionHomLeft_eq, actionHomLeft_eq]
      exact (map_whiskerRight_comp_tensorOpenHom _ _).symm }
  actionHomRight L C D φ := {
    app j := L ⊴ₗ φ.app j
    comm j := by
      have h := congrArg (tensorOpenHom ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) (φ.comm j)
      rw [tensorOpenHom_comp, tensorOpenHom_comp, tensorOpenHom_map, tensorOpenHom_map] at h
      rw [tensorOpenIso_hom, tensorOpenIso_hom, actionHomRight_eq, actionHomRight_eq]
      exact h }
  actionAssocIso L M C := isoMk (fun j ↦ αₗ L M (C.bundle j).obj) fun j ↦ by
    rw [actionAssocIso_eq, actionAssocIso_eq, tensorOpenIso_hom, tensorOpenIso_hom,
      tensorOpenIso_hom]
    exact tensorOpenHom_tensor _ _ _
  actionUnitIso C := isoMk (fun j ↦ λₗ (C.bundle j).obj) fun j ↦ by
    rw [actionUnitIso_eq, actionUnitIso_eq, tensorOpenIso_hom]
    exact tensorOpenHom_unit _
  -- On every bundle these are the axioms of the action on finite locally free sheaves.
  actionHom_def _ _ := rfl
  actionHomRight_id L _ := hom_ext fun _ ↦ actionHomRight_id L _
  id_actionHomLeft L _ := hom_ext fun _ ↦ id_actionHomLeft L _
  actionHom_comp f g φ ψ := hom_ext fun j ↦ actionHom_comp f g (φ.app j) (ψ.app j)
  actionAssocIso_hom_naturality f g φ :=
    hom_ext fun j ↦ actionAssocIso_hom_naturality f g (φ.app j)
  actionUnitIso_hom_naturality φ := hom_ext fun j ↦ actionUnitIso_hom_naturality (φ.app j)
  whiskerLeft_actionHomLeft L _ _ f _ := hom_ext fun _ ↦ whiskerLeft_actionHomLeft L f _
  whiskerRight_actionHomLeft L f _ := hom_ext fun _ ↦ whiskerRight_actionHomLeft L f _
  associator_actionHom L M N _ := hom_ext fun _ ↦ associator_actionHom L M N _
  leftUnitor_actionHom L _ := hom_ext fun _ ↦ leftUnitor_actionHom L _
  rightUnitor_actionHom L _ := hom_ext fun _ ↦ rightUnitor_actionHom L _

/-- The bundles of `L ⊙ₗ C` are the tensor products of `L` with the bundles of `C`. -/
@[simp]
lemma actionObj_bundle (L : InvertibleSheaf X) (C : ModificationChain n U) (j : Fin (k + 1)) :
    (L ⊙ₗ C).bundle j = L ⊙ₗ C.bundle j :=
  (rfl)

/-- The modifications of `L ⊙ₗ C` are those of `C`, tensored with `L`. -/
@[simp]
lemma actionObj_modification (L : InvertibleSheaf X) (C : ModificationChain n U) (j : Fin k) :
    (L ⊙ₗ C).modification j =
      tensorOpenIso ((InvertibleSheaf.toFiniteLocallyFree X).obj L) (C.modification j) :=
  (rfl)

/-- A morphism of line bundles acts by tensoring with every bundle. -/
@[simp]
lemma actionHomLeft_app {L M : InvertibleSheaf X} (f : L ⟶ M) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    (f ⊵ₗ C).app j = (InvertibleSheaf.toFiniteLocallyFree X).map f ▷ (C.bundle j).obj :=
  (rfl)

/-- A line bundle acts on a morphism of chains by tensoring its components. -/
@[simp]
lemma actionHomRight_app (L : InvertibleSheaf X) {C D : ModificationChain n U} (φ : C ⟶ D)
    (j : Fin (k + 1)) :
    (L ⊴ₗ φ).app j = (InvertibleSheaf.toFiniteLocallyFree X).obj L ◁ φ.app j :=
  (rfl)

/-- The associativity isomorphism of the action is the associator at every bundle. -/
@[simp]
lemma actionAssocIso_hom_app (L M : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    (αₗ L M C).hom.app j = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) (C.bundle j).obj).hom :=
  congrArg Iso.hom (actionAssocIso_eq L M (C.bundle j).obj)

/-- The inverse of the associativity isomorphism is the inverse associator at every bundle. -/
@[simp]
lemma actionAssocIso_inv_app (L M : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    (αₗ L M C).inv.app j = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) (C.bundle j).obj).inv :=
  congrArg Iso.inv (actionAssocIso_eq L M (C.bundle j).obj)

/-- The unit isomorphism of the action is the left unitor at every bundle. -/
@[simp]
lemma actionUnitIso_hom_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (λₗ[InvertibleSheaf X] C).hom.app j = (λ_ (C.bundle j).obj).hom :=
  congrArg Iso.hom (actionUnitIso_eq (C.bundle j).obj)

/-- The inverse of the unit isomorphism is the inverse left unitor at every bundle. -/
@[simp]
lemma actionUnitIso_inv_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (λₗ[InvertibleSheaf X] C).inv.app j = (λ_ (C.bundle j).obj).inv :=
  congrArg Iso.inv (actionUnitIso_eq (C.bundle j).obj)

section Functoriality

/-- Changing the opens of a chain by restriction commutes with tensoring by line bundles. -/
def restrictActionIso (h : ∀ j, V j ≤ U j) (L : InvertibleSheaf X) :
    actionLeft (ModificationChain n U) L ⋙ restrict h ≅
      restrict h ⋙ actionLeft (ModificationChain n V) L :=
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ _ fun j ↦ by
    have := restrictOpenHom_tensorOpenHom (h j) ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      (C.modification j).hom
    rw [← tensorOpenIso_hom] at this
    -- The bundles and modifications of both chains are those of `this`, by definition.
    exact this.trans (tensorOpenIso_hom _ (((restrict h).obj C).modification j)).symm)

/-- The comparison `restrictActionIso` is the identity on every bundle. -/
@[simp]
lemma restrictActionIso_hom_app_app (h : ∀ j, V j ≤ U j) (L : InvertibleSheaf X)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictActionIso h L).hom.app C).app j = 𝟙 (L ⊙ₗ C.bundle j).obj :=
  (rfl)

/-- The inverse of `restrictActionIso` is the identity on every bundle. -/
@[simp]
lemma restrictActionIso_inv_app_app (h : ∀ j, V j ≤ U j) (L : InvertibleSheaf X)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictActionIso h L).inv.app C).app j = 𝟙 (L ⊙ₗ C.bundle j).obj :=
  (rfl)

/-- `pullbackOpenHom_tensorOpenHom` for tensoring an isomorphism `e` with a line bundle, with the
pullback of the line bundle taken as a line bundle. The isomorphism `e'` is the pullback of `e`. -/
private lemma pullbackOpenHom_tensorOpenIso_lineBundle (g : Y ⟶ X) {U : X.Opens} {W : Y.Opens}
    (h : W ≤ g ⁻¹ᵁ U) (L : InvertibleSheaf X) {E F : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback (ι U)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (ι U)).obj F)
    (e' : (FiniteLocallyFreeSheaf.pullback (ι W)).obj ((FiniteLocallyFreeSheaf.pullback g).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj ((FiniteLocallyFreeSheaf.pullback g).obj F))
    (he : e'.hom = pullbackOpenHom g h e.hom) :
    pullbackOpenHom g h (tensorOpenIso ((InvertibleSheaf.toFiniteLocallyFree X).obj L) e).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι W)).map (pullbackLineBundleTensorIso g L F).hom =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (pullbackLineBundleTensorIso g L E).hom ≫
        (tensorOpenIso ((InvertibleSheaf.toFiniteLocallyFree Y).obj
          ((InvertibleSheaf.pullback g).obj L)) e').hom := by
  rw [tensorOpenIso_hom, tensorOpenIso_hom, he, pullbackLineBundleTensorIso_hom,
    pullbackLineBundleTensorIso_hom, Functor.map_comp, Functor.map_comp, Category.assoc,
    pullbackOpenHom_tensorOpenHom_assoc, map_whiskerRight_comp_tensorOpenHom]

/-- Pullback along `g` takes tensoring with `L` to tensoring with `g^* L`. -/
def pullbackActionIso (g : Y ⟶ X) {W : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (L : InvertibleSheaf X) :
    actionLeft (ModificationChain n U) L ⋙ pullback g h ≅
      pullback g h ⋙ actionLeft (ModificationChain n W) ((InvertibleSheaf.pullback g).obj L) :=
  NatIso.ofComponents (fun C ↦ isoMk
      (fun j ↦ pullbackLineBundleTensorIso g L (C.bundle j).obj) fun j ↦
      -- The bundles and modifications of both chains are those of the lemma, by definition.
      pullbackOpenHom_tensorOpenIso_lineBundle g (h j) L (C.modification j) _
        (pullback_obj_modification_hom g h C j))
    fun φ ↦ hom_ext fun j ↦ pullbackLineBundleTensorIso_hom_naturality_right g L (φ.app j)

/-- The comparison `pullbackActionIso` is `pullbackLineBundleTensorIso` on every bundle. -/
@[simp]
lemma pullbackActionIso_hom_app_app (g : Y ⟶ X) {W : Fin k → Y.Opens}
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (L : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    ((pullbackActionIso g h L).hom.app C).app j =
      (pullbackLineBundleTensorIso g L (C.bundle j).obj).hom :=
  (rfl)

/-- The inverse of `pullbackActionIso` is that of `pullbackLineBundleTensorIso` on every bundle. -/
@[simp]
lemma pullbackActionIso_inv_app_app (g : Y ⟶ X) {W : Fin k → Y.Opens}
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (L : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    ((pullbackActionIso g h L).inv.app C).app j =
      (pullbackLineBundleTensorIso g L (C.bundle j).obj).inv :=
  (rfl)

/-- The comparison `pullbackActionIso` is natural in the line bundle. -/
@[reassoc]
lemma pullbackActionIso_hom_naturality (g : Y ⟶ X) {W : Fin k → Y.Opens}
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) {L M : InvertibleSheaf X} (u : L ⟶ M)
    (C : ModificationChain n U) :
    (pullback g h).map (u ⊵ₗ C) ≫ (pullbackActionIso g h M).hom.app C =
      (pullbackActionIso g h L).hom.app C ≫
        (InvertibleSheaf.pullback g).map u ⊵ₗ (pullback g h).obj C :=
  hom_ext fun j ↦ pullbackLineBundleTensorIso_hom_naturality_left g u (C.bundle j).obj

end Functoriality

end ModificationChain

end

end TauCeti.AlgebraicGeometry
