/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LineBundleAction
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic
import TauCeti.CategoryTheory.Category.Basic

/-!
# Line bundles act on chains of modifications by tensoring

Let `E₀ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles of rank `n` on a scheme `X`, with
`j`-th modification an isomorphism over the open `U_j`. Tensoring all bundles and modifications with
a line bundle `L` gives a chain `L ⊗ E₀ ⤳ ⋯ ⤳ L ⊗ E_k` over the same opens. This file proves that
it defines an action of the monoidal category `InvertibleSheaf X` on `ModificationChain n U`, and
that the action commutes with shrinking the opens and with pullback, compatibly with the
associativity and unit isomorphisms of the actions.

## Main declarations

* The instance `MonoidalLeftAction (InvertibleSheaf X) (ModificationChain n U)`.
* `ModificationChain.restrictLeftLinear`: the functor `ModificationChain.restrict` is equivariant.
* `ModificationChain.pullbackActionIso`: compatibility with `ModificationChain.pullback`. It is
  natural in the line bundle and compatible with tensor products and the unit
  (`ModificationChain.pullbackActionIso_tensor`, `ModificationChain.pullbackActionIso_unit`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.OplaxMonoidal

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
  -- In each `exact` of the data fields, the finite locally free sheaf underlying `L ⊙ₗ C.bundle j`
  -- is `L ⊗ C.bundle j`, by definition (`FixedRank.actionObj_obj`).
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

/-- The modifications of a constant chain, tensored with a line bundle, are identities. -/
lemma actionObj_const_modification_hom (L : InvertibleSheaf X) (V : FixedRank X n) (j : Fin k) :
    ((L ⊙ₗ (const n U).obj V).modification j).hom =
      𝟙 ((FiniteLocallyFreeSheaf.pullback (ι (U j))).obj (L ⊙ₗ V).obj) := by
  rw [actionObj_modification, tensorOpenIso_hom, const_obj_modification, Iso.refl_hom]
  -- The bundles of a constant chain are the given bundle, by definition (`const_obj_bundle`).
  exact tensorOpenHom_id _ _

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

/-! In the proofs of the next four lemmas, the structure isomorphisms of the action are given by
`isoMk`, by definition of the action. -/

/-- The associativity isomorphism of the action is the associator at every bundle. -/
@[simp]
lemma actionAssocIso_hom_app (L M : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    (αₗ L M C).hom.app j = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) (C.bundle j).obj).hom :=
  (isoMk_hom_app _ _ j).trans (congrArg Iso.hom (actionAssocIso_eq L M (C.bundle j).obj))

/-- The inverse of the associativity isomorphism is the inverse associator at every bundle. -/
@[simp]
lemma actionAssocIso_inv_app (L M : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    (αₗ L M C).inv.app j = (α_ ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M) (C.bundle j).obj).inv :=
  (isoMk_inv_app _ _ j).trans (congrArg Iso.inv (actionAssocIso_eq L M (C.bundle j).obj))

/-- The unit isomorphism of the action is the left unitor at every bundle. -/
@[simp]
lemma actionUnitIso_hom_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (λₗ[InvertibleSheaf X] C).hom.app j = (λ_ (C.bundle j).obj).hom :=
  (isoMk_hom_app _ _ j).trans (congrArg Iso.hom (actionUnitIso_eq (C.bundle j).obj))

/-- The inverse of the unit isomorphism is the inverse left unitor at every bundle. -/
@[simp]
lemma actionUnitIso_inv_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (λₗ[InvertibleSheaf X] C).inv.app j = (λ_ (C.bundle j).obj).inv :=
  (isoMk_inv_app _ _ j).trans (congrArg Iso.inv (actionUnitIso_eq (C.bundle j).obj))

section Functoriality

/-- The modifications of `restrict h (L ⊙ₗ C)` and of `L ⊙ₗ restrict h C` agree. -/
private lemma restrict_actionObj_modification_hom (h : ∀ j, V j ≤ U j) (L : InvertibleSheaf X)
    (C : ModificationChain n U) (j : Fin k) :
    (((restrict h).obj (L ⊙ₗ C)).modification j).hom =
      ((L ⊙ₗ (restrict h).obj C).modification j).hom := by
  have := restrictOpenHom_tensorOpenHom (h j) ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
    (C.modification j).hom
  rw [← tensorOpenIso_hom] at this
  -- The bundles and modifications of both chains are those of `this`, by definition.
  exact this.trans (tensorOpenIso_hom _ (((restrict h).obj C).modification j)).symm

/-- Changing the opens of a chain by restriction is equivariant for the action of line bundles. The
comparisons between `L ⊙ₗ restrict h C` and `restrict h (L ⊙ₗ C)` are identities on every bundle. -/
instance restrictLeftLinear (h : ∀ j, V j ≤ U j) :
    (restrict (n := n) h).LeftLinear (InvertibleSheaf X) where
  -- Some proofs are `by` blocks because this body is exposed and they use a private lemma or a
  -- lemma from a private import.
  μₗ L C := (isoOfModificationEq _ _ _ (by exact restrict_actionObj_modification_hom h L C)).inv
  δₗ L C := (isoOfModificationEq _ _ _ (by exact restrict_actionObj_modification_hom h L C)).hom
  μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
  δₗ_comp_μₗ _ _ := Iso.hom_inv_id _
  -- On every bundle the comparisons are identities, by definition, so that naturality is
  -- `φ ≫ 𝟙 = 𝟙 ≫ φ` and the coherence axioms compare a morphism with itself.
  μₗ_naturality_left _ _ := hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := hom_ext fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity L M C := hom_ext fun j ↦ by
    exact Category.comp_eq_comp_comp_of_eq_id rfl
      (whiskerLeft_id ((InvertibleSheaf.toFiniteLocallyFree X).obj L) (M ⊙ₗ C.bundle j).obj) rfl rfl
  μₗ_unitality _ := hom_ext fun _ ↦ (Category.id_comp _).symm
  δₗ_naturality_left _ _ := hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := hom_ext fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity L M C := hom_ext fun j ↦ by
    exact Category.comp_eq_comp_comp_of_eq_id rfl rfl
      (whiskerLeft_id ((InvertibleSheaf.toFiniteLocallyFree X).obj L) (M ⊙ₗ C.bundle j).obj) rfl
  δₗ_unitality_inv _ := hom_ext fun _ ↦ (Category.comp_id _).symm

/-- The comparison `L ⊙ₗ restrict h C ⟶ restrict h (L ⊙ₗ C)` is the identity on every bundle. -/
@[simp]
lemma restrict_μₗ_app (h : ∀ j, V j ≤ U j) (L : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) : (μₗ (restrict h) L C).app j = 𝟙 (L ⊙ₗ C.bundle j).obj :=
  (rfl)

/-- The comparison `restrict h (L ⊙ₗ C) ⟶ L ⊙ₗ restrict h C` is the identity on every bundle. -/
@[simp]
lemma restrict_δₗ_app (h : ∀ j, V j ≤ U j) (L : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) : (δₗ (restrict h) L C).app j = 𝟙 (L ⊙ₗ C.bundle j).obj :=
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
    fun φ ↦ hom_ext fun j ↦
      -- The components of both composites are those of the lemma, by definition (`comp_app`,
      -- `isoMk_hom_app`, `pullback_map_app`, `actionHomRight_app`).
      pullbackLineBundleTensorIso_hom_naturality_right g L (φ.app j)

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
  -- The components of both composites are those of the lemma, by definition (`comp_app`,
  -- `pullback_map_app`, `actionHomLeft_app`, `pullbackActionIso_hom_app_app`). These lemmas do not
  -- rewrite here, because the source of `pullbackActionIso` is a value of a composite functor.
  hom_ext fun j ↦ pullbackLineBundleTensorIso_hom_naturality_left g u (C.bundle j).obj

/-- The comparison `pullbackActionIso` for `L ⊗ M` is the one for `M` followed by the one for `L`,
up to the associativity isomorphisms of the action and the tensor comparison of `g^*`. -/
lemma pullbackActionIso_tensor (g : Y ⟶ X) {W : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (L M : InvertibleSheaf X) (C : ModificationChain n U) :
    (pullbackActionIso g h (L ⊗ M)).hom.app C ≫
        δ (InvertibleSheaf.pullback g) L M ⊵ₗ (pullback g h).obj C ≫ (αₗ _ _ _).hom =
      (pullback g h).map (αₗ L M C).hom ≫ (pullbackActionIso g h L).hom.app (M ⊙ₗ C) ≫
        (InvertibleSheaf.pullback g).obj L ⊴ₗ (pullbackActionIso g h M).hom.app C :=
  -- The components of a composite are composites, and those of `pullbackActionIso` are
  -- `pullbackLineBundleTensorIso`, by definition.
  hom_ext fun j ↦
    (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (actionHomLeft_app _ _ j)
      (actionAssocIso_hom_app _ _ _ j))).trans <|
      (pullbackLineBundleTensorIso_tensor g L M (C.bundle j).obj).trans <|
        congrArg (· ≫ _) (congrArg (FiniteLocallyFreeSheaf.pullback g).map
          (actionAssocIso_hom_app L M C j).symm)

/-- The comparison `pullbackActionIso` for the trivial line bundle is the identity, up to the unit
isomorphisms of the action and the unit comparison of `g^*`. -/
lemma pullbackActionIso_unit (g : Y ⟶ X) {W : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : ModificationChain n U) :
    (pullbackActionIso g h (𝟙_ (InvertibleSheaf X))).hom.app C ≫
        η (InvertibleSheaf.pullback g) ⊵ₗ (pullback g h).obj C ≫ (λₗ _).hom =
      (pullback g h).map (λₗ C).hom :=
  -- As in `pullbackActionIso_tensor`.
  hom_ext fun j ↦
    (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (actionHomLeft_app _ _ j)
      (actionUnitIso_hom_app _ j))).trans <|
      (pullbackLineBundleTensorIso_unit g (C.bundle j).obj).trans <|
        congrArg (FiniteLocallyFreeSheaf.pullback g).map (actionUnitIso_hom_app C j).symm

end Functoriality

end ModificationChain

end

end TauCeti.AlgebraicGeometry
