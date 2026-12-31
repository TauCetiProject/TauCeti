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
* `ModificationChain.bundleFunctorLeftLinear`: the functors `C ↦ E_j` are equivariant.
* `ModificationChain.restrictLeftLinear`: the functor `ModificationChain.restrict` is equivariant.
* `ModificationChain.pullbackActionIso`: compatibility with `ModificationChain.pullback`. It is
  natural in the line bundle and compatible with tensor products and the unit
  (`ModificationChain.pullbackActionIso_tensor`, `ModificationChain.pullbackActionIso_unit`).
* `ModificationChain.pullbackActionIsoOfCommSq`: the same for a line bundle on a base `X`, pulled
  back to the schemes of a commutative square over `v : X' ⟶ X`, with
  `ModificationChain.pullbackActionIsoOfCommSq_tensor` and
  `ModificationChain.pullbackActionIsoOfCommSq_unit`.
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

/-- The functor sending a chain to its `j`-th bundle is left-linear for the action of line bundles,
with identity lineators. -/
-- The `j`-th component of a morphism `L ⊙ₗ C ⟶ L ⊙ₗ C'`, or of a structure isomorphism of the
-- action, is that of the action on vector bundles, by definition. So naturality is
-- `φ ≫ 𝟙 = 𝟙 ≫ φ` and the coherence axioms compare a morphism with itself. The body is not exposed:
-- `bundleFunctor_μₗ` and `bundleFunctor_δₗ` describe the lineators.
@[no_expose]
instance bundleFunctorLeftLinear (j : Fin (k + 1)) :
    (bundleFunctor n U j).LeftLinear (InvertibleSheaf X) where
  μₗ L C := 𝟙 (L ⊙ₗ C.bundle j)
  δₗ L C := 𝟙 (L ⊙ₗ C.bundle j)
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _
  μₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity L M C := Category.comp_eq_comp_comp_of_eq_id rfl
    (actionHomRight_id L (M ⊙ₗ C.bundle j)) rfl rfl
  μₗ_unitality _ := (Category.id_comp _).symm
  δₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity L M C := Category.comp_eq_comp_comp_of_eq_id rfl rfl
    (actionHomRight_id L (M ⊙ₗ C.bundle j)) rfl
  δₗ_unitality_inv _ := (Category.comp_id _).symm

/-- The lineator `μₗ` of `bundleFunctor` is the identity. -/
@[simp]
lemma bundleFunctor_μₗ (j : Fin (k + 1)) (L : InvertibleSheaf X) (C : ModificationChain n U) :
    μₗ (bundleFunctor n U j) L C = 𝟙 (L ⊙ₗ C.bundle j) :=
  (rfl)

/-- The lineator `δₗ` of `bundleFunctor` is the identity. -/
@[simp]
lemma bundleFunctor_δₗ (j : Fin (k + 1)) (L : InvertibleSheaf X) (C : ModificationChain n U) :
    δₗ (bundleFunctor n U j) L C = 𝟙 (L ⊙ₗ C.bundle j) :=
  (rfl)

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
-- The body is not exposed: `restrict_μₗ_app` and `restrict_δₗ_app` describe the comparisons.
@[no_expose]
instance restrictLeftLinear (h : ∀ j, V j ≤ U j) :
    (restrict (n := n) h).LeftLinear (InvertibleSheaf X) where
  μₗ L C := (isoOfModificationEq _ _ _ (restrict_actionObj_modification_hom h L C)).inv
  δₗ L C := (isoOfModificationEq _ _ _ (restrict_actionObj_modification_hom h L C)).hom
  μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
  δₗ_comp_μₗ _ _ := Iso.hom_inv_id _
  -- On every bundle the comparisons are identities, by definition, so that naturality is
  -- `φ ≫ 𝟙 = 𝟙 ≫ φ` and the coherence axioms compare a morphism with itself.
  μₗ_naturality_left _ _ := hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := hom_ext fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity L M C := hom_ext fun j ↦
    Category.comp_eq_comp_comp_of_eq_id rfl
      (whiskerLeft_id ((InvertibleSheaf.toFiniteLocallyFree X).obj L) (M ⊙ₗ C.bundle j).obj) rfl rfl
  μₗ_unitality _ := hom_ext fun _ ↦ (Category.id_comp _).symm
  δₗ_naturality_left _ _ := hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := hom_ext fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity L M C := hom_ext fun j ↦
    Category.comp_eq_comp_comp_of_eq_id rfl rfl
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

/-- The comparison `pullbackActionIso` for `L ⊗ M` is the one for `L` at `M ⊙ₗ C`, followed by the
action of `g^* L` on the one for `M`, up to the associativity isomorphisms of the action and the
tensor comparison of `g^*`. -/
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

section CommSq

variable {P Q X' : Scheme.{u}} {g : P ⟶ Q} {q' : P ⟶ X'} {q : Q ⟶ X} {v : X' ⟶ X}
  {U : Fin k → Q.Opens} {W : Fin k → P.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (sq : CommSq g q' q v)

/-- For a commutative square `g ≫ q = q' ≫ v` and a line bundle `L` on `X`, pullback along `g` takes
tensoring with `q^* L` to tensoring with `q'^* v^* L`. -/
def pullbackActionIsoOfCommSq (L : InvertibleSheaf X) :
    actionLeft (ModificationChain n U) ((InvertibleSheaf.pullback q).obj L) ⋙ pullback g h ≅
      pullback g h ⋙ actionLeft (ModificationChain n W)
        ((InvertibleSheaf.pullback q').obj ((InvertibleSheaf.pullback v).obj L)) :=
  pullbackActionIso g h _ ≪≫ Functor.isoWhiskerLeft _
    ((curriedAction _ _).mapIso ((InvertibleSheaf.pullbackCompIsoOfEq sq.w).app L ≪≫
      (InvertibleSheaf.pullbackCompIsoOfEq (rfl : q' ≫ v = _)).symm.app L))

/-- The comparison `pullbackActionIsoOfCommSq` is `InvertibleSheaf.pullbackTensorIsoOfCommSq` on
every bundle. -/
@[simp]
lemma pullbackActionIsoOfCommSq_hom_app_app (L : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    ((pullbackActionIsoOfCommSq h sq L).hom.app C).app j =
      (InvertibleSheaf.pullbackTensorIsoOfCommSq sq L (C.bundle j).obj).hom := by
  rw [← InvertibleSheaf.pullbackLineBundleTensorIso_hom_comp_eq_pullbackTensorIsoOfCommSq_hom,
    pullbackActionIsoOfCommSq, Iso.trans_hom, NatTrans.comp_app, comp_app,
    pullbackActionIso_hom_app_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.mapIso_hom, curriedAction_map_app, actionHomLeft_app, Iso.trans_hom, Iso.app_hom,
    Iso.app_hom, Iso.symm_hom]
  -- The two sides differ in `(g^* C).bundle j`, which is `g^*` of `C.bundle j` by definition.
  rfl

/-- The inverse form of `pullbackActionIsoOfCommSq_hom_app_app`. -/
@[simp]
lemma pullbackActionIsoOfCommSq_inv_app_app (L : InvertibleSheaf X) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    ((pullbackActionIsoOfCommSq h sq L).inv.app C).app j =
      (InvertibleSheaf.pullbackTensorIsoOfCommSq sq L (C.bundle j).obj).inv :=
  -- Components of composites are composites, and those of the identity are identities, by
  -- definition (`comp_app`, `id_app`).
  (Iso.inv_ext ((congrArg (· ≫ _) (pullbackActionIsoOfCommSq_hom_app_app h sq L C j).symm).trans
    (congrArg (fun φ ↦ Hom.app φ j)
      (Iso.hom_inv_id_app (pullbackActionIsoOfCommSq h sq L) C)))).symm

/-- The comparison `pullbackActionIsoOfCommSq` is natural in the line bundle. -/
@[reassoc]
lemma pullbackActionIsoOfCommSq_hom_naturality {L M : InvertibleSheaf X} (u : L ⟶ M)
    (C : ModificationChain n U) :
    (pullback g h).map ((InvertibleSheaf.pullback q).map u ⊵ₗ C) ≫
        (pullbackActionIsoOfCommSq h sq M).hom.app C =
      (pullbackActionIsoOfCommSq h sq L).hom.app C ≫
        (InvertibleSheaf.pullback q').map ((InvertibleSheaf.pullback v).map u) ⊵ₗ
          (pullback g h).obj C :=
  -- As in `pullbackActionIso_hom_naturality`, with the components
  -- `pullbackActionIsoOfCommSq_hom_app_app`.
  hom_ext fun j ↦
    ((congrArg (_ ≫ ·) (pullbackActionIsoOfCommSq_hom_app_app h sq M C j)).trans
      (InvertibleSheaf.pullbackTensorIsoOfCommSq_hom_naturality_left sq u (C.bundle j).obj)).trans
        (congrArg (· ≫ _) (pullbackActionIsoOfCommSq_hom_app_app h sq L C j).symm)

/-- The comparison `pullbackActionIsoOfCommSq` is compatible with tensor products of line
bundles. -/
lemma pullbackActionIsoOfCommSq_tensor (L M : InvertibleSheaf X) (C : ModificationChain n U) :
    (pullbackActionIsoOfCommSq h sq (L ⊗ M)).hom.app C ≫
        (InvertibleSheaf.pullback q').map (δ (InvertibleSheaf.pullback v) L M) ⊵ₗ _ ≫
          δ (InvertibleSheaf.pullback q') _ _ ⊵ₗ (pullback g h).obj C ≫ (αₗ _ _ _).hom =
      (pullback g h).map (δ (InvertibleSheaf.pullback q) L M ⊵ₗ C ≫ (αₗ _ _ C).hom) ≫
        (pullbackActionIsoOfCommSq h sq L).hom.app ((InvertibleSheaf.pullback q).obj M ⊙ₗ C) ≫
          (InvertibleSheaf.pullback q').obj ((InvertibleSheaf.pullback v).obj L) ⊴ₗ
            (pullbackActionIsoOfCommSq h sq M).hom.app C :=
  hom_ext fun j ↦ by
    have e (L : InvertibleSheaf X) (C : ModificationChain n U) :=
      pullbackActionIsoOfCommSq_hom_app_app h sq L C j
    have h' := InvertibleSheaf.pullbackTensorIsoOfCommSq_tensor sq L M (C.bundle j).obj
    rw [comp_δ (InvertibleSheaf.pullback q), comp_δ (InvertibleSheaf.pullback q'),
      InvertibleSheaf.toFiniteLocallyFree_δ, InvertibleSheaf.toFiniteLocallyFree_δ,
      Category.comp_id, Category.comp_id] at h'
    -- As in `pullbackActionIso_tensor`, the components of a composite are composites, by
    -- definition.
    exact (congrArg₂ (· ≫ ·) (e (L ⊗ M) C) (congrArg₂ (· ≫ ·) (actionHomLeft_app _ _ j)
      (congrArg₂ (· ≫ ·) (actionHomLeft_app _ _ j) (actionAssocIso_hom_app _ _ _ j)))).trans <|
        h'.trans (congrArg₂ (· ≫ ·) (congrArg (FiniteLocallyFreeSheaf.pullback g).map
          (congrArg₂ (· ≫ ·) (actionHomLeft_app _ C j) (actionAssocIso_hom_app _ _ C j)))
            (congrArg₂ (· ≫ ·) (e L _) (congrArg (_ ◁ ·) (e M C)))).symm

/-- The comparison `pullbackActionIsoOfCommSq` is compatible with the action of the trivial line
bundle. -/
lemma pullbackActionIsoOfCommSq_unit (C : ModificationChain n U) :
    (pullbackActionIsoOfCommSq h sq (𝟙_ (InvertibleSheaf X))).hom.app C ≫
        (InvertibleSheaf.pullback q').map (η (InvertibleSheaf.pullback v)) ⊵ₗ _ ≫
          η (InvertibleSheaf.pullback q') ⊵ₗ (pullback g h).obj C ≫ (λₗ _).hom =
      (pullback g h).map (η (InvertibleSheaf.pullback q) ⊵ₗ C ≫ (λₗ C).hom) :=
  hom_ext fun j ↦ by
    have h' := InvertibleSheaf.pullbackTensorIsoOfCommSq_unit sq (C.bundle j).obj
    rw [comp_η (InvertibleSheaf.pullback q), comp_η (InvertibleSheaf.pullback q'),
      InvertibleSheaf.toFiniteLocallyFree_η, InvertibleSheaf.toFiniteLocallyFree_η,
      Category.comp_id, Category.comp_id] at h'
    -- As in `pullbackActionIsoOfCommSq_tensor`.
    exact (congrArg₂ (· ≫ ·) (pullbackActionIsoOfCommSq_hom_app_app h sq _ C j)
      (congrArg₂ (· ≫ ·) (actionHomLeft_app _ _ j)
        (congrArg₂ (· ≫ ·) (actionHomLeft_app _ _ j) (actionUnitIso_hom_app _ j)))).trans <|
          h'.trans (congrArg (FiniteLocallyFreeSheaf.pullback g).map
            (congrArg₂ (· ≫ ·) (actionHomLeft_app _ C j) (actionUnitIso_hom_app C j))).symm

end CommSq

end Functoriality

end ModificationChain

end

end TauCeti.AlgebraicGeometry
