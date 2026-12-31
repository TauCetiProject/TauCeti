/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.VectorBundle
public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.LineBundleAction.Basic

/-!
# Pullback of shtukas and the action of line bundles

Let `X` and `X'` be schemes over a finite field `k`, let `S` and `S'` be `k`-schemes, and let
`Φ : S' × X' ⟶ S × X` be a morphism which is compatible with the partial Frobenii and lies over a
morphism `v : X' ⟶ X`. Pullback along `Φ` carries global shtukas over `S` on `X` to global shtukas
over `S'` on `X'` (`GlobalShtuka.pullback`). This file proves that it is equivariant for the action
of line bundles by tensoring: `Φ^* (L ⊙ₗ E) ≅ v^* L ⊙ₗ Φ^* E`. The two cases of interest are base
change along `S' ⟶ S`, where `v` is the identity, and restriction to a level `N ⟶ X`, where `S'` is
`S`.

If `v^* L` is trivialized, that is, if `L` is a rigidified line bundle for `v`, then `Φ^* (L ⊙ₗ E)`
is isomorphic to `Φ^* E`. This is how line bundles act on level structures, in
`TauCeti/AlgebraicGeometry/Shtuka/Global/LineBundleAction/Level.lean`.

## Main declarations

* `GlobalShtuka.pullbackActionIso`: the isomorphism `Φ^* (L ⊙ₗ E) ≅ v^* L ⊙ₗ Φ^* E`. It is natural
  in `L` and `E` and compatible with tensor products and the trivial line bundle
  (`pullbackActionIso_tensor`, `pullbackActionIso_unit`).
* `GlobalShtuka.pullbackRigidifiedActionIso`: the isomorphism `Φ^* (P ⊙ₗ E) ≅ Φ^* E` for a
  rigidified line bundle `P`, with the corresponding properties.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {I : Type w} {I' : Type w'} [Fintype I] [Fintype I'] {m : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ} {c : I → Fin m} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f')}
  {Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f}
  {hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha}
  {v : X' ⟶ X}

variable (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)
  (sq : CommSq Φ (pullback.snd S'.hom f') (pullback.snd S.hom f) v)

/-- The isomorphism `pullbackActionIso` on the underlying chains of modifications. -/
private def pullbackActionChainIso (L : InvertibleSheaf X) :
    actionLeft (ModificationChain n (legsCompl c x))
        ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) ⋙ ModificationChain.pullback Φ h ≅
      ModificationChain.pullback Φ h ⋙ actionLeft (ModificationChain n (legsCompl c' x'))
        ((InvertibleSheaf.pullback (pullback.snd S'.hom f')).obj
          ((InvertibleSheaf.pullback v).obj L)) :=
  ModificationChain.pullbackActionIso Φ h _ ≪≫ Functor.isoWhiskerLeft _
    ((curriedAction _ _).mapIso ((InvertibleSheaf.pullbackCompIsoOfEq sq.w).app L ≪≫
      (InvertibleSheaf.pullbackCompIsoOfEq (rfl : pullback.snd S'.hom f' ≫ v = _)).symm.app L))

private theorem pullbackActionChainIso_hom_app_app (L : InvertibleSheaf X)
    (C : ModificationChain n (legsCompl c x)) (j : Fin (m + 1)) :
    ((pullbackActionChainIso h sq L).hom.app C).app j =
      (InvertibleSheaf.pullbackTensorIsoOfCommSq sq L (C.bundle j).obj).hom :=
  (congrArg₂ (· ≫ ·) (ModificationChain.pullbackActionIso_hom_app_app Φ h _ C j)
    (ModificationChain.actionHomLeft_app _ _ j)).trans
      (InvertibleSheaf.pullbackLineBundleTensorIso_hom_comp_pullbackCompIsoOfEq sq L
        (C.bundle j).obj)

/-! The lemmas below are checked on the bundles, where they are lemmas on finite locally free
sheaves. In the final steps the bundles of `Φ^* E` and `L ⊙ₗ E` are unfolded: they are `Φ^* E_j` and
`L_S ⊗ E_j` by definition. -/

variable (hΦ) in
/-- **Pullback of shtukas is equivariant** for the action of line bundles. Let `Φ : S' × X' ⟶ S × X`
be a morphism over `v : X' ⟶ X` which is compatible with the partial Frobenii. Then the pullback of
`L ⊙ₗ E` along `Φ` is `v^* L ⊙ₗ Φ^* E`. -/
def pullbackActionIso (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (GlobalShtuka.pullback Φ hΦ h).obj (L ⊙ₗ E) ≅
      (InvertibleSheaf.pullback v).obj L ⊙ₗ (GlobalShtuka.pullback Φ hΦ h).obj E :=
  isoMk ((pullbackActionChainIso h sq L).app E.chain) <| by
    rw [Iso.app_hom, pullbackActionChainIso_hom_app_app, pullbackActionChainIso_hom_app_app,
      pullback_obj_frobeniusIso, actionObj_frobeniusIso, actionObj_frobeniusIso,
      pullback_obj_frobeniusIso]
    exact (InvertibleSheaf.pullbackTensorIsoOfCommSq_hom_prism sq sq
      (partialFrobenius_fst (IsPullback.of_hasPullback S'.hom f').flip ha)
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) ⟨hΦ⟩ L E.frobeniusIso).symm

/-- On bundles, `pullbackActionIso` is `InvertibleSheaf.pullbackTensorIsoOfCommSq`. -/
@[simp]
theorem pullbackActionIso_hom_hom_hom_app (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (pullbackActionIso hΦ h sq L E).hom.hom.hom.app j =
      (InvertibleSheaf.pullbackTensorIsoOfCommSq sq L (E.chain.bundle j).obj).hom :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)).trans
    (pullbackActionChainIso_hom_app_app h sq L E.chain j)

/-- The inverse form of `pullbackActionIso_hom_hom_hom_app`. -/
@[simp]
theorem pullbackActionIso_inv_hom_hom_app (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (pullbackActionIso hΦ h sq L E).inv.hom.hom.app j =
      (InvertibleSheaf.pullbackTensorIsoOfCommSq sq L (E.chain.bundle j).obj).inv := by
  -- The bundle in position `j` is a functor of the shtuka, so it is enough to compare the inverses.
  let b := (forget _ _ _ _ ⋙ ModificationChain.bundleFunctor n _ j ⋙
    FixedRank.toFiniteLocallyFree _ n).mapIso (pullbackActionIso hΦ h sq L E)
  have hb : b.hom = _ := pullbackActionIso_hom_hom_hom_app h sq L E j
  exact congrArg Iso.inv (Iso.ext hb)

/-- The isomorphism `pullbackActionIso` is natural in the shtuka. -/
@[reassoc]
theorem pullbackActionIso_hom_naturality_right (L : InvertibleSheaf X)
    {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (GlobalShtuka.pullback Φ hΦ h).map (L ⊴ₗ φ) ≫ (pullbackActionIso hΦ h sq L F).hom =
      (pullbackActionIso hΦ h sq L E).hom ≫
        (InvertibleSheaf.pullback v).obj L ⊴ₗ (GlobalShtuka.pullback Φ hΦ h).map φ :=
  hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, pullbackActionIso_hom_hom_hom_app, actionHomRight_hom_hom,
      pullback_map_hom_hom]
    exact InvertibleSheaf.pullbackTensorIsoOfCommSq_hom_naturality_right sq L _

/-- The isomorphism `pullbackActionIso` is natural in the line bundle. -/
@[reassoc]
theorem pullbackActionIso_hom_naturality_left {L M : InvertibleSheaf X}
    (u : L ⟶ M) (E : GlobalShtuka ha c n x) :
    (GlobalShtuka.pullback Φ hΦ h).map (u ⊵ₗ E) ≫ (pullbackActionIso hΦ h sq M E).hom =
      (pullbackActionIso hΦ h sq L E).hom ≫
        (InvertibleSheaf.pullback v).map u ⊵ₗ (GlobalShtuka.pullback Φ hΦ h).obj E :=
  hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, pullbackActionIso_hom_hom_hom_app, actionHomLeft_hom_hom,
      pullback_map_hom_hom, ModificationChain.actionHomLeft_app]
    exact InvertibleSheaf.pullbackTensorIsoOfCommSq_hom_naturality_left sq u _

/-- The isomorphism `pullbackActionIso` is compatible with tensor products of line bundles. -/
theorem pullbackActionIso_tensor (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (pullbackActionIso hΦ h sq (L ⊗ M) E).hom ≫
        δ (InvertibleSheaf.pullback v) L M ⊵ₗ (GlobalShtuka.pullback Φ hΦ h).obj E ≫
          (αₗ _ _ _).hom =
      (GlobalShtuka.pullback Φ hΦ h).map (αₗ L M E).hom ≫
        (pullbackActionIso hΦ h sq L (M ⊙ₗ E)).hom ≫
          (InvertibleSheaf.pullback v).obj L ⊴ₗ (pullbackActionIso hΦ h sq M E).hom :=
  hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, pullbackActionIso_hom_hom_hom_app, actionHomLeft_hom_hom,
      pullback_map_hom_hom, ModificationChain.pullback_map_app, ModificationChain.actionHomLeft_app,
      actionAssocIso_hom_hom_hom_app, actionHomRight_hom_hom, ModificationChain.actionHomRight_app]
    exact InvertibleSheaf.pullbackTensorIsoOfCommSq_tensor sq L M _

/-- The isomorphism `pullbackActionIso` is compatible with the action of the trivial line bundle. -/
theorem pullbackActionIso_unit (E : GlobalShtuka ha c n x) :
    (pullbackActionIso hΦ h sq (𝟙_ (InvertibleSheaf X)) E).hom ≫
        η (InvertibleSheaf.pullback v) ⊵ₗ (GlobalShtuka.pullback Φ hΦ h).obj E ≫ (λₗ _).hom =
      (GlobalShtuka.pullback Φ hΦ h).map (λₗ E).hom :=
  hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, pullbackActionIso_hom_hom_hom_app, actionHomLeft_hom_hom,
      pullback_map_hom_hom, ModificationChain.pullback_map_app, ModificationChain.actionHomLeft_app,
      actionUnitIso_hom_hom_hom_app]
    exact InvertibleSheaf.pullbackTensorIsoOfCommSq_unit sq _

section Rigidified

/-! ### Rigidified line bundles

If `L` is trivialized along `v : X' ⟶ X`, then `v^* L ⊙ₗ Φ^* E` is `Φ^* E`. -/

variable (hΦ) in
/-- If `P` is a line bundle on `X` with a trivialization along `v : X' ⟶ X`, tensoring with `P` does
not change the pullback of a shtuka along a morphism `Φ : S' × X' ⟶ S × X` over `v`. -/
def pullbackRigidifiedActionIso (P : RigidifiedLineBundle v) (E : GlobalShtuka ha c n x) :
    (GlobalShtuka.pullback Φ hΦ h).obj (P.lineBundle ⊙ₗ E) ≅
      (GlobalShtuka.pullback Φ hΦ h).obj E :=
  pullbackActionIso hΦ h sq P.lineBundle E ≪≫
    (actionRight (InvertibleSheaf X') ((GlobalShtuka.pullback Φ hΦ h).obj E)).mapIso
      P.pullbackLineBundleIso ≪≫ λₗ _

variable (P : RigidifiedLineBundle v)

/-- On bundles, `pullbackRigidifiedActionIso` is `RigidifiedLineBundle.pullbackTensorIso`. -/
@[simp]
theorem pullbackRigidifiedActionIso_hom_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (pullbackRigidifiedActionIso hΦ h sq P E).hom.hom.hom.app j =
      (P.pullbackTensorIso sq (E.chain.bundle j).obj).hom := by
  -- The definition, with the functor `actionRight` unfolded.
  have h₁ : (pullbackRigidifiedActionIso hΦ h sq P E).hom =
      (pullbackActionIso hΦ h sq P.lineBundle E).hom ≫
        P.pullbackLineBundleIso.hom ⊵ₗ (GlobalShtuka.pullback Φ hΦ h).obj E ≫ (λₗ _).hom := rfl
  rw [h₁, ← P.pullbackTensorIsoOfCommSq_hom_comp]
  simp only [comp_hom_hom_app, pullbackActionIso_hom_hom_hom_app, actionHomLeft_hom_hom,
    ModificationChain.actionHomLeft_app, actionUnitIso_hom_hom_hom_app]
  -- The two sides differ in `(Φ^* E).chain.bundle j`, which is the pullback of `E.chain.bundle j`.
  rfl

/-- The inverse form of `pullbackRigidifiedActionIso_hom_hom_hom_app`. -/
@[simp]
theorem pullbackRigidifiedActionIso_inv_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (pullbackRigidifiedActionIso hΦ h sq P E).inv.hom.hom.app j =
      (P.pullbackTensorIso sq (E.chain.bundle j).obj).inv := by
  -- The bundle in position `j` is a functor of the shtuka, so it is enough to compare the inverses.
  let b := (forget _ _ _ _ ⋙ ModificationChain.bundleFunctor n _ j ⋙
    FixedRank.toFiniteLocallyFree _ n).mapIso (pullbackRigidifiedActionIso hΦ h sq P E)
  have hb : b.hom = _ := pullbackRigidifiedActionIso_hom_hom_hom_app h sq P E j
  exact congrArg Iso.inv (Iso.ext hb)

/-- The isomorphism `pullbackRigidifiedActionIso` is natural in the shtuka. -/
@[reassoc]
theorem pullbackRigidifiedActionIso_hom_naturality {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (GlobalShtuka.pullback Φ hΦ h).map (P.lineBundle ⊴ₗ φ) ≫
        (pullbackRigidifiedActionIso hΦ h sq P F).hom =
      (pullbackRigidifiedActionIso hΦ h sq P E).hom ≫ (GlobalShtuka.pullback Φ hΦ h).map φ :=
  hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, pullbackRigidifiedActionIso_hom_hom_hom_app,
      actionHomRight_hom_hom, pullback_map_hom_hom]
    exact P.pullbackTensorIso_hom_naturality sq _

/-- The isomorphism `pullbackRigidifiedActionIso` is natural in the rigidified line bundle. -/
@[reassoc]
theorem pullback_map_comp_pullbackRigidifiedActionIso_hom {P Q : RigidifiedLineBundle v}
    (e : RigidifiedIso P Q) (E : GlobalShtuka ha c n x) :
    (GlobalShtuka.pullback Φ hΦ h).map (ObjectProperty.homMk e.iso.hom ⊵ₗ E) ≫
        (pullbackRigidifiedActionIso hΦ h sq Q E).hom =
      (pullbackRigidifiedActionIso hΦ h sq P E).hom :=
  hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, pullbackRigidifiedActionIso_hom_hom_hom_app,
      actionHomLeft_hom_hom, pullback_map_hom_hom]
    exact RigidifiedLineBundle.pullback_map_whiskerRight_comp_pullbackTensorIso_hom sq e _

/-- For the canonically rigidified structure sheaf, `pullbackRigidifiedActionIso` is the pullback of
the isomorphism `𝒪 ⊙ₗ E ≅ E`. -/
theorem pullbackRigidifiedActionIso_trivial_hom (E : GlobalShtuka ha c n x) :
    (pullbackRigidifiedActionIso hΦ h sq (.trivial v) E).hom =
      (GlobalShtuka.pullback Φ hΦ h).map (λₗ[InvertibleSheaf X] E).hom :=
  hom_ext fun j ↦ by
    simp only [pullbackRigidifiedActionIso_hom_hom_hom_app, pullback_map_hom_hom]
    exact (RigidifiedLineBundle.pullbackTensorIso_trivial_hom sq _).trans
      (congrArg _ (actionUnitIso_hom_hom_hom_app E j).symm)

/-- For a tensor product of rigidified line bundles, `pullbackRigidifiedActionIso` removes the two
factors one after the other. -/
@[reassoc]
theorem pullbackRigidifiedActionIso_tensorProduct_hom (P Q : RigidifiedLineBundle v)
    (E : GlobalShtuka ha c n x) :
    (pullbackRigidifiedActionIso hΦ h sq (P.tensorProduct Q) E).hom =
      (GlobalShtuka.pullback Φ hΦ h).map
          ((InvertibleSheaf.tensorProductIsoTensor _ _).hom ⊵ₗ E ≫
            (αₗ P.lineBundle Q.lineBundle E).hom) ≫
        (pullbackRigidifiedActionIso hΦ h sq P (Q.lineBundle ⊙ₗ E)).hom ≫
          (pullbackRigidifiedActionIso hΦ h sq Q E).hom :=
  hom_ext fun j ↦ by
    rw [comp_hom_hom_app, comp_hom_hom_app, pullbackRigidifiedActionIso_hom_hom_hom_app,
      pullbackRigidifiedActionIso_hom_hom_hom_app, pullbackRigidifiedActionIso_hom_hom_hom_app,
      pullback_map_hom_hom, ModificationChain.pullback_map_app, comp_hom_hom_app,
      actionHomLeft_hom_hom, ModificationChain.actionHomLeft_app, actionAssocIso_hom_hom_hom_app]
    exact RigidifiedLineBundle.pullbackTensorIso_tensorProduct_hom sq P Q _

end Rigidified

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
