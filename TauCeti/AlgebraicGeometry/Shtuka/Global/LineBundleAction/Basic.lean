/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.LineBundleAction
public import TauCeti.CategoryTheory.Monoidal.Action.IsoInserter

/-!
# Line bundles on the curve act on global shtukas by tensoring

Let `X` be a scheme over a finite field `k`, let `S` be a `k`-scheme, and let `E` be a global shtuka
over `S` with vector bundles `E_j` on `S × X`. For a line bundle `L` on `X` with pullback `L_S` to
`S × X`, the bundles `L_S ⊗ E_j` form a global shtuka with the same legs: the modifications are
those of `E` tensored with `L_S`, and the Frobenius isomorphism uses the canonical isomorphism
`(Frob_S × id_X)^* L_S ≅ L_S`, which exists because `L` does not depend on `S`. It is
`InvertibleSheaf.pullbackToFiniteLocallyFreeCompIsoOfEq` for the morphism `Frob_S × id_X` over `X`.
This file proves that `L ↦ L_S ⊗ E` is an action of the monoidal category of line bundles on `X`.
It is the action on the iso-inserter (`CategoryTheory.Inserter.IsoInserter.monoidalLeftAction`) of
the two functors `(E_j) ↦ (Frob_S × id_X)^* E₀` and `(E_j) ↦ E_m`, which are left-linear.

A line bundle on `X` is a `𝔾_m`-bundle, and `𝔾_m` is the centre of `GL_n`. On the category of
shtukas over a fixed `S`, the autoequivalences `L ⊙ₗ -` are the central translations of the stack of
shtukas for `GL_n`. Their compatibility with pullback of shtukas, in particular with base change in
`S`, is in `TauCeti/AlgebraicGeometry/Shtuka/Global/LineBundleAction/Pullback.lean`, and their
action on level structures in `TauCeti/AlgebraicGeometry/Shtuka/Global/LineBundleAction/Level.lean`.

## Main declarations

* `InvertibleSheaf.pullbackSnd`: the functor `L ↦ L_S`, valued in finite locally free sheaves.
* The instance `MonoidalLeftAction (InvertibleSheaf X) (GlobalShtuka ha c n x)`, with component
  lemmas `GlobalShtuka.actionObj_chain`, `GlobalShtuka.actionObj_frobeniusIso` and others.
* `GlobalShtuka.restrictLeftLinear`: change of legs is equivariant for this action.
* `GlobalShtuka.ofBundleLeftLinear`: the functor `GlobalShtuka.ofBundle` from vector bundles on `X`
  to constant shtukas is equivariant.

By `InvertibleSheaf.actionLeftEquivalence`, every `L` acts by an autoequivalence.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §2, where the quotient of the stack of shtukas by a lattice in the
  centre is taken with respect to these translations.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {X : Scheme.{u}}

namespace InvertibleSheaf

/-- The pullback `L_S` of a line bundle `L` on `X` to `S × X`, as a finite locally free sheaf. Here
`X` and `S` are schemes over an arbitrary base scheme. -/
abbrev pullbackSnd {Z : Scheme.{u}} (f : X ⟶ Z) (S : Over Z) :
    InvertibleSheaf X ⥤ FiniteLocallyFreeSheaf (Limits.pullback S.hom f) :=
  pullbackToFiniteLocallyFree (pullback.snd S.hom f)

end InvertibleSheaf

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {I : Type w} [Fintype I] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

/-- The action of line bundles on `X` on chains of modifications on `S × X`, through their pullbacks
to `S × X`. -/
abbrev chainAction : MonoidalLeftAction (InvertibleSheaf X) (ModificationChain n (legsCompl c x)) :=
  (InvertibleSheaf.pullback (pullback.snd S.hom f)).restrictMonoidalLeftAction _

private theorem chainAction_actionAssocIso_hom_app (L M : InvertibleSheaf X)
    (C : ModificationChain n (legsCompl c x)) (j : Fin (m + 1)) :
    letI := chainAction (c := c) (n := n) (x := x)
    (αₗ L M C).hom.app j = δ (InvertibleSheaf.pullbackSnd f S) L M ▷ (C.bundle j).obj ≫
      (α_ ((InvertibleSheaf.pullbackSnd f S).obj L) ((InvertibleSheaf.pullbackSnd f S).obj M)
        (C.bundle j).obj).hom := by
  rw [Functor.restrictMonoidalLeftAction_actionAssocIso_hom, ModificationChain.comp_app,
    ModificationChain.actionHomLeft_app, ModificationChain.actionAssocIso_hom_app, comp_δ,
    InvertibleSheaf.toFiniteLocallyFree_δ, Category.comp_id]
  -- Both sides are now the same composite, with `pullbackSnd` unfolded on the left.
  rfl

private theorem chainAction_actionUnitIso_hom_app (C : ModificationChain n (legsCompl c x))
    (j : Fin (m + 1)) :
    letI := chainAction (c := c) (n := n) (x := x)
    (λₗ[InvertibleSheaf X] C).hom.app j =
      η (InvertibleSheaf.pullbackSnd f S) ▷ (C.bundle j).obj ≫ (λ_ (C.bundle j).obj).hom := by
  rw [Functor.restrictMonoidalLeftAction_actionUnitIso_hom, ModificationChain.comp_app,
    ModificationChain.actionHomLeft_app, ModificationChain.actionUnitIso_hom_app, comp_η,
    InvertibleSheaf.toFiniteLocallyFree_η, Category.comp_id]
  -- Both sides are now the same composite, with `pullbackSnd` unfolded on the left.
  rfl

private theorem chainAction_actionAssocIso_inv_app (L M : InvertibleSheaf X)
    (C : ModificationChain n (legsCompl c x)) (j : Fin (m + 1)) :
    letI := chainAction (c := c) (n := n) (x := x)
    (αₗ L M C).inv.app j = (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
      ((InvertibleSheaf.pullbackSnd f S).obj M) (C.bundle j).obj).inv ≫
        μ (InvertibleSheaf.pullbackSnd f S) L M ▷ (C.bundle j).obj := by
  rw [Functor.restrictMonoidalLeftAction_actionAssocIso_inv, ModificationChain.comp_app,
    ModificationChain.actionHomLeft_app, ModificationChain.actionAssocIso_inv_app, comp_μ,
    InvertibleSheaf.toFiniteLocallyFree_μ]
  -- The two sides differ by an identity morphism and by unfolding `pullbackSnd`.
  exact congr(_ ≫ $((Category.id_comp _).symm) ▷ _)

private theorem chainAction_actionUnitIso_inv_app (C : ModificationChain n (legsCompl c x))
    (j : Fin (m + 1)) :
    letI := chainAction (c := c) (n := n) (x := x)
    (λₗ[InvertibleSheaf X] C).inv.app j =
      (λ_ (C.bundle j).obj).inv ≫ ε (InvertibleSheaf.pullbackSnd f S) ▷ (C.bundle j).obj := by
  rw [Functor.restrictMonoidalLeftAction_actionUnitIso_inv, ModificationChain.comp_app,
    ModificationChain.actionHomLeft_app, ModificationChain.actionUnitIso_inv_app, comp_ε,
    InvertibleSheaf.toFiniteLocallyFree_ε]
  -- The two sides differ by an identity morphism and by unfolding `pullbackSnd`.
  exact congr(_ ≫ $((Category.id_comp _).symm) ▷ _)

attribute [local instance] chainAction

/-- The action of line bundles on `X` on vector bundles of rank `n` on `S × X`, through their
pullbacks to `S × X`. -/
local instance : MonoidalLeftAction (InvertibleSheaf X) (FixedRank (pullback S.hom f) n) :=
  (InvertibleSheaf.pullback (pullback.snd S.hom f)).restrictMonoidalLeftAction _

/-- The action of line bundles on `X` on finite locally free sheaves on `S × X`, through their
pullbacks to `S × X`. -/
local instance : MonoidalLeftAction (InvertibleSheaf X)
    (FiniteLocallyFreeSheaf (pullback S.hom f)) :=
  (InvertibleSheaf.pullback (pullback.snd S.hom f)).restrictMonoidalLeftAction _

/-! The functors that define global shtukas are left-linear for the action of line bundles on
`X`. -/

/-- The functor `C ↦ E_j` is left-linear for the action of line bundles on `X`. -/
local instance (j : Fin (m + 1)) :
    (ModificationChain.bundleFunctor n (legsCompl c x) j).LeftLinear (InvertibleSheaf X) :=
  Functor.restrictLeftLinear _ _

/-- Forgetting the rank is left-linear for the action of line bundles on `X`. -/
local instance :
    (FixedRank.toFiniteLocallyFree (pullback S.hom f) n).LeftLinear (InvertibleSheaf X) :=
  Functor.restrictLeftLinear _ _

/-- The Frobenius twist is left-linear for the action of line bundles on `X`, because the projection
`S × X ⟶ X` does not change under composition with `Frob_S × id_X`. -/
local instance : (FiniteLocallyFreeSheaf.pullback
    (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).LeftLinear
      (InvertibleSheaf X) :=
  InvertibleSheaf.pullbackFiniteLocallyFreeLeftLinear
    (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)

/-- For the first bundle `E₀` of a chain, the comparison of the Frobenius twist of `L_S ⊗ E₀` with
the tensor product of `L_S` and the Frobenius twist of `E₀` is `tensorPullbackIsoOfEq`. -/
private theorem bundleFunctorCompFrobeniusTwist_δₗ (L : InvertibleSheaf X)
    (C : ModificationChain n (legsCompl c x)) :
    δₗ (ModificationChain.bundleFunctor n (legsCompl c x) 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
        FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)) L C =
      (L.tensorPullbackIsoOfEq (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)
        (Iso.refl _)).hom := by
  rw [comp_δₗ, comp_δₗ, Functor.restrictLeftLinear_δₗ, Functor.restrictLeftLinear_δₗ,
    InvertibleSheaf.pullbackFiniteLocallyFreeLeftLinear_δₗ, ModificationChain.bundleFunctor_δₗ,
    ObjectProperty.ι_δₗ]
  have h₀ := CategoryTheory.Functor.map_id (FixedRank.toFiniteLocallyFree _ n ⋙
    FiniteLocallyFreeSheaf.pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha))
      (L ⊙ₗ C.bundle 0)
  -- The first two factors are images of the identity of `L ⊙ₗ E₀`, so that both are the identity in
  -- `h₀`: the bundle underlying `L ⊙ₗ E₀` is `L_S ⊗ E₀` by definition.
  exact (congr($h₀ ≫ $h₀ ≫ Iso.hom _)).trans ((Category.id_comp _).trans (Category.id_comp _))

/-- For the `j`-th bundle of a chain, the comparison of `L_S ⊗ E_j` with itself is the identity. -/
private theorem bundleFunctorCompToFiniteLocallyFree_μₗ (L : InvertibleSheaf X)
    (C : ModificationChain n (legsCompl c x)) (j : Fin (m + 1)) :
    μₗ (ModificationChain.bundleFunctor n (legsCompl c x) j ⋙ FixedRank.toFiniteLocallyFree _ n)
      L C = 𝟙 _ := by
  rw [comp_μₗ, Functor.restrictLeftLinear_μₗ, Functor.restrictLeftLinear_μₗ,
    ModificationChain.bundleFunctor_μₗ, ObjectProperty.ι_μₗ]
  -- As above, both factors are identity morphisms of `L_S ⊗ E_j`.
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

/-- **Line bundles on `X` act on global shtukas** by tensoring every bundle with the pullback of the
line bundle to `S × X`. The Frobenius isomorphism of `L ⊙ₗ E` is that of `E`, tensored with the
canonical isomorphism `(Frob_S × id_X)^* L_S ≅ L_S`. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (GlobalShtuka ha c n x) :=
  Inserter.IsoInserter.monoidalLeftAction

/-! Of the lemmas on the components of the action, only `actionObj_frobeniusIso` is a `simp` lemma.
The general `simp` lemmas on iso-inserters and restricted actions already apply to the left-hand
sides of the others, which are for rewriting. -/

/-- The chain of `L ⊙ₗ E` is the chain of `E`, tensored with the pullback of `L` to `S × X`. -/
theorem actionObj_chain (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (L ⊙ₗ E).chain = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊙ₗ E.chain :=
  (rfl)

/-- The Frobenius isomorphism of `L ⊙ₗ E` is that of `E`, tensored with the canonical isomorphism
`(Frob_S × id_X)^* L_S ≅ L_S`. -/
@[simp]
theorem actionObj_frobeniusIso (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (L ⊙ₗ E).frobeniusIso = L.tensorPullbackIsoOfEq
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) E.frobeniusIso :=
  Iso.ext <| by
    have h := (frobeniusIso_hom (L ⊙ₗ E)).trans (Inserter.IsoInserter.actionObj_obj_hom L E)
    rw [bundleFunctorCompFrobeniusTwist_δₗ, bundleFunctorCompToFiniteLocallyFree_μₗ,
      ← frobeniusIso_hom E] at h
    -- The line bundle `L` acts on a morphism `φ` of vector bundles by `L_S ◁ φ`, by definition.
    exact h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (InvertibleSheaf.tensorPullbackIsoOfEq_refl_hom_comp_whiskerLeft _ E.frobeniusIso L))

/-- A morphism of line bundles acts on the chain of a global shtuka through its pullback. -/
theorem actionHomLeft_hom_hom {L M : InvertibleSheaf X} (u : L ⟶ M) (E : GlobalShtuka ha c n x) :
    (u ⊵ₗ E).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).map u ⊵ₗ E.chain :=
  (rfl)

/-- A line bundle acts on a morphism of global shtukas through its action on chains. -/
theorem actionHomRight_hom_hom (L : InvertibleSheaf X) {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (L ⊴ₗ φ).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊴ₗ φ.hom.hom :=
  (rfl)

/-- On every bundle, the associativity isomorphism of the action is the tensor comparison of the
pullback of line bundles to `S × X`, followed by the associator. -/
theorem actionAssocIso_hom_hom_hom_app (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    (αₗ L M E).hom.hom.hom.app j = δ (InvertibleSheaf.pullbackSnd f S) L M ▷
      (E.chain.bundle j).obj ≫ (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
        ((InvertibleSheaf.pullbackSnd f S).obj M) (E.chain.bundle j).obj).hom :=
  (congrArg (ModificationChain.Hom.app · j)
    (Inserter.IsoInserter.actionAssocIso_hom_hom_hom L M E)).trans
    (chainAction_actionAssocIso_hom_app L M E.chain j)

/-- The inverse of the associativity isomorphism of the action, on every bundle. -/
theorem actionAssocIso_inv_hom_hom_app (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    (αₗ L M E).inv.hom.hom.app j = (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
      ((InvertibleSheaf.pullbackSnd f S).obj M) (E.chain.bundle j).obj).inv ≫
        μ (InvertibleSheaf.pullbackSnd f S) L M ▷ (E.chain.bundle j).obj :=
  (congrArg (ModificationChain.Hom.app · j)
    (Inserter.IsoInserter.actionAssocIso_inv_hom_hom L M E)).trans
    (chainAction_actionAssocIso_inv_app L M E.chain j)

/-- On every bundle, the unit isomorphism of the action is the unit comparison of the pullback of
line bundles to `S × X`, followed by the left unitor. -/
theorem actionUnitIso_hom_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (λₗ[InvertibleSheaf X] E).hom.hom.hom.app j =
      η (InvertibleSheaf.pullbackSnd f S) ▷ (E.chain.bundle j).obj ≫
        (λ_ (E.chain.bundle j).obj).hom :=
  (congrArg (ModificationChain.Hom.app · j)
    (Inserter.IsoInserter.actionUnitIso_hom_hom_hom E)).trans
    (chainAction_actionUnitIso_hom_app E.chain j)

/-- The inverse of the unit isomorphism of the action, on every bundle. -/
theorem actionUnitIso_inv_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (λₗ[InvertibleSheaf X] E).inv.hom.hom.app j =
      (λ_ (E.chain.bundle j).obj).inv ≫
        ε (InvertibleSheaf.pullbackSnd f S) ▷ (E.chain.bundle j).obj :=
  (congrArg (ModificationChain.Hom.app · j)
    (Inserter.IsoInserter.actionUnitIso_inv_hom_hom E)).trans
    (chainAction_actionUnitIso_inv_app E.chain j)

section Restrict

variable {J : Type w'} [Fintype J] {d : J → Fin m} {y : J → (S ⟶ Over.mk f)}

/-- The functor forgetting the Frobenius isomorphism is left-linear for the action of line bundles
on `X`. -/
local instance : (forget ha c n x).LeftLinear (InvertibleSheaf X) :=
  Inserter.IsoInserter.leftLinearForget

/-- Shrinking the opens of a chain is left-linear for the action of line bundles on `X`. -/
local instance (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) :
    (ModificationChain.restrict (n := n) h).LeftLinear (InvertibleSheaf X) :=
  Functor.restrictLeftLinear _ _

/-- The isomorphism of functors whose lift is `restrict h`: the Frobenius isomorphisms, after change
of legs. -/
private abbrev restrictFrobeniusIso (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) :
    (forget ha c n x ⋙ ModificationChain.restrict h) ⋙ ModificationChain.bundleFunctor n _ 0 ⋙
        FixedRank.toFiniteLocallyFree _ n ⋙ FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) ≅
      (forget ha c n x ⋙ ModificationChain.restrict h) ⋙
        ModificationChain.bundleFunctor n _ (Fin.last m) ⋙ FixedRank.toFiniteLocallyFree _ n :=
  NatIso.ofComponents frobeniusIso fun φ ↦ (frobeniusIso_hom_app_last φ).symm

private theorem forgetCompRestrict_δₗ (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    δₗ (forget ha c n x ⋙ ModificationChain.restrict h) L E = δₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  -- The lineators of `forget` are identities, by definition.
  (comp_δₗ _ _ L E).trans (Eq.trans (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _))
    ((Category.id_comp _).trans (Functor.restrictLeftLinear_δₗ _ _ L E.chain)))

private theorem forgetCompRestrict_μₗ (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    μₗ (forget ha c n x ⋙ ModificationChain.restrict h) L E = μₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  -- As above, the lineators of `forget` are identities.
  (comp_μₗ _ _ L E).trans (Eq.trans (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _))
    ((Category.comp_id _).trans (Functor.restrictLeftLinear_μₗ _ _ L E.chain)))

/-- The Frobenius isomorphisms are compatible with the action of line bundles, also after change of
legs. -/
private theorem isLeftLinear_restrictFrobeniusIso (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) :
    NatTrans.IsLeftLinear (restrictFrobeniusIso (ha := ha) (n := n) h).hom (InvertibleSheaf X) where
  μₗ_comp_app L E := by
    have hδ : δₗ ((forget ha c n x ⋙ ModificationChain.restrict h) ⋙
        ModificationChain.bundleFunctor n _ 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
          FiniteLocallyFreeSheaf.pullback
            (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)) L E =
        (L.tensorPullbackIsoOfEq (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)
          (Iso.refl _)).hom := by
      rw [comp_δₗ, bundleFunctorCompFrobeniusTwist_δₗ, forgetCompRestrict_δₗ]
      exact (congrArg (fun φ ↦ (FiniteLocallyFreeSheaf.pullback _).map φ ≫ _)
        (ModificationChain.restrict_δₗ_app h _ E.chain 0)).trans ((congrArg (· ≫ _)
          (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))
    have hμ : μₗ ((forget ha c n x ⋙ ModificationChain.restrict h) ⋙
        ModificationChain.bundleFunctor n _ (Fin.last m) ⋙ FixedRank.toFiniteLocallyFree _ n) L E =
          𝟙 _ := by
      rw [comp_μₗ, bundleFunctorCompToFiniteLocallyFree_μₗ, forgetCompRestrict_μₗ]
      exact (Category.id_comp _).trans (ModificationChain.restrict_μₗ_app h _ E.chain (Fin.last m))
    have hE := (congrArg Iso.hom (actionObj_frobeniusIso L E)).trans
      (InvertibleSheaf.tensorPullbackIsoOfEq_refl_hom_comp_whiskerLeft _ E.frobeniusIso L).symm
    rw [hμ, ← cancel_epi (δₗ (_ ⋙ ModificationChain.bundleFunctor n _ 0 ⋙ _) L E),
      Functor.LeftLinear.δₗ_comp_μₗ_assoc, hδ]
    exact hE.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- Change of legs is equivariant for the action of line bundles on `X`. On the underlying chains
the comparisons are those of `ModificationChain.restrictLeftLinear`. -/
-- The body is not exposed because it uses private declarations: `restrict_μₗ_hom_hom` and
-- `restrict_δₗ_hom_hom` describe the comparisons.
@[no_expose]
instance restrictLeftLinear (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) :
    (restrict (ha := ha) (n := n) h).LeftLinear (InvertibleSheaf X) :=
  haveI := isLeftLinear_restrictFrobeniusIso (ha := ha) (n := n) h
  Inserter.IsoInserter.leftLinearLift _ (restrictFrobeniusIso h)

/-- On chains, the comparison `L ⊙ₗ restrict h E ⟶ restrict h (L ⊙ₗ E)` is that of
`ModificationChain.restrict h`. It is the identity on every bundle. -/
@[simp]
theorem restrict_μₗ_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) :
    (μₗ (restrict h) L E).hom.hom = μₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  haveI := isLeftLinear_restrictFrobeniusIso (ha := ha) (n := n) h
  (Inserter.IsoInserter.lift_μₗ_hom_hom (forget ha c n x ⋙ ModificationChain.restrict h)
    (restrictFrobeniusIso h) L E).trans (forgetCompRestrict_μₗ h L E)

/-- On chains, the comparison `restrict h (L ⊙ₗ E) ⟶ L ⊙ₗ restrict h E` is that of
`ModificationChain.restrict h`. It is the identity on every bundle. -/
@[simp]
theorem restrict_δₗ_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) :
    (δₗ (restrict h) L E).hom.hom = δₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  haveI := isLeftLinear_restrictFrobeniusIso (ha := ha) (n := n) h
  (Inserter.IsoInserter.lift_δₗ_hom_hom (forget ha c n x ⋙ ModificationChain.restrict h)
    (restrictFrobeniusIso h) L E).trans (forgetCompRestrict_δₗ h L E)

end Restrict

section OfBundle

/-- The constant shtuka of `L ⊗ V` is the constant shtuka of `V`, tensored with `L`. This is the
comparison of `ofBundleLeftLinear`. -/
private def ofBundleActionObjIso (L : InvertibleSheaf X) (V : FixedRank X n) :
    (ofBundle ha c n x).obj (L ⊙ₗ V) ≅ L ⊙ₗ (ofBundle ha c n x).obj V :=
  isoMk (ModificationChain.isoMk (fun _ ↦
    FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj) fun j ↦
      -- The modifications of constant chains are identities, by definition.
      (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (ModificationChain.actionObj_const_modification_hom _ _ j).symm))) <| by
    rw [ofBundle_obj_frobeniusIso, actionObj_frobeniusIso, ofBundle_obj_frobeniusIso]
    -- By definition, the components of the isomorphism of chains are `pullbackLineBundleTensorIso`
    -- (`ModificationChain.isoMk_hom_app`) and the bundles of a constant shtuka are the pullbacks of
    -- the given bundle (`ofBundle_obj_chain`). The latter keeps the former from rewriting.
    exact InvertibleSheaf.pullbackCompIsoOfEq_hom_app_comp_pullbackLineBundleTensorIso_hom _ L V.obj

private theorem ofBundleActionObjIso_hom_app (L : InvertibleSheaf X) (V : FixedRank X n)
    (j : Fin (m + 1)) :
    (ofBundleActionObjIso (ha := ha) (c := c) (x := x) L V).hom.hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj).hom :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)).trans
    (ModificationChain.isoMk_hom_app _ _ j)

private theorem ofBundleActionObjIso_inv_app (L : InvertibleSheaf X) (V : FixedRank X n)
    (j : Fin (m + 1)) :
    (ofBundleActionObjIso (ha := ha) (c := c) (x := x) L V).inv.hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj).inv :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)).trans
    (ModificationChain.isoMk_inv_app _ _ j)

/-- The oplax half of `ofBundleLeftLinear`. On every bundle the axioms are those of
`FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso`. In each `exact`, the bundles of a constant
shtuka are the pullbacks of the given bundle, by definition (`ofBundle_obj_chain`). -/
@[instance_reducible]
private def ofBundleOplaxLeftLinear : (ofBundle ha c n x).OplaxLeftLinear (InvertibleSheaf X) where
  δₗ L V := (ofBundleActionObjIso L V).hom
  δₗ_naturality_left u V := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_hom_hom_app,
      actionHomLeft_hom_hom, ModificationChain.actionHomLeft_app, FixedRank.actionHomLeft_hom]
    exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom_naturality_left _ u V.obj
  δₗ_naturality_right L V W φ := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_hom_hom_app,
      actionHomRight_hom_hom, ModificationChain.actionHomRight_app, FixedRank.actionHomRight_hom]
    exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom_naturality_right _ L φ.hom
  δₗ_associativity L M V := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_hom_hom_app,
      actionAssocIso_hom_hom_hom_app, actionHomRight_hom_hom, ModificationChain.actionHomRight_app,
      FixedRank.actionAssocIso_hom_hom, comp_δ, InvertibleSheaf.toFiniteLocallyFree_δ,
      Category.comp_id]
    exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_tensor _ L M V.obj
  δₗ_unitality_inv V := by
    have h : (ofBundleActionObjIso (𝟙_ (InvertibleSheaf X)) V).hom ≫
        (λₗ ((ofBundle ha c n x).obj V)).hom = (ofBundle ha c n x).map (λₗ V).hom :=
      hom_ext fun j ↦ by
        simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_hom_hom_app,
          actionUnitIso_hom_hom_hom_app, FixedRank.actionUnitIso_hom_hom, comp_η,
          InvertibleSheaf.toFiniteLocallyFree_η, Category.comp_id]
        exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_unit _ V.obj
    rw [← cancel_mono (λₗ ((ofBundle ha c n x).obj V)).hom, Iso.inv_hom_id, Category.assoc, h,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

private theorem isIso_ofBundleOplaxLeftLinear_δₗ :
    letI := ofBundleOplaxLeftLinear (ha := ha) (c := c) (n := n) (x := x)
    ∀ (L : InvertibleSheaf X) (V : FixedRank X n), IsIso (δₗ (ofBundle ha c n x) L V) :=
  fun L V ↦ (ofBundleActionObjIso L V).isIso_hom

/-- The constant shtuka is equivariant for the action of line bundles on `X`: the constant shtuka of
`L ⊗ V` is that of `V`, tensored with `L`. -/
-- The body is not exposed because it uses private declarations.
@[no_expose]
instance ofBundleLeftLinear : (ofBundle ha c n x).LeftLinear (InvertibleSheaf X) :=
  letI := ofBundleOplaxLeftLinear (ha := ha) (c := c) (n := n) (x := x)
  haveI := isIso_ofBundleOplaxLeftLinear_δₗ (ha := ha) (c := c) (n := n) (x := x)
  .ofOplaxLeftLinear _

private theorem ofBundle_δₗ (L : InvertibleSheaf X) (V : FixedRank X n) :
    δₗ (ofBundle ha c n x) L V = (ofBundleActionObjIso L V).hom :=
  letI := ofBundleOplaxLeftLinear (ha := ha) (c := c) (n := n) (x := x)
  haveI := isIso_ofBundleOplaxLeftLinear_δₗ (ha := ha) (c := c) (n := n) (x := x)
  congrArg (fun i : (ofBundle ha c n x).OplaxLeftLinear (InvertibleSheaf X) ↦ i.δₗ L V)
    (Functor.LeftLinear.ofOplaxLeftLinear_toOplaxLeftLinear _)

/-- On every bundle the comparison `(L ⊗ V)_S ⟶ L_S ⊗ V_S` is the tensor comparison of the pullback
to `S × X`. -/
@[simp]
theorem ofBundle_δₗ_hom_hom_app (L : InvertibleSheaf X) (V : FixedRank X n) (j : Fin (m + 1)) :
    (δₗ (ofBundle ha c n x) L V).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj).hom := by
  rw [ofBundle_δₗ, ofBundleActionObjIso_hom_app]

/-- On every bundle the comparison `L_S ⊗ V_S ⟶ (L ⊗ V)_S` is the inverse tensor comparison of the
pullback to `S × X`. -/
@[simp]
theorem ofBundle_μₗ_hom_hom_app (L : InvertibleSheaf X) (V : FixedRank X n) (j : Fin (m + 1)) :
    (μₗ (ofBundle ha c n x) L V).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj).inv := by
  have h : μₗ (ofBundle ha c n x) L V = (ofBundleActionObjIso L V).inv := by
    rw [← cancel_mono (ofBundleActionObjIso L V).hom, Iso.inv_hom_id, ← ofBundle_δₗ,
      Functor.LeftLinear.μₗ_comp_δₗ]
  rw [h, ofBundleActionObjIso_inv_app]

end OfBundle

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
