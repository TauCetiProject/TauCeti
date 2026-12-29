/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.LineBundleAction
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Line bundles on the curve act on global shtukas by tensoring

Let `X` be a scheme over a finite field `k`, let `S` be a `k`-scheme, and let `E` be a global shtuka
over `S` with vector bundles `E_j` on `S × X`. For a line bundle `L` on `X` with pullback `L_S` to
`S × X`, the bundles `L_S ⊗ E_j` form a global shtuka with the same legs: the modifications are
those of `E` tensored with `L_S`, and the Frobenius isomorphism uses the canonical isomorphism
`(Frob_S × id_X)^* L_S ≅ L_S`, which exists because `L` does not depend on `S`. This file proves
that `L ↦ L_S ⊗ E` is an action of the monoidal category of line bundles on `X`.

A line bundle on `X` is a `𝔾_m`-bundle, and `𝔾_m` is the centre of `GL_n`. On the category of
shtukas over a fixed `S`, the autoequivalences `L ⊙ₗ -` are the central translations of the stack of
shtukas for `GL_n`. Their compatibility with base change in `S` is not treated here.

## Main declarations

* `InvertibleSheaf.pullbackSnd`: the functor `L ↦ L_S`, valued in finite locally free sheaves.
* `InvertibleSheaf.pullbackSndCompIso`: the isomorphism `g^* L_T ≅ L_S` for a morphism
  `g : S × X ⟶ T × X` over `X`, an isomorphism of monoidal functors. For `g = Frob_S × id_X` it is
  `(Frob_S × id_X)^* L_S ≅ L_S`.
* `InvertibleSheaf.pullbackSndTensorIso`: the tensor product of `g^* A ≅ B` with `L`.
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

/-! In this section `X` and `S` are schemes over an arbitrary base scheme `Z`, and `S × X` is their
fibre product over `Z`. -/

variable {Z : Scheme.{u}} {f : X ⟶ Z} {S : Over Z}

variable (f S) in
/-- The pullback `L_S` of a line bundle `L` on `X` to `S × X`, as a finite locally free sheaf. -/
abbrev pullbackSnd : InvertibleSheaf X ⥤ FiniteLocallyFreeSheaf (Limits.pullback S.hom f) :=
  pullback (pullback.snd S.hom f) ⋙ toFiniteLocallyFree _

section Comparison

variable {T : Over Z} {g : Limits.pullback S.hom f ⟶ Limits.pullback T.hom f}
  (w : g ≫ pullback.snd T.hom f = pullback.snd S.hom f)

/-- For a morphism `g : S × X ⟶ T × X` over `X`, the canonical isomorphism `g^* L_T ≅ L_S` for line
bundles `L` on `X`. -/
def pullbackSndCompIso :
    pullbackSnd f T ⋙ FiniteLocallyFreeSheaf.pullback g ≅ pullbackSnd f S :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullback (pullback.snd T.hom f))
      (toFiniteLocallyFreeCompPullbackIso g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompIsoOfEq w) (toFiniteLocallyFree _)

/-- At a line bundle `L`, the isomorphism `pullbackSndCompIso` is the comparison
`(g ≫ pr_X)^* L ≅ pr_X^* L` of line bundles, on the underlying finite locally free sheaves. -/
@[simp]
theorem pullbackSndCompIso_hom_app (L : InvertibleSheaf X) :
    (pullbackSndCompIso w).hom.app L =
      (pullbackToFiniteLocallyFreeIso g ((pullback (pullback.snd T.hom f)).obj L)).hom ≫
        (toFiniteLocallyFree _).map ((pullbackCompIsoOfEq w).hom.app L) := by
  simp [pullbackSndCompIso]

/-- The inverse of `pullbackSndCompIso` at a line bundle. -/
@[simp]
theorem pullbackSndCompIso_inv_app (L : InvertibleSheaf X) :
    (pullbackSndCompIso w).inv.app L =
      (toFiniteLocallyFree _).map ((pullbackCompIsoOfEq w).inv.app L) ≫
        (pullbackToFiniteLocallyFreeIso g ((pullback (pullback.snd T.hom f)).obj L)).inv := by
  simp [pullbackSndCompIso]

instance isMonoidal_pullbackSndCompIso_hom : NatTrans.IsMonoidal (pullbackSndCompIso w).hom := by
  simp only [pullbackSndCompIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

variable {A A' : FiniteLocallyFreeSheaf (Limits.pullback T.hom f)}
  {B B' : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}

/-- Tensor an isomorphism `φ : g^* A ≅ B`, for a morphism `g : S × X ⟶ T × X` over `X`, with a line
bundle `L` on `X`: since `g^* L_T ≅ L_S`, this is an isomorphism `g^* (L_T ⊗ A) ≅ L_S ⊗ B`. -/
def pullbackSndTensorIso (L : InvertibleSheaf X)
    (φ : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ B) :
    (FiniteLocallyFreeSheaf.pullback g).obj ((pullbackSnd f T).obj L ⊗ A) ≅
      (pullbackSnd f S).obj L ⊗ B :=
  (Functor.Monoidal.μIso _ _ _).symm ≪≫ tensorIso ((pullbackSndCompIso w).app L) φ

variable (φ : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ B)
  (ψ : (FiniteLocallyFreeSheaf.pullback g).obj A' ≅ B')

/-- The isomorphism `pullbackSndTensorIso w L φ` is the tensor comparison of `g^*`, followed by the
tensor product of `g^* L_T ≅ L_S` with `φ`. -/
@[simp]
theorem pullbackSndTensorIso_hom (L : InvertibleSheaf X) :
    (pullbackSndTensorIso w L φ).hom = δ (FiniteLocallyFreeSheaf.pullback g) _ A ≫
      ((pullbackSndCompIso w).hom.app L ⊗ₘ φ.hom) :=
  (rfl)

/-- The inverse of `pullbackSndTensorIso w L φ` in terms of the tensor comparison of `g^*`. -/
@[simp]
theorem pullbackSndTensorIso_inv (L : InvertibleSheaf X) :
    (pullbackSndTensorIso w L φ).inv = ((pullbackSndCompIso w).inv.app L ⊗ₘ φ.inv) ≫
      μ (FiniteLocallyFreeSheaf.pullback g) _ A :=
  (rfl)

private theorem pullbackSndTensorIso_hom_eq (L : InvertibleSheaf X) :
    (pullbackSndTensorIso w L φ).hom = Functor.tensorObjHom (FiniteLocallyFreeSheaf.pullback g)
      (𝟭 _) ((pullbackSndCompIso w).hom.app L) φ.hom := by
  rw [Functor.tensorObjHom_def, pullbackSndTensorIso_hom]
  -- The tensor comparisons of the identity functor are identities.
  exact congr(_ ≫ $((Category.comp_id _).symm))

/-- The isomorphism `pullbackSndTensorIso` is natural in the line bundle. -/
@[reassoc]
theorem pullbackSndTensorIso_hom_naturality_left {L M : InvertibleSheaf X} (u : L ⟶ M) :
    (pullbackSndTensorIso w L φ).hom ≫ (pullbackSnd f S).map u ▷ B =
      (FiniteLocallyFreeSheaf.pullback g).map ((pullbackSnd f T).map u ▷ A) ≫
        (pullbackSndTensorIso w M φ).hom := by
  rw [pullbackSndTensorIso_hom_eq, pullbackSndTensorIso_hom_eq]
  exact Functor.tensorObjHom_id_app_comp_whiskerRight (pullbackSndCompIso w).hom φ.hom u

/-- The isomorphism `pullbackSndTensorIso` is natural in `φ`. -/
@[reassoc]
theorem pullbackSndTensorIso_hom_naturality_right (L : InvertibleSheaf X) (a : A ⟶ A')
    (b : B ⟶ B') (h : φ.hom ≫ b = (FiniteLocallyFreeSheaf.pullback g).map a ≫ ψ.hom) :
    (pullbackSndTensorIso w L φ).hom ≫ (pullbackSnd f S).obj L ◁ b =
      (FiniteLocallyFreeSheaf.pullback g).map ((pullbackSnd f T).obj L ◁ a) ≫
        (pullbackSndTensorIso w L ψ).hom := by
  rw [pullbackSndTensorIso_hom_eq, pullbackSndTensorIso_hom_eq]
  exact Functor.tensorObjHom_comp_map_whiskerLeft (G := 𝟭 _) _ h

/-- Tensoring `φ` with `L ⊗ M` is tensoring it with `M` and then with `L`. -/
theorem pullbackSndTensorIso_tensor (L M : InvertibleSheaf X) :
    (pullbackSndTensorIso w (L ⊗ M) φ).hom ≫
        δ (pullbackSnd f S) L M ▷ B ≫ (α_ _ _ B).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (δ (pullbackSnd f T) L M ▷ A ≫ (α_ _ _ A).hom) ≫
        (pullbackSndTensorIso w L (pullbackSndTensorIso w M φ)).hom := by
  rw [pullbackSndTensorIso_hom_eq, pullbackSndTensorIso_hom_eq, pullbackSndTensorIso_hom_eq]
  exact Functor.tensorObjHom_id_app_tensor (pullbackSndCompIso w).hom φ.hom L M

/-- Tensoring `φ` with the trivial line bundle does nothing. -/
theorem pullbackSndTensorIso_unit :
    (pullbackSndTensorIso w (𝟙_ (InvertibleSheaf X)) φ).hom ≫
        η (pullbackSnd f S) ▷ B ≫ (λ_ B).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (η (pullbackSnd f T) ▷ A ≫ (λ_ A).hom) ≫
        φ.hom := by
  rw [pullbackSndTensorIso_hom_eq]
  exact Functor.tensorObjHom_id_app_unit (pullbackSndCompIso w).hom φ.hom

/-- For a finite locally free sheaf `V` on `X`, tensoring the canonical isomorphism `g^* V_T ≅ V_S`
with `L` gives the canonical isomorphism `g^* (L ⊗ V)_T ≅ (L ⊗ V)_S`, up to the tensor comparisons
`(L ⊗ V)_T ≅ L_T ⊗ V_T` and `(L ⊗ V)_S ≅ L_S ⊗ V_S`. -/
theorem pullbackCompIsoOfEq_hom_app_comp_pullbackLineBundleTensorIso_hom (L : InvertibleSheaf X)
    (V : FiniteLocallyFreeSheaf X) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom.app ((toFiniteLocallyFree X).obj L ⊗ V) ≫
        (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd T.hom f) L V).hom ≫
        (pullbackSndTensorIso w L ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).app V)).hom := by
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom ((toFiniteLocallyFree X).obj L) V
  rw [comp_δ, Category.assoc] at h
  rw [FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom,
    FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom, ← reassoc_of% h,
    pullbackSndTensorIso_hom, pullbackSndCompIso_hom_app, Functor.map_comp, Category.assoc]
  refine congrArg (_ ≫ ·) (Eq.trans (congrArg (_ ≫ ·) ?_) (δ_natural_left_assoc
    (FiniteLocallyFreeSheaf.pullback g) (pullbackToFiniteLocallyFreeIso _ L).hom _ _))
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    pullbackCompIsoOfEq_hom_app_comp_pullbackToFiniteLocallyFreeIso_hom, Category.comp_id,
    Category.id_comp, Iso.app_hom]

end Comparison

end InvertibleSheaf

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {I : Type w} [Fintype I] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

/-- The action of line bundles on `X` on chains of modifications on `S × X`, through their pullbacks
to `S × X`. -/
abbrev chainAction : MonoidalLeftAction (InvertibleSheaf X) (ModificationChain n (legsCompl c x)) :=
  (InvertibleSheaf.pullback (pullback.snd S.hom f)).restrictMonoidalLeftAction _

private theorem chainAction_actionHomLeft_app {L M : InvertibleSheaf X} (u : L ⟶ M)
    (C : ModificationChain n (legsCompl c x)) (j : Fin (m + 1)) :
    letI := chainAction (c := c) (n := n) (x := x)
    (u ⊵ₗ C).app j = (InvertibleSheaf.pullbackSnd f S).map u ▷ (C.bundle j).obj := by
  rw [Functor.restrictMonoidalLeftAction_actionHomLeft, ModificationChain.actionHomLeft_app,
    Functor.comp_map]

private theorem chainAction_actionHomRight_app (L : InvertibleSheaf X)
    {C D : ModificationChain n (legsCompl c x)} (φ : C ⟶ D) (j : Fin (m + 1)) :
    letI := chainAction (c := c) (n := n) (x := x)
    (L ⊴ₗ φ).app j = (InvertibleSheaf.pullbackSnd f S).obj L ◁ φ.app j := by
  rw [Functor.restrictMonoidalLeftAction_actionHomRight, ModificationChain.actionHomRight_app]
  -- Both sides are now the same morphism, with `pullbackSnd` unfolded on the left.
  rfl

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

/-- `mk_frobeniusIso` for the shtuka `L ⊙ₗ E`. The type of its Frobenius isomorphism is that of
`pullbackSndTensorIso` only by the definition of the action on chains, so that `mk_frobeniusIso`
itself does not rewrite. -/
private theorem mk_pullbackSndTensorIso_frobeniusIso (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) :
    letI := chainAction (c := c) (n := n) (x := x)
    (mk (ha := ha) (L ⊙ₗ E.chain) (L.pullbackSndTensorIso
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)
        E.frobeniusIso)).frobeniusIso = L.pullbackSndTensorIso
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) E.frobeniusIso :=
  mk_frobeniusIso _ _

/-- The data of the action of line bundles on `X` on global shtukas: all bundles are tensored with
the pullback to `S × X`. The Frobenius isomorphism of `L ⊙ₗ E` is that of `E`, tensored with the
canonical isomorphism `(Frob_S × id_X)^* L_S ≅ L_S`. -/
instance : MonoidalLeftActionStruct (InvertibleSheaf X) (GlobalShtuka ha c n x) :=
  letI := chainAction (c := c) (n := n) (x := x)
  { actionObj L E := mk (L ⊙ₗ E.chain) (L.pullbackSndTensorIso
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) E.frobeniusIso)
    -- The proofs are `by` blocks because they use private lemmas and this body is exposed.
    actionHomLeft u E := homMk (u ⊵ₗ E.chain) (by
      rw [mk_pullbackSndTensorIso_frobeniusIso, mk_pullbackSndTensorIso_frobeniusIso,
        chainAction_actionHomLeft_app, chainAction_actionHomLeft_app]
      exact InvertibleSheaf.pullbackSndTensorIso_hom_naturality_left _ E.frobeniusIso u)
    actionHomRight L E F φ := homMk (L ⊴ₗ φ.hom.hom) (by
      rw [mk_pullbackSndTensorIso_frobeniusIso, mk_pullbackSndTensorIso_frobeniusIso,
        chainAction_actionHomRight_app, chainAction_actionHomRight_app]
      exact InvertibleSheaf.pullbackSndTensorIso_hom_naturality_right _ E.frobeniusIso
        F.frobeniusIso L _ _ (frobeniusIso_hom_app_last φ))
    actionAssocIso L M E := isoMk (αₗ L M E.chain) (by
      rw [mk_pullbackSndTensorIso_frobeniusIso (L ⊗ M), mk_pullbackSndTensorIso_frobeniusIso L,
        mk_pullbackSndTensorIso_frobeniusIso M, chainAction_actionAssocIso_hom_app,
        chainAction_actionAssocIso_hom_app]
      exact InvertibleSheaf.pullbackSndTensorIso_tensor _ E.frobeniusIso L M)
    actionUnitIso E := isoMk (λₗ E.chain) (by
      rw [chainAction_actionUnitIso_hom_app, chainAction_actionUnitIso_hom_app,
        mk_pullbackSndTensorIso_frobeniusIso]
      exact InvertibleSheaf.pullbackSndTensorIso_unit _ E.frobeniusIso) }

/-- The chain of `L ⊙ₗ E` is the chain of `E`, tensored with the pullback of `L` to `S × X`. -/
@[simp]
theorem actionObj_chain (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (L ⊙ₗ E).chain = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊙ₗ E.chain :=
  (rfl)

/-- The Frobenius isomorphism of `L ⊙ₗ E` is that of `E`, tensored with the canonical isomorphism
`(Frob_S × id_X)^* L_S ≅ L_S`. -/
@[simp]
theorem actionObj_frobeniusIso (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (L ⊙ₗ E).frobeniusIso = L.pullbackSndTensorIso
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) E.frobeniusIso :=
  mk_frobeniusIso _ _

/-- A morphism of line bundles acts on the chain of a global shtuka through its pullback. -/
@[simp]
theorem actionHomLeft_hom_hom {L M : InvertibleSheaf X} (u : L ⟶ M) (E : GlobalShtuka ha c n x) :
    (u ⊵ₗ E).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).map u ⊵ₗ E.chain :=
  homMk_hom_hom _ _

/-- A line bundle acts on a morphism of global shtukas through its action on chains. -/
@[simp]
theorem actionHomRight_hom_hom (L : InvertibleSheaf X) {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (L ⊴ₗ φ).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊴ₗ φ.hom.hom :=
  homMk_hom_hom _ _

/-- The associativity isomorphism of the action on shtukas is that of the action on chains. -/
private theorem actionAssocIso_hom_hom_hom (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    letI := chainAction (c := c) (n := n) (x := x)
    (αₗ L M E).hom.hom.hom = (αₗ L M E.chain).hom :=
  isoMk_hom_hom_hom _ _

private theorem actionAssocIso_inv_hom_hom (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    letI := chainAction (c := c) (n := n) (x := x)
    (αₗ L M E).inv.hom.hom = (αₗ L M E.chain).inv :=
  isoMk_inv_hom_hom _ _

/-- The unit isomorphism of the action on shtukas is that of the action on chains. -/
private theorem actionUnitIso_hom_hom_hom (E : GlobalShtuka ha c n x) :
    letI := chainAction (c := c) (n := n) (x := x)
    (λₗ[InvertibleSheaf X] E).hom.hom.hom = (λₗ[InvertibleSheaf X] E.chain).hom :=
  isoMk_hom_hom_hom _ _

private theorem actionUnitIso_inv_hom_hom (E : GlobalShtuka ha c n x) :
    letI := chainAction (c := c) (n := n) (x := x)
    (λₗ[InvertibleSheaf X] E).inv.hom.hom = (λₗ[InvertibleSheaf X] E.chain).inv :=
  isoMk_inv_hom_hom _ _

/-- On every bundle, the associativity isomorphism of the action is the tensor comparison of the
pullback of line bundles to `S × X`, followed by the associator. -/
@[simp]
theorem actionAssocIso_hom_hom_hom_app (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    (αₗ L M E).hom.hom.hom.app j = δ (InvertibleSheaf.pullbackSnd f S) L M ▷
      (E.chain.bundle j).obj ≫ (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
        ((InvertibleSheaf.pullbackSnd f S).obj M) (E.chain.bundle j).obj).hom :=
  (congrArg (ModificationChain.Hom.app · j) (actionAssocIso_hom_hom_hom L M E)).trans
    (chainAction_actionAssocIso_hom_app L M E.chain j)

/-- The inverse of the associativity isomorphism of the action, on every bundle. -/
@[simp]
theorem actionAssocIso_inv_hom_hom_app (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    (αₗ L M E).inv.hom.hom.app j = (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
      ((InvertibleSheaf.pullbackSnd f S).obj M) (E.chain.bundle j).obj).inv ≫
        μ (InvertibleSheaf.pullbackSnd f S) L M ▷ (E.chain.bundle j).obj :=
  (congrArg (ModificationChain.Hom.app · j) (actionAssocIso_inv_hom_hom L M E)).trans
    (chainAction_actionAssocIso_inv_app L M E.chain j)

/-- On every bundle, the unit isomorphism of the action is the unit comparison of the pullback of
line bundles to `S × X`, followed by the left unitor. -/
@[simp]
theorem actionUnitIso_hom_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (λₗ[InvertibleSheaf X] E).hom.hom.hom.app j =
      η (InvertibleSheaf.pullbackSnd f S) ▷ (E.chain.bundle j).obj ≫
        (λ_ (E.chain.bundle j).obj).hom :=
  (congrArg (ModificationChain.Hom.app · j) (actionUnitIso_hom_hom_hom E)).trans
    (chainAction_actionUnitIso_hom_app E.chain j)

/-- The inverse of the unit isomorphism of the action, on every bundle. -/
@[simp]
theorem actionUnitIso_inv_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (λₗ[InvertibleSheaf X] E).inv.hom.hom.app j =
      (λ_ (E.chain.bundle j).obj).inv ≫
        ε (InvertibleSheaf.pullbackSnd f S) ▷ (E.chain.bundle j).obj :=
  (congrArg (ModificationChain.Hom.app · j) (actionUnitIso_inv_hom_hom E)).trans
    (chainAction_actionUnitIso_inv_app E.chain j)

/-- Morphisms act on shtukas as on the underlying chains. -/
private theorem actionHom_hom_hom {L M : InvertibleSheaf X} (u : L ⟶ M)
    {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    letI := chainAction (c := c) (n := n) (x := x)
    (u ⊙ₗₘ φ).hom.hom = u ⊙ₗₘ φ.hom.hom := by
  let _ := chainAction (c := c) (n := n) (x := x)
  -- On shtukas `u ⊙ₗₘ φ` is the default of `MonoidalLeftActionStruct`, by definition. The lemma
  -- `actionHom_def` needs the instance of `MonoidalLeftAction`, which is constructed below.
  have h : u ⊙ₗₘ φ = u ⊵ₗ E ≫ M ⊴ₗ φ := rfl
  rw [h, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, actionHomLeft_hom_hom,
    actionHomRight_hom_hom, actionHom_def]
  -- The action on chains is that of the pullbacks to `S × X`, by definition of `chainAction`.
  rfl

/-- Line bundles on `X` act on global shtukas by tensoring. On the underlying chains, the axioms are
those of the action on chains. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (GlobalShtuka ha c n x) :=
  letI := chainAction (c := c) (n := n) (x := x)
  { actionHom_def _ _ := rfl
    -- In each `exact`, the chain of `L ⊙ₗ E` is `L ⊙ₗ E.chain` by definition (`actionObj_chain`).
    actionHomRight_id L E := (forget ha c n x).map_injective <| by
      simp only [forget_map, actionHomRight_hom_hom]
      exact actionHomRight_id L E.chain
    id_actionHomLeft L E := (forget ha c n x).map_injective <| by
      simp only [forget_map, actionHomLeft_hom_hom]
      exact id_actionHomLeft L E.chain
    actionHom_comp u v φ ψ := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHom_hom_hom]
      exact actionHom_comp u v φ.hom.hom ψ.hom.hom
    actionAssocIso_hom_naturality u v φ := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHom_hom_hom, actionAssocIso_hom_hom_hom]
      exact actionAssocIso_hom_naturality u v φ.hom.hom
    actionUnitIso_hom_naturality φ := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHomRight_hom_hom, actionUnitIso_hom_hom_hom]
      exact actionUnitIso_hom_naturality φ.hom.hom
    whiskerLeft_actionHomLeft L _ _ u E := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHomLeft_hom_hom, actionHomRight_hom_hom, actionAssocIso_hom_hom_hom,
        actionAssocIso_inv_hom_hom]
      exact whiskerLeft_actionHomLeft L u E.chain
    whiskerRight_actionHomLeft L u E := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHomLeft_hom_hom, actionAssocIso_hom_hom_hom, actionAssocIso_inv_hom_hom]
      exact whiskerRight_actionHomLeft L u E.chain
    associator_actionHom L M N E := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHomLeft_hom_hom, actionHomRight_hom_hom, actionAssocIso_hom_hom_hom]
      exact associator_actionHom L M N E.chain
    leftUnitor_actionHom L E := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHomLeft_hom_hom, actionAssocIso_hom_hom_hom, actionUnitIso_hom_hom_hom]
      exact leftUnitor_actionHom L E.chain
    rightUnitor_actionHom L E := (forget ha c n x).map_injective <| by
      simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        actionHomLeft_hom_hom, actionHomRight_hom_hom, actionAssocIso_hom_hom_hom,
        actionUnitIso_hom_hom_hom]
      exact rightUnitor_actionHom L E.chain }

/-- Composites of morphisms of global shtukas are computed on every bundle. -/
private theorem comp_hom_hom_app {E F G : GlobalShtuka ha c n x} (φ : E ⟶ F) (ψ : F ⟶ G)
    (j : Fin (m + 1)) : (φ ≫ ψ).hom.hom.app j = φ.hom.hom.app j ≫ ψ.hom.hom.app j := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, ModificationChain.comp_app]

section Restrict

variable {J : Type w'} [Fintype J] {d : J → Fin m} {y : J → (S ⟶ Over.mk f)}

/-- Change of legs commutes with tensoring by a line bundle. This is the comparison of
`restrictLeftLinear`. -/
private def restrictActionObjIso (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    L ⊙ₗ (restrict h).obj E ≅ (restrict h).obj (L ⊙ₗ E) :=
  isoMk (Functor.LeftLinear.μₗIso (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain) <| by
    rw [restrict_obj_frobeniusIso, actionObj_frobeniusIso, actionObj_frobeniusIso,
      restrict_obj_frobeniusIso]
    exact Functor.comp_eq_map_comp_of_eq_id _ _ (ModificationChain.restrict_μₗ_app h _ _ _)
      (ModificationChain.restrict_μₗ_app h _ _ _)

private theorem restrictActionObjIso_hom_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (restrictActionObjIso h L E).hom.hom.hom = μₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  isoMk_hom_hom_hom _ _

private theorem restrictActionObjIso_inv_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j)
    (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (restrictActionObjIso h L E).inv.hom.hom = δₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  isoMk_inv_hom_hom _ _

/-- Change of legs is equivariant for the action of line bundles on `X`. On the underlying chains
the comparisons are those of `ModificationChain.restrictLeftLinear`. -/
-- The body is not exposed because it uses private declarations.
@[no_expose]
instance restrictLeftLinear (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) :
    (restrict (ha := ha) (n := n) h).LeftLinear (InvertibleSheaf X) where
  μₗ L E := (restrictActionObjIso h L E).hom
  δₗ L E := (restrictActionObjIso h L E).inv
  μₗ_comp_δₗ _ _ := Iso.hom_inv_id _
  δₗ_comp_μₗ _ _ := Iso.inv_hom_id _
  -- On chains, naturality is that of the comparisons of `ModificationChain.restrict h`.
  μₗ_naturality_left u E := (forget ha d n y).map_injective <| by
    simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      actionHomLeft_hom_hom, restrict_map_hom_hom, restrictActionObjIso_hom_hom_hom]
    exact μₗ_naturality_left (ModificationChain.restrict h) _ E.chain
  μₗ_naturality_right L _ _ φ := (forget ha d n y).map_injective <| by
    simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      actionHomRight_hom_hom, restrict_map_hom_hom, restrictActionObjIso_hom_hom_hom]
    exact μₗ_naturality_right (ModificationChain.restrict h) _ φ.hom.hom
  δₗ_naturality_left u E := (forget ha d n y).map_injective <| by
    simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      actionHomLeft_hom_hom, restrict_map_hom_hom, restrictActionObjIso_inv_hom_hom]
    exact δₗ_naturality_left (ModificationChain.restrict h) _ E.chain
  δₗ_naturality_right L _ _ φ := (forget ha d n y).map_injective <| by
    simp only [forget_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      actionHomRight_hom_hom, restrict_map_hom_hom, restrictActionObjIso_inv_hom_hom]
    exact δₗ_naturality_right (ModificationChain.restrict h) _ φ.hom.hom
  -- On every bundle the comparisons are identities, so that the coherence axioms compare a
  -- structure isomorphism of the action with itself. In each `exact`, the bundles of `restrict h E`
  -- are those of `E`, and `L` acts on a morphism of chains by tensoring its components, both by
  -- definition (`restrict_obj_chain`, `ModificationChain.actionHomRight_app`).
  μₗ_associativity L M E := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, restrict_map_hom_hom, restrictActionObjIso_hom_hom_hom,
      ModificationChain.restrict_μₗ_app, ModificationChain.restrict_map_app,
      actionAssocIso_hom_hom_hom_app, actionHomRight_hom_hom]
    exact (Category.id_comp _).trans <| (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((Category.comp_id _).trans (whiskerLeft_id _ _)).symm)
  μₗ_unitality E := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, restrict_map_hom_hom, restrictActionObjIso_hom_hom_hom,
      ModificationChain.restrict_μₗ_app, ModificationChain.restrict_map_app,
      actionUnitIso_hom_hom_hom_app]
    exact (Category.id_comp _).symm
  δₗ_associativity L M E := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, restrict_map_hom_hom, restrictActionObjIso_inv_hom_hom,
      ModificationChain.restrict_δₗ_app, ModificationChain.restrict_map_app,
      actionAssocIso_hom_hom_hom_app, actionHomRight_hom_hom]
    exact (Category.id_comp _).trans <| (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (whiskerLeft_id _ _)).symm)
  δₗ_unitality_inv E := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, restrict_map_hom_hom, restrictActionObjIso_inv_hom_hom,
      ModificationChain.restrict_δₗ_app, ModificationChain.restrict_map_app,
      actionUnitIso_inv_hom_hom_app]
    exact (Category.comp_id _).symm

/-- On chains, the comparison `L ⊙ₗ restrict h E ⟶ restrict h (L ⊙ₗ E)` is that of
`ModificationChain.restrict h`. It is the identity on every bundle. -/
@[simp]
theorem restrict_μₗ_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) :
    (μₗ (restrict h) L E).hom.hom = μₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  restrictActionObjIso_hom_hom_hom h L E

/-- On chains, the comparison `restrict h (L ⊙ₗ E) ⟶ L ⊙ₗ restrict h E` is that of
`ModificationChain.restrict h`. It is the identity on every bundle. -/
@[simp]
theorem restrict_δₗ_hom_hom (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) :
    (δₗ (restrict h) L E).hom.hom = δₗ (ModificationChain.restrict h)
      ((InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L) E.chain :=
  restrictActionObjIso_inv_hom_hom h L E

end Restrict

section OfBundle

/-- The modifications of a constant shtuka, tensored with a line bundle, are identities. -/
private theorem actionObj_const_modification_hom {Y : Scheme.{u}} {U : Fin m → Y.Opens}
    (L : InvertibleSheaf Y) (V : FixedRank Y n) (j : Fin m) :
    ((L ⊙ₗ (ModificationChain.const n U).obj V).modification j).hom =
      𝟙 ((FiniteLocallyFreeSheaf.pullback (U j).ι).obj (L ⊙ₗ V).obj) := by
  rw [ModificationChain.actionObj_modification, FiniteLocallyFreeSheaf.tensorOpenIso_hom]
  exact FiniteLocallyFreeSheaf.tensorOpenHom_id _ _

/-- The constant shtuka of `L ⊗ V` is the constant shtuka of `V`, tensored with `L`. This is the
comparison of `ofBundleLeftLinear`. -/
private def ofBundleActionObjIso (L : InvertibleSheaf X) (V : FixedRank X n) :
    (ofBundle ha c n x).obj (L ⊙ₗ V) ≅ L ⊙ₗ (ofBundle ha c n x).obj V :=
  isoMk (ModificationChain.isoMk (fun _ ↦
    FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj) fun j ↦
      -- The modifications of constant chains are identities, by definition.
      (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (actionObj_const_modification_hom _ _ j).symm))) <| by
    rw [ofBundle_obj_frobeniusIso, actionObj_frobeniusIso, ofBundle_obj_frobeniusIso]
    exact InvertibleSheaf.pullbackCompIsoOfEq_hom_app_comp_pullbackLineBundleTensorIso_hom _ L V.obj

private theorem ofBundleActionObjIso_hom_app (L : InvertibleSheaf X) (V : FixedRank X n)
    (j : Fin (m + 1)) :
    (ofBundleActionObjIso (ha := ha) (c := c) (x := x) L V).hom.hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj).hom :=
  congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)

private theorem ofBundleActionObjIso_inv_app (L : InvertibleSheaf X) (V : FixedRank X n)
    (j : Fin (m + 1)) :
    (ofBundleActionObjIso (ha := ha) (c := c) (x := x) L V).inv.hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso (pullback.snd S.hom f) L V.obj).inv :=
  congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)

private theorem ofBundle_map_app {V W : FixedRank X n} (g : V ⟶ W) (j : Fin (m + 1)) :
    ((ofBundle ha c n x).map g).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).map g.hom := by
  rw [ofBundle_map_hom_hom]
  -- All components of a morphism of constant chains are the given morphism, by definition.
  rfl

/-- The oplax half of `ofBundleLeftLinear`. On every bundle the axioms are those of
`FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso`. In each `exact`, the bundles of a constant
shtuka are the pullbacks of the given bundle, by definition (`ofBundle_obj_chain`). -/
@[instance_reducible]
private def ofBundleOplaxLeftLinear : (ofBundle ha c n x).OplaxLeftLinear (InvertibleSheaf X) where
  δₗ L V := (ofBundleActionObjIso L V).hom
  δₗ_naturality_left u V := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_app,
      actionHomLeft_hom_hom, ModificationChain.actionHomLeft_app, FixedRank.actionHomLeft_hom]
    exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom_naturality_left _ u V.obj
  δₗ_naturality_right L V W φ := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_app,
      actionHomRight_hom_hom, ModificationChain.actionHomRight_app, FixedRank.actionHomRight_hom]
    exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_hom_naturality_right _ L φ.hom
  δₗ_associativity L M V := hom_ext fun j ↦ by
    simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_app,
      actionAssocIso_hom_hom_hom_app, actionHomRight_hom_hom, ModificationChain.actionHomRight_app,
      FixedRank.actionAssocIso_hom_hom, comp_δ, InvertibleSheaf.toFiniteLocallyFree_δ,
      Category.comp_id]
    exact FiniteLocallyFreeSheaf.pullbackLineBundleTensorIso_tensor _ L M V.obj
  δₗ_unitality_inv V := by
    have h : (ofBundleActionObjIso (𝟙_ (InvertibleSheaf X)) V).hom ≫
        (λₗ ((ofBundle ha c n x).obj V)).hom = (ofBundle ha c n x).map (λₗ V).hom :=
      hom_ext fun j ↦ by
        simp only [comp_hom_hom_app, ofBundleActionObjIso_hom_app, ofBundle_map_app,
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
