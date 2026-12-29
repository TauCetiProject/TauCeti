/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.LineBundleAction
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom

/-!
# Line bundles on the curve act on global shtukas by tensoring

Let `X` be a scheme over a finite field `k`, let `S` be a `k`-scheme, and let `E` be a global shtuka
over `S` with vector bundles `E_j` on `S × X`. For a line bundle `L` on `X` with pullback `L_S` to
`S × X`, the bundles `L_S ⊗ E_j` form a global shtuka with the same legs: the modifications are
those of `E` tensored with `L_S`, and the Frobenius isomorphism uses the canonical isomorphism
`(Frob_S × id_X)^* L_S ≅ L_S`, which exists because `L` does not depend on `S`. This file proves
that `L ↦ L_S ⊗ E` is an action of the monoidal category of line bundles on `X`.

The isomorphisms `L ⊙ₗ -` are the central translations of the stack of shtukas for `GL_n`: a line
bundle on `X` is a `𝔾_m`-bundle, and `𝔾_m` is the centre of `GL_n`.

## Main declarations

* `InvertibleSheaf.pullbackSnd`: the functor `L ↦ L_S`, valued in finite locally free sheaves.
* `InvertibleSheaf.pullbackSndFrobeniusIso`: the isomorphism `(Frob_S × id_X)^* L_S ≅ L_S`, an
  isomorphism of monoidal functors.
* `InvertibleSheaf.frobeniusTensorIso`: the tensor product of `(Frob_S × id_X)^* A ≅ B` with `L`.
* The instance `MonoidalLeftAction (InvertibleSheaf X) (GlobalShtuka ha c n x)`, with component
  lemmas `GlobalShtuka.actionObj_chain`, `GlobalShtuka.actionObj_frobeniusIso` and others.

By `InvertibleSheaf.actionLeftEquivalence`, every `L` acts by an autoequivalence.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §2, where the quotient of the stack of shtukas by a lattice in the
  centre is taken with respect to these translations.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {m : ℕ}

namespace InvertibleSheaf

variable (f S) in
/-- The pullback `L_S` of a line bundle `L` on `X` to `S × X`, as a finite locally free sheaf. -/
abbrev pullbackSnd : InvertibleSheaf X ⥤ FiniteLocallyFreeSheaf (Limits.pullback S.hom f) :=
  pullback (pullback.snd S.hom f) ⋙ toFiniteLocallyFree _

variable (f S) in
/-- The canonical isomorphism `(Frob_S × id_X)^* L_S ≅ L_S` for line bundles `L` on `X`. -/
def pullbackSndFrobeniusIso (ha : Nat.card k = p ^ a) :
    pullbackSnd f S ⋙ FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) ≅ pullbackSnd f S :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullback (pullback.snd S.hom f))
      (toFiniteLocallyFreeCompPullbackIso _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompIsoOfEq
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)) (toFiniteLocallyFree _)

instance isMonoidal_pullbackSndFrobeniusIso_hom (ha : Nat.card k = p ^ a) :
    NatTrans.IsMonoidal (pullbackSndFrobeniusIso f S ha).hom := by
  simp only [pullbackSndFrobeniusIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

section FrobeniusTensor

variable {ha : Nat.card k = p ^ a} {A A' B B' : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}

/-- Tensor an isomorphism `φ : (Frob_S × id_X)^* A ≅ B` with a line bundle `L` on `X`: since
`(Frob_S × id_X)^* L_S ≅ L_S`, this is an isomorphism `(Frob_S × id_X)^* (L_S ⊗ A) ≅ L_S ⊗ B`. -/
def frobeniusTensorIso (L : InvertibleSheaf X)
    (φ : (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj A ≅ B) :
    (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj
        ((pullbackSnd f S).obj L ⊗ A) ≅ (pullbackSnd f S).obj L ⊗ B :=
  (Functor.Monoidal.μIso _ _ _).symm ≪≫ tensorIso ((pullbackSndFrobeniusIso f S ha).app L) φ

variable (φ : (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj A ≅ B)
  (ψ : (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj A' ≅ B')

/-- The isomorphism `frobeniusTensorIso L φ` is the tensor comparison of `(Frob_S × id_X)^*`,
followed by the tensor product of `(Frob_S × id_X)^* L_S ≅ L_S` with `φ`. -/
theorem frobeniusTensorIso_hom (L : InvertibleSheaf X) :
    (frobeniusTensorIso L φ).hom = δ (FiniteLocallyFreeSheaf.pullback _) _ A ≫
      ((pullbackSndFrobeniusIso f S ha).hom.app L ⊗ₘ φ.hom) :=
  (rfl)

/-- The inverse of `frobeniusTensorIso L φ` in terms of the tensor comparison of
`(Frob_S × id_X)^*`. -/
theorem frobeniusTensorIso_inv (L : InvertibleSheaf X) :
    (frobeniusTensorIso L φ).inv = ((pullbackSndFrobeniusIso f S ha).inv.app L ⊗ₘ φ.inv) ≫
      μ (FiniteLocallyFreeSheaf.pullback _) _ A :=
  (rfl)

private theorem frobeniusTensorIso_hom_eq (L : InvertibleSheaf X) :
    (frobeniusTensorIso L φ).hom = Functor.tensorObjHom
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)) (𝟭 _)
      ((pullbackSndFrobeniusIso f S ha).hom.app L) φ.hom := by
  rw [Functor.tensorObjHom_def, frobeniusTensorIso_hom]
  -- The tensor comparisons of the identity functor are identities.
  exact congr(_ ≫ $((Category.comp_id _).symm))

/-- The isomorphism `frobeniusTensorIso` is natural in the line bundle. -/
@[reassoc]
theorem frobeniusTensorIso_hom_naturality_left {L M : InvertibleSheaf X} (u : L ⟶ M) :
    (frobeniusTensorIso L φ).hom ≫ (pullbackSnd f S).map u ▷ B =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
          ((pullbackSnd f S).map u ▷ A) ≫ (frobeniusTensorIso M φ).hom := by
  rw [frobeniusTensorIso_hom_eq, frobeniusTensorIso_hom_eq]
  exact Functor.tensorObjHom_id_app_comp_whiskerRight
    (pullbackSndFrobeniusIso f S ha).hom φ.hom u

/-- The isomorphism `frobeniusTensorIso` is natural in `φ`. -/
@[reassoc]
theorem frobeniusTensorIso_hom_naturality_right (L : InvertibleSheaf X) (g : A ⟶ A') (g' : B ⟶ B')
    (h : φ.hom ≫ g' = (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map g ≫ ψ.hom) :
    (frobeniusTensorIso L φ).hom ≫ (pullbackSnd f S).obj L ◁ g' =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
          ((pullbackSnd f S).obj L ◁ g) ≫ (frobeniusTensorIso L ψ).hom := by
  rw [frobeniusTensorIso_hom_eq, frobeniusTensorIso_hom_eq]
  exact Functor.tensorObjHom_comp_map_whiskerLeft (G := 𝟭 _) _ h

/-- Tensoring `φ` with `L ⊗ M` is tensoring it with `M` and then with `L`. -/
theorem frobeniusTensorIso_tensor (L M : InvertibleSheaf X) :
    (frobeniusTensorIso (L ⊗ M) φ).hom ≫ δ (pullbackSnd f S) L M ▷ B ≫ (α_ _ _ B).hom =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
          (δ (pullbackSnd f S) L M ▷ A ≫ (α_ _ _ A).hom) ≫
        (frobeniusTensorIso L (frobeniusTensorIso M φ)).hom := by
  rw [frobeniusTensorIso_hom_eq, frobeniusTensorIso_hom_eq, frobeniusTensorIso_hom_eq]
  exact Functor.tensorObjHom_id_app_tensor (pullbackSndFrobeniusIso f S ha).hom φ.hom L M

/-- Tensoring `φ` with the trivial line bundle does nothing. -/
theorem frobeniusTensorIso_unit :
    (frobeniusTensorIso (𝟙_ (InvertibleSheaf X)) φ).hom ≫ η (pullbackSnd f S) ▷ B ≫ (λ_ B).hom =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
          (η (pullbackSnd f S) ▷ A ≫ (λ_ A).hom) ≫ φ.hom := by
  rw [frobeniusTensorIso_hom_eq]
  exact Functor.tensorObjHom_id_app_unit (pullbackSndFrobeniusIso f S ha).hom φ.hom

end FrobeniusTensor

end InvertibleSheaf

namespace GlobalShtuka

variable {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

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

/-- The global shtuka `L ⊗ E`, for a line bundle `L` on `X`. It is the value `L ⊙ₗ E` of the action
of line bundles on global shtukas, which should be used instead. -/
@[expose]
def tensorLineBundle (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) : GlobalShtuka ha c n x :=
  letI := chainAction (c := c) (n := n) (x := x)
  mk (L ⊙ₗ E.chain) (L.frobeniusTensorIso E.frobeniusIso)

private theorem tensorLineBundle_frobeniusIso (L : InvertibleSheaf X)
    (E : GlobalShtuka ha c n x) :
    (tensorLineBundle L E).frobeniusIso = L.frobeniusTensorIso E.frobeniusIso :=
  mk_frobeniusIso _ _

private theorem frobenius_comm {L M : InvertibleSheaf X} {E F : GlobalShtuka ha c n x}
    (φ : (tensorLineBundle L E).chain ⟶ (tensorLineBundle M F).chain)
    (h : (L.frobeniusTensorIso E.frobeniusIso).hom ≫ φ.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (φ.app 0) ≫
        (M.frobeniusTensorIso F.frobeniusIso).hom) :
    (tensorLineBundle L E).frobeniusIso.hom ≫ φ.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (φ.app 0) ≫
        (tensorLineBundle M F).frobeniusIso.hom := by
  rw [tensorLineBundle_frobeniusIso, tensorLineBundle_frobeniusIso]
  exact h

/-- Line bundles on `X` act on global shtukas by tensoring all bundles with the pullback to
`S × X`. -/
instance : MonoidalLeftAction (InvertibleSheaf X) (GlobalShtuka ha c n x) :=
  letI := chainAction (c := c) (n := n) (x := x)
  { actionObj := tensorLineBundle
    -- The proofs are `by` blocks because they use private lemmas and this body is exposed.
    actionHomLeft u E := homMk (u ⊵ₗ E.chain) (by
      exact frobenius_comm _
        (InvertibleSheaf.frobeniusTensorIso_hom_naturality_left E.frobeniusIso u))
    actionHomRight L E F φ := homMk (L ⊴ₗ φ.hom.hom) (by
      exact frobenius_comm _
        (InvertibleSheaf.frobeniusTensorIso_hom_naturality_right E.frobeniusIso F.frobeniusIso
          L _ _ (frobeniusIso_hom_app_last φ)))
    actionAssocIso L M E := isoMk (αₗ L M E.chain) (by
      refine frobenius_comm (L := L ⊗ M) (M := L) (F := tensorLineBundle M E) _ ?_
      rw [tensorLineBundle_frobeniusIso, chainAction_actionAssocIso_hom_app,
        chainAction_actionAssocIso_hom_app]
      exact InvertibleSheaf.frobeniusTensorIso_tensor E.frobeniusIso L M)
    actionUnitIso E := isoMk (λₗ E.chain) (by
      rw [chainAction_actionUnitIso_hom_app, chainAction_actionUnitIso_hom_app,
        tensorLineBundle_frobeniusIso]
      exact InvertibleSheaf.frobeniusTensorIso_unit E.frobeniusIso)
    actionHom_def _ _ := rfl
    actionHomRight_id L E := (forget ha c n x).map_injective (actionHomRight_id L E.chain)
    id_actionHomLeft L E := (forget ha c n x).map_injective (id_actionHomLeft L E.chain)
    actionHom_comp u v φ ψ := (forget ha c n x).map_injective <| by
      have h := actionHom_comp u v φ.hom.hom ψ.hom.hom
      simp only [actionHom_def] at h
      exact h
    actionAssocIso_hom_naturality u v φ := (forget ha c n x).map_injective <| by
      have h := actionAssocIso_hom_naturality u v φ.hom.hom
      simp only [actionHom_def] at h
      exact h
    actionUnitIso_hom_naturality φ := (forget ha c n x).map_injective
      (actionUnitIso_hom_naturality φ.hom.hom)
    whiskerLeft_actionHomLeft L _ _ u E := (forget ha c n x).map_injective
      (whiskerLeft_actionHomLeft L u E.chain)
    whiskerRight_actionHomLeft L u E := (forget ha c n x).map_injective
      (whiskerRight_actionHomLeft L u E.chain)
    associator_actionHom L M N E := (forget ha c n x).map_injective
      (associator_actionHom L M N E.chain)
    leftUnitor_actionHom L E := (forget ha c n x).map_injective (leftUnitor_actionHom L E.chain)
    rightUnitor_actionHom L E := (forget ha c n x).map_injective (rightUnitor_actionHom L E.chain) }

/-- The chain of `L ⊙ₗ E` is the chain of `E`, tensored with the pullback of `L` to `S × X`. -/
@[simp]
theorem actionObj_chain (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (L ⊙ₗ E).chain = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊙ₗ E.chain :=
  (rfl)

/-- The Frobenius isomorphism of `L ⊙ₗ E` is that of `E`, tensored with the canonical isomorphism
`(Frob_S × id_X)^* L_S ≅ L_S`. -/
@[simp]
theorem actionObj_frobeniusIso (L : InvertibleSheaf X) (E : GlobalShtuka ha c n x) :
    (L ⊙ₗ E).frobeniusIso = L.frobeniusTensorIso E.frobeniusIso :=
  tensorLineBundle_frobeniusIso L E

/-- A morphism of line bundles acts on the chain of a global shtuka through its pullback. -/
@[simp]
theorem actionHomLeft_hom_hom {L M : InvertibleSheaf X} (u : L ⟶ M) (E : GlobalShtuka ha c n x) :
    (u ⊵ₗ E).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).map u ⊵ₗ E.chain :=
  (rfl)

/-- A line bundle acts on a morphism of global shtukas through its action on chains. -/
@[simp]
theorem actionHomRight_hom_hom (L : InvertibleSheaf X) {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (L ⊴ₗ φ).hom.hom = (InvertibleSheaf.pullback (pullback.snd S.hom f)).obj L ⊴ₗ φ.hom.hom :=
  (rfl)

/-- On every bundle, the associativity isomorphism of the action is the tensor comparison of the
pullback of line bundles to `S × X`, followed by the associator. -/
@[simp]
theorem actionAssocIso_hom_hom_hom_app (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    (αₗ L M E).hom.hom.hom.app j = δ (InvertibleSheaf.pullbackSnd f S) L M ▷
      (E.chain.bundle j).obj ≫ (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
        ((InvertibleSheaf.pullbackSnd f S).obj M) (E.chain.bundle j).obj).hom :=
  chainAction_actionAssocIso_hom_app L M E.chain j

/-- The inverse of the associativity isomorphism of the action, on every bundle. -/
@[simp]
theorem actionAssocIso_inv_hom_hom_app (L M : InvertibleSheaf X) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    (αₗ L M E).inv.hom.hom.app j = (α_ ((InvertibleSheaf.pullbackSnd f S).obj L)
      ((InvertibleSheaf.pullbackSnd f S).obj M) (E.chain.bundle j).obj).inv ≫
        μ (InvertibleSheaf.pullbackSnd f S) L M ▷ (E.chain.bundle j).obj :=
  chainAction_actionAssocIso_inv_app L M E.chain j

/-- On every bundle, the unit isomorphism of the action is the unit comparison of the pullback of
line bundles to `S × X`, followed by the left unitor. -/
@[simp]
theorem actionUnitIso_hom_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (λₗ[InvertibleSheaf X] E).hom.hom.hom.app j =
      η (InvertibleSheaf.pullbackSnd f S) ▷ (E.chain.bundle j).obj ≫
        (λ_ (E.chain.bundle j).obj).hom :=
  chainAction_actionUnitIso_hom_app E.chain j

/-- The inverse of the unit isomorphism of the action, on every bundle. -/
@[simp]
theorem actionUnitIso_inv_hom_hom_app (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (λₗ[InvertibleSheaf X] E).inv.hom.hom.app j =
      (λ_ (E.chain.bundle j).obj).inv ≫
        ε (InvertibleSheaf.pullbackSnd f S) ▷ (E.chain.bundle j).obj :=
  chainAction_actionUnitIso_inv_app E.chain j

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
