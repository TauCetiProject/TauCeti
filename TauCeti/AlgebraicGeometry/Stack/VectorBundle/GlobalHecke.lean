/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.ModificationChain
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Concat.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic

/-!
# Hecke stacks of the general linear group

Let `f : X ⟶ B` be a morphism of schemes, for instance a smooth curve over a field, let `I` be a
finite set and let `p : I → Fin k` be an ordered partition of `I` into `k` possibly empty blocks.
For legs `(x_i)_{i ∈ I}`, points of `X` over `B` with values in a scheme `S` over `B`, the Hecke
stack `heckeStack p n x` over `S` classifies chains of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector
bundles of rank `n` on `S ×_B X`, in which `E_j ⤳ E_{j + 1}` is an isomorphism over the open
`legsCompl p x j`. This is the complement of the scheme-theoretic images of the graphs of the legs
`x_i` with `p i = j`, hence the complement of the graphs themselves when `f` is separated. The
global Hecke stack `globalHecke f p n` is the case of the tautological legs over the fibre power
`S = X^I`. These are the chains of the Beilinson–Drinfeld Grassmannian `bdGrassmannian f p n`,
without the trivialization of the last bundle. The modifications have arbitrary poles.

If `f` is separated, the fibre of `heckeStack p n x` over `T ⟶ S` is the groupoid of chains of
modifications on `T ×_B X` along the pullbacks of the legs to `T` (`heckeStack.objEquiv`). So the
fibre of the global Hecke stack over a `T`-point `(x_i)_{i ∈ I}` of `X^I` consists of the chains on
`T ×_B X` modified at the `x_i`.

## Main declarations

* `TauCeti.AlgebraicGeometry.heckeStack`: the stack of Hecke modifications at given legs. It
  abbreviates a `TauCeti.AlgebraicGeometry.modificationChainStack`, so
  `TauCeti.AlgebraicGeometry.modificationChainStack.isStack_fpqcTopology` and
  `TauCeti.AlgebraicGeometry.modificationChainStack.isStack_fppfTopology` show that it is a stack,
  and `TauCeti.AlgebraicGeometry.modificationChainStack.isEquivalence_bundle_app` that for the empty
  chain it is the stack of vector bundles;
* `TauCeti.AlgebraicGeometry.heckeStack.bundle`: the projections to the bundles `E_j`;
* `TauCeti.AlgebraicGeometry.heckeStack.objEquiv`: its points, compatibly with the projections to
  the bundles (`TauCeti.AlgebraicGeometry.heckeStack.objEquivCompBundleIso`);
* `TauCeti.AlgebraicGeometry.heckeStack.sumObjEquiv`: the points of the Hecke stack for two families
  of legs, with the blocks of the second following those of the first, are the composable pairs of
  a chain modified at the first family and a chain modified at the second;
* `TauCeti.AlgebraicGeometry.heckeStack_comp_of_surjective`: repeating legs along a surjection does
  not change the Hecke stack;
* `TauCeti.AlgebraicGeometry.globalHecke`: the global Hecke stack over `X^I`;
* `TauCeti.AlgebraicGeometry.globalHecke.objEquiv`: its points over the point of `X^I` given by a
  family of legs (`TauCeti.CategoryTheory.Limits.widePullbackOverLift`).

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe w w' u

noncomputable section

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} [Fintype I] {k : ℕ} (p : I → Fin k) (n : ℕ)
  {S : Over B} (x : I → (S ⟶ Over.mk f))

/-- The **Hecke stack** over `S` with legs `(x_i)_{i ∈ I}`, points of `X` over `B` with values in
`S`: it classifies chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles of rank `n` on `S ×_B X`, in which
`E_j ⤳ E_{j + 1}` is defined on `legsCompl p x j`. This open is the complement of the
scheme-theoretic images of the graphs of the legs `x_i` with `p i = j`, hence the complement of the
graphs themselves when `f` is separated. -/
abbrev heckeStack : LocallyDiscrete (Over S.left)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  modificationChainStack n (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x)

/-- **Repeating legs along a surjection does not change the Hecke stack.** If the legs
`(y_{ζ i})_{i ∈ I}` repeat the legs `(y_j)_{j ∈ J}` along a surjection `ζ : I → J`, both families
have the same Hecke stack. -/
theorem heckeStack_comp_of_surjective {J : Type w'} [Fintype J] {ζ : I → J} (hζ : ζ.Surjective)
    (q : J → Fin k) (y : J → (S ⟶ Over.mk f)) :
    heckeStack (q ∘ ζ) n (y ∘ ζ) = heckeStack q n y :=
  congrArg (modificationChainStack n (Y := Over.mk (pullback.fst S.hom f)))
    (funext (legsCompl_comp_of_surjective hζ q y))

namespace heckeStack

/-- The projection of the Hecke stack to the stack of vector bundles of rank `n` on `S ×_B X`, which
sends a chain to its `j`-th bundle. The endpoint projections are the cases `j = 0` and
`j = Fin.last k`. -/
abbrev bundle (j : Fin (k + 1)) :
    heckeStack p n x ⟶ vectorBundleStack n (Over.mk (pullback.fst S.hom f)) :=
  modificationChainStack.bundle n _ j

section Fibre

variable {x} {T : Over B} (t : T ⟶ S)

variable [IsSeparated f] {y : I → (T ⟶ Over.mk f)}

/-- **The points of the Hecke stack.** If `f` is separated, the fibre of the Hecke stack with legs
`x_i` over `t : T ⟶ S` is the groupoid of chains of modifications of rank `n` on `T ×_B X`, in which
the `j`-th modification is an isomorphism away from the graphs of the legs `y_i = t ≫ x_i` with
`p i = j`. -/
def objEquiv (hy : ∀ i, t ≫ x i = y i) :
    (heckeStack p n x).obj (.mk (op (Over.mk t.left))) ≌
      Core (ModificationChain n (legsCompl p y)) :=
  (modificationChainStack.objEquiv n (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) _).trans
    (ModificationChain.pullbackEquivOfIso (pullbackFstBaseChangeIso f t)
      (fun j ↦ (preimage_legsCompl p t hy j).le)
      fun j ↦ (inv_preimage_preimage_legsCompl p t hy j).ge).symm.core

variable {p n}

/-- The equivalence `heckeStack.objEquiv` is composed of `modificationChainStack.objEquiv` and
pullback of chains along the inverse of `pullbackFstBaseChangeIso f t`. This describes its unit and
counit; the next two lemmas describe its functor and its inverse. -/
lemma objEquiv_def (hy : ∀ i, t ≫ x i = y i) :
    objEquiv p n t hy = (modificationChainStack.objEquiv n (Y := Over.mk (pullback.fst S.hom f))
      (legsCompl p x) (Over.mk t.left)).trans
        (ModificationChain.pullbackEquivOfIso (pullbackFstBaseChangeIso f t)
          (fun j ↦ (preimage_legsCompl p t hy j).le)
          fun j ↦ (inv_preimage_preimage_legsCompl p t hy j).ge).symm.core := (rfl)

/-- The chain on `T ×_B X` corresponding to a point of the Hecke stack is the pullback along the
inverse of `pullbackFstBaseChangeIso f t` of the corresponding chain on `T ×_S (S ×_B X)`. -/
lemma objEquiv_functor (hy : ∀ i, t ≫ x i = y i) :
    (objEquiv p n t hy).functor = (modificationChainStack.objEquiv n
        (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left)).functor ⋙
      (ModificationChain.pullback (pullbackFstBaseChangeIso f t).inv fun j ↦
        (inv_preimage_preimage_legsCompl p t hy j).ge).core :=
  -- The functor of `e.trans e'.symm.core` is `e.functor ⋙ e'.inverse.core` by definition.
  congrArg (fun F ↦ (modificationChainStack.objEquiv n
      (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left)).functor ⋙
        Functor.core F)
    (ModificationChain.pullbackEquivOfIso_inverse _ (fun j ↦ (preimage_legsCompl p t hy j).le) _)

/-- The point of the Hecke stack corresponding to a chain on `T ×_B X` is the point corresponding to
its pullback along `pullbackFstBaseChangeIso f t`, a chain on `T ×_S (S ×_B X)`. -/
lemma objEquiv_inverse (hy : ∀ i, t ≫ x i = y i) :
    (objEquiv p n t hy).inverse =
      (ModificationChain.pullback (pullbackFstBaseChangeIso f t).hom fun j ↦
        (preimage_legsCompl p t hy j).le).core ⋙ (modificationChainStack.objEquiv n
          (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left)).inverse :=
  -- The inverse of `e.trans e'.symm.core` is `e'.functor.core ⋙ e.inverse` by definition.
  congrArg (fun F ↦ Functor.core F ⋙ (modificationChainStack.objEquiv n
      (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left)).inverse)
    (ModificationChain.pullbackEquivOfIso_functor _ _
      fun j ↦ (inv_preimage_preimage_legsCompl p t hy j).ge)

/-- The bundles of the chain on `T ×_B X` corresponding to a point of the Hecke stack are the vector
bundles corresponding to the projections of the point. -/
@[simp]
lemma objEquiv_functor_obj_bundle (hy : ∀ i, t ≫ x i = y i)
    (z : (heckeStack p n x).obj (.mk (op (Over.mk t.left)))) (j : Fin (k + 1)) :
    ((objEquiv p n t hy).functor.obj z).of.bundle j =
      ((vectorBundleStack.baseChangeObjEquiv n f t).functor.obj
        (((bundle p n x j).app (.mk (op (Over.mk t.left)))).toFunctor.obj z)).of :=
  -- The bundles of the pullback of a chain are the pullbacks of its bundles, by definition.
  congrArg (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).obj
    (modificationChainStack.objEquiv_functor_obj_bundle z j)

variable (p n) in
/-- The `j`-th bundle of the chain on `T ×_B X` corresponding to a point of the Hecke stack is the
vector bundle corresponding to the image of the point under `bundle p n x j`, naturally in the
point. -/
def objEquivCompBundleIso (hy : ∀ i, t ≫ x i = y i) (j : Fin (k + 1)) :
    (objEquiv p n t hy).functor ⋙ (ModificationChain.bundleFunctor n (legsCompl p y) j).core ≅
      ((bundle p n x j).app (.mk (op (Over.mk t.left)))).toFunctor ⋙
        (vectorBundleStack.baseChangeObjEquiv n f t).functor :=
  -- Pullback of chains is pullback of the bundles by definition, so this is the comparison
  -- `modificationChainStack.objEquivCompBundleIso` pulled back along `pullbackFstBaseChangeIso`.
  Functor.isoWhiskerRight (modificationChainStack.objEquivCompBundleIso n
      (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left) j)
    (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).core

/-- The components of `objEquivCompBundleIso` are the equalities of
`objEquiv_functor_obj_bundle`. -/
@[simp]
lemma objEquivCompBundleIso_hom_app (hy : ∀ i, t ≫ x i = y i) (j : Fin (k + 1))
    (z : (heckeStack p n x).obj (.mk (op (Over.mk t.left)))) :
    (objEquivCompBundleIso p n t hy j).hom.app z =
      eqToHom (congrArg Core.mk (objEquiv_functor_obj_bundle t hy z j)) :=
  -- By the definition of `objEquivCompBundleIso` as a whiskering.
  (congrArg (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).core.map
    (modificationChainStack.objEquivCompBundleIso_hom_app j z)).trans (eqToHom_map _ _)

/-- The components of the inverse of `objEquivCompBundleIso` are the equalities of
`objEquiv_functor_obj_bundle`. -/
@[simp]
lemma objEquivCompBundleIso_inv_app (hy : ∀ i, t ≫ x i = y i) (j : Fin (k + 1))
    (z : (heckeStack p n x).obj (.mk (op (Over.mk t.left)))) :
    (objEquivCompBundleIso p n t hy j).inv.app z =
      eqToHom (congrArg Core.mk (objEquiv_functor_obj_bundle t hy z j).symm) :=
  -- By the definition of `objEquivCompBundleIso` as a whiskering.
  (congrArg (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).core.map
    (modificationChainStack.objEquivCompBundleIso_inv_app j z)).trans (eqToHom_map _ _)

section Sum

variable {J : Type w'} [Fintype J] {l : ℕ} (q : J → Fin l) {x' : J → (S ⟶ Over.mk f)}
  {y' : J → (T ⟶ Over.mk f)}

variable (p n) in
/-- **Concatenation of Hecke modifications, on points.** Let `x_i` and `x'_j` be two families of
legs with ordered partitions `p` into `k` blocks and `q` into `l` blocks. If `f` is separated, a
point over `T` of the Hecke stack for all these legs, with the blocks of `q` following those of `p`,
is a composable pair of chains on `T ×_B X`: a chain `E₀ ⤳ ⋯ ⤳ E_k` modified at the `x_i`, a chain
`F₀ ⤳ ⋯ ⤳ F_l` modified at the `x'_j`, and an isomorphism `E_k ≅ F₀`. -/
def sumObjEquiv (hy : ∀ i, t ≫ x i = y i) (hy' : ∀ j, t ≫ x' j = y' j) :
    (heckeStack (Sum.elim (Fin.castAdd l ∘ p) (Fin.natAdd k ∘ q)) n (Sum.elim x x')).obj
        (.mk (op (Over.mk t.left))) ≌
      Core (ModificationChain.ComposablePair n (legsCompl p y) (legsCompl q y')) :=
  (objEquiv _ n t (y := Sum.elim y y') (Sum.rec hy hy')).trans
    (ModificationChain.concatEquivalence n (legsCompl_sumElim p q y y')).symm.core

/-- The equivalence `heckeStack.sumObjEquiv` is composed of `heckeStack.objEquiv` and the splitting
of chains. This describes its unit and counit; the next two lemmas describe its functor and its
inverse. -/
lemma sumObjEquiv_def (hy : ∀ i, t ≫ x i = y i) (hy' : ∀ j, t ≫ x' j = y' j) :
    sumObjEquiv p n t q hy hy' = (objEquiv _ n t (y := Sum.elim y y') (Sum.rec hy hy')).trans
      (ModificationChain.concatEquivalence n (legsCompl_sumElim p q y y')).symm.core := (rfl)

/-- The composable pair corresponding to a point of the Hecke stack is obtained by splitting the
corresponding chain. -/
lemma sumObjEquiv_functor (hy : ∀ i, t ≫ x i = y i) (hy' : ∀ j, t ≫ x' j = y' j) :
    (sumObjEquiv p n t q hy hy').functor =
      (objEquiv _ n t (y := Sum.elim y y') (Sum.rec hy hy')).functor ⋙
        (ModificationChain.split n (legsCompl_sumElim p q y y')).core :=
  -- The functor of `e.trans e'.symm.core` is `e.functor ⋙ e'.inverse.core` by definition.
  congrArg (fun F ↦ (objEquiv _ n t (y := Sum.elim y y') (Sum.rec hy hy')).functor ⋙
    Functor.core F) (ModificationChain.concatEquivalence_inverse n _)

/-- The point of the Hecke stack corresponding to a composable pair is the point corresponding to
its concatenation. -/
lemma sumObjEquiv_inverse (hy : ∀ i, t ≫ x i = y i) (hy' : ∀ j, t ≫ x' j = y' j) :
    (sumObjEquiv p n t q hy hy').inverse =
      (ModificationChain.concat n (legsCompl_sumElim p q y y')).core ⋙
        (objEquiv _ n t (y := Sum.elim y y') (Sum.rec hy hy')).inverse :=
  -- The inverse of `e.trans e'.symm.core` is `e'.functor.core ⋙ e.inverse` by definition.
  congrArg (fun F ↦ Functor.core F ⋙
    (objEquiv _ n t (y := Sum.elim y y') (Sum.rec hy hy')).inverse)
      (ModificationChain.concatEquivalence_functor n _)

end Sum

end Fibre

end heckeStack

section GlobalHecke

variable (f)

/-- The `i`-th tautological leg over the fibre power `X^I` of `X` over `B`: the `i`-th
projection. -/
abbrev tautologicalLeg (i : I) :
    Over.mk (WidePullback.base fun _ : I ↦ f) ⟶ Over.mk f :=
  CategoryTheory.Limits.widePullbackOverπ (fun _ : I ↦ f) i

/-- The **global Hecke stack** `Hecke_I^(I₁, …, I_k)` of `GL_n` over the fibre power `X^I` of
`f : X ⟶ B`, where `I_{j + 1}` is the block `p ⁻¹' {j}` for `j : Fin k`. It classifies chains
`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles of rank `n`, in which `E_j ⤳ E_{j + 1}` is defined on
`legsCompl p (tautologicalLeg f) j`. This open is the complement of the scheme-theoretic images of
the graphs of the legs in the block of `j`, hence the complement of the graphs themselves when `f`
is separated; the legs are the point of `X^I`. It is the Hecke stack with the tautological legs. -/
abbrev globalHecke :
    LocallyDiscrete (Over (widePullback B (fun _ : I ↦ X) fun _ ↦ f))ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  heckeStack p n (tautologicalLeg f)

variable {f} {T : Over B} (y : I → (T ⟶ Over.mk f))

/-- **The points of the global Hecke stack.** If `f` is separated, the fibre of the global Hecke
stack over the `T`-point of `X^I` given by legs `(y_i)_{i ∈ I}` is the groupoid of chains of
modifications of rank `n` on `T ×_B X`, in which the `j`-th modification is an isomorphism away from
the graphs of the legs `y_i` with `p i = j`. It is the equivalence `heckeStack.objEquiv` for the
tautological legs, so that lemmas about the latter apply. -/
abbrev globalHecke.objEquiv [IsSeparated f] :
    (globalHecke f p n).obj
        (.mk (op (Over.mk (CategoryTheory.Limits.widePullbackOverLift y).left))) ≌
      Core (ModificationChain n (legsCompl p y)) :=
  heckeStack.objEquiv p n (CategoryTheory.Limits.widePullbackOverLift y)
    (CategoryTheory.Limits.widePullbackOverLift_comp_widePullbackOverπ y)

end GlobalHecke

end

end TauCeti.AlgebraicGeometry
