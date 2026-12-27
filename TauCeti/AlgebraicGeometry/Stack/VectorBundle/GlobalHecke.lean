/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.ModificationChain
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
* `TauCeti.AlgebraicGeometry.heckeStack.objEquiv`: its points;
* `TauCeti.AlgebraicGeometry.heckeStack_comp_of_surjective`: repeating legs along a surjection does
  not change the Hecke stack;
* `TauCeti.AlgebraicGeometry.globalHecke`: the global Hecke stack over `X^I`;
* `TauCeti.AlgebraicGeometry.legsPoint`: the point of `X^I` given by a family of legs. Every point
  is of this form (`TauCeti.AlgebraicGeometry.legsPoint_comp_tautologicalLeg_self`).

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
      (preimage_legsCompl p t hy)).symm.core

variable {p n}

/-- The chain on `T ×_B X` corresponding to a point of the Hecke stack is the pullback along the
inverse of `pullbackFstBaseChangeIso f t` of the corresponding chain on `T ×_S (S ×_B X)`. -/
lemma objEquiv_functor (hy : ∀ i, t ≫ x i = y i) :
    (objEquiv p n t hy).functor = (modificationChainStack.objEquiv n
        (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left)).functor ⋙
      (ModificationChain.pullback (pullbackFstBaseChangeIso f t).inv fun j ↦
        (Scheme.eq_inv_preimage_of_eq_hom_preimage _ (preimage_legsCompl p t hy j)).le).core :=
  congrArg (fun F ↦ (modificationChainStack.objEquiv n
      (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x) (Over.mk t.left)).functor ⋙
        Functor.core F)
    (ModificationChain.pullbackEquivOfIso_inverse _ (preimage_legsCompl p t hy))

end Fibre

end heckeStack

section GlobalHecke

variable (f)

/-- The `i`-th tautological leg over the fibre power `X^I` of `X` over `B`: the `i`-th
projection. -/
abbrev tautologicalLeg (i : I) :
    Over.mk (WidePullback.base fun _ : I ↦ f) ⟶ Over.mk f :=
  Over.homMk (WidePullback.π (fun _ : I ↦ f) i) (WidePullback.π_arrow _ i)

/-- The **global Hecke stack** `Hecke_I^(I₁, …, I_k)` of `GL_n` over the fibre power `X^I` of
`f : X ⟶ B`, where `I_j` is the block `p ⁻¹' {j}`. It classifies chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of
vector bundles of rank `n`, in which `E_j ⤳ E_{j + 1}` is defined on
`legsCompl p (tautologicalLeg f) j`. This open is the complement of the scheme-theoretic images of
the graphs of the legs in the block of `j`, hence the complement of the graphs themselves when `f`
is separated; the legs are the point of `X^I`. It is the Hecke stack with the tautological legs. -/
abbrev globalHecke :
    LocallyDiscrete (Over (widePullback B (fun _ : I ↦ X) fun _ ↦ f))ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  heckeStack p n (tautologicalLeg f)

variable {f} {T : Over B} (y : I → (T ⟶ Over.mk f))

/-- The point of the fibre power `X^I` given by a family of legs. -/
def legsPoint : T ⟶ Over.mk (WidePullback.base fun _ : I ↦ f) :=
  (CategoryTheory.Limits.widePullbackRepresentableBy fun _ : I ↦ f).homEquiv.symm y

/-- The tautological legs pull back along the point of `X^I` given by a family of legs to this
family. -/
@[reassoc (attr := simp)]
lemma legsPoint_comp_tautologicalLeg (i : I) : legsPoint y ≫ tautologicalLeg f i = y i := by
  rw [legsPoint, ← CategoryTheory.Limits.widePullbackRepresentableBy_homEquiv_apply]
  exact congrFun (Equiv.apply_symm_apply _ y) i

/-- A point of the fibre power `X^I` is determined by its legs. -/
@[ext]
lemma hom_ext_tautologicalLeg {g g' : T ⟶ Over.mk (WidePullback.base fun _ : I ↦ f)}
    (h : ∀ i, g ≫ tautologicalLeg f i = g' ≫ tautologicalLeg f i) : g = g' := by
  refine (CategoryTheory.Limits.widePullbackRepresentableBy fun _ : I ↦ f).homEquiv.injective
    (funext fun i ↦ ?_)
  rw [CategoryTheory.Limits.widePullbackRepresentableBy_homEquiv_apply,
    CategoryTheory.Limits.widePullbackRepresentableBy_homEquiv_apply]
  exact h i

/-- Every point of the fibre power `X^I` is the one given by its legs. -/
@[simp]
lemma legsPoint_comp_tautologicalLeg_self (g : T ⟶ Over.mk (WidePullback.base fun _ : I ↦ f)) :
    legsPoint (fun i ↦ g ≫ tautologicalLeg f i) = g :=
  hom_ext_tautologicalLeg fun i ↦ legsPoint_comp_tautologicalLeg _ i

/-- **The points of the global Hecke stack.** If `f` is separated, the fibre of the global Hecke
stack over the `T`-point of `X^I` given by legs `(y_i)_{i ∈ I}` is the groupoid of chains of
modifications of rank `n` on `T ×_B X`, in which the `j`-th modification is an isomorphism away from
the graphs of the legs `y_i` with `p i = j`. It is the equivalence `heckeStack.objEquiv` for the
tautological legs, so that lemmas about the latter apply. -/
abbrev globalHecke.objEquiv [IsSeparated f] :
    (globalHecke f p n).obj (.mk (op (Over.mk (legsPoint y).left))) ≌
      Core (ModificationChain n (legsCompl p y)) :=
  heckeStack.objEquiv p n (legsPoint y) (legsPoint_comp_tautologicalLeg y)

end GlobalHecke

end

end TauCeti.AlgebraicGeometry
