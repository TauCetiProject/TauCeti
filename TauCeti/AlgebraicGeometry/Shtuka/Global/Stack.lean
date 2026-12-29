/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Basic
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Frobenius
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.GlobalHecke
public import TauCeti.CategoryTheory.Inserter.Map
import TauCeti.CategoryTheory.Equivalence.Trans
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# The moduli stack of global shtukas of the general linear group

Let `k` be a finite field with `q` elements, let `f : X ⟶ Spec k`, for instance a smooth curve, and
let `S` be a scheme over `k`. For legs `(x_i)_{i ∈ I}`, points of `X` with values in `S`, and an
ordered partition `c : I → Fin m` of the legs, this file defines the stack `shtukaStack ha c n x`
over `S` of global shtukas of rank `n`. It classifies the chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of the Hecke
stack `heckeStack c n x` together with an isomorphism `(Frob × id_X)^* E₀ ≅ E_m`. So it is the
iso-inserter of two morphisms from the Hecke stack to the stack of vector bundles: the first bundle
followed by the Frobenius twist `vectorBundleStack.frobenius`, and the last bundle. In particular it
is a stack in groupoids for the fpqc and fppf topologies.

The _moduli stack of global shtukas_ `globalShtukaStack f ha c n` is the case of the tautological
legs over the fibre power `S = X^I`. If `f` is separated, its fibre over a `T`-point
`(y_i)_{i ∈ I}` of `X^I` is the groupoid of global shtukas `GlobalShtuka ha c n y` over `T` with
legs `y_i` (`globalShtukaStack.objEquiv`).

The iso-inserter is defined as the 2-fibre product of the morphism `E ↦ ((Frob × id_X)^* E₀, E_m)`,
from the Hecke stack to pairs of vector bundles, with the diagonal. The literature often describes
the same stack as the 2-fibre product of `E ↦ (E₀, E_m)` with the graph of the Frobenius twist. The
modifications have arbitrary poles, so no algebraicity is claimed.

## Main declarations

* `TauCeti.AlgebraicGeometry.shtukaStack`: the stack of global shtukas with given legs. It
  abbreviates a `TauCeti.Stack.isoInserter`, whose API gives for instance morphisms into it
  (`TauCeti.Stack.isoInserter.lift`);
* `TauCeti.AlgebraicGeometry.shtukaStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.shtukaStack.isStack_fppfTopology`: it is a stack;
* `TauCeti.AlgebraicGeometry.shtukaStack.chain`, `TauCeti.AlgebraicGeometry.shtukaStack.bundle`: the
  projections to the Hecke stack and to the bundles;
* `TauCeti.AlgebraicGeometry.shtukaStack.frobeniusIso`: the universal Frobenius isomorphism;
* `TauCeti.AlgebraicGeometry.shtukaStack.objEquiv`: its points are global shtukas, compatibly with
  the chains (`TauCeti.AlgebraicGeometry.shtukaStack.objEquiv_functor_comp_core_forget`) and the
  Frobenius isomorphisms
  (`TauCeti.AlgebraicGeometry.shtukaStack.objEquiv_functor_obj_frobeniusIso_hom`). The
  point given by a global shtuka is described by
  `TauCeti.AlgebraicGeometry.shtukaStack.chain_app_obj_objEquiv_inverse_obj` and
  `TauCeti.AlgebraicGeometry.shtukaStack.map_structureIso_objEquiv_inverse_obj_hom`;
* `TauCeti.AlgebraicGeometry.shtukaStack_comp_of_surjective`: repeating legs along a surjection does
  not change the stack;
* `TauCeti.AlgebraicGeometry.globalShtukaStack`: the moduli stack of global shtukas over `X^I`;
* `TauCeti.AlgebraicGeometry.globalShtukaStack.objEquiv`: its points over the point of `X^I` given
  by a family of legs.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {m : ℕ}

/-- The **stack of global shtukas** of rank `n` over `S` with legs `(x_i)_{i ∈ I}`, points of `X`
with values in `S`, and ordered partition `c : I → Fin m` of the legs. It classifies chains
`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of the Hecke stack `heckeStack c n x` with an isomorphism between the Frobenius
twist `(Frob × id_X)^* E₀` and `E_m`. Here `ha : Nat.card k = p ^ a` records the number of elements
of the finite field `k`. -/
abbrev shtukaStack (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ) (x : I → (S ⟶ Over.mk f)) :
    LocallyDiscrete (Over S.left)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.isoInserter.{u + 1, u}
    (heckeStack.bundle c n x 0 ≫ vectorBundleStack.frobenius f S ha n)
    (heckeStack.bundle c n x (Fin.last m))

/-- **Repeating legs along a surjection does not change the stack of global shtukas.** If the legs
`(y_{ζ i})_{i ∈ I}` repeat the legs `(y_j)_{j ∈ J}` along a surjection `ζ : I → J`, both families
have the same stack of global shtukas. The partition `d ∘ ζ` of `I` puts the legs that repeat one
`y_j` in the same block. -/
theorem shtukaStack_comp_of_surjective {J : Type w'} [Fintype J] {ζ : I → J} (hζ : ζ.Surjective)
    (ha : Nat.card k = p ^ a) (d : J → Fin m) (n : ℕ) (y : J → (S ⟶ Over.mk f)) :
    shtukaStack ha (d ∘ ζ) n (y ∘ ζ) = shtukaStack ha d n y :=
  -- The stack of global shtukas depends on the legs only through the opens `legsCompl`.
  congrArg (fun U : Fin m → (pullback S.hom f).Opens ↦ Stack.isoInserter.{u + 1, u}
      (modificationChainStack.bundle n (Y := Over.mk (pullback.fst S.hom f)) U 0 ≫
        vectorBundleStack.frobenius f S ha n)
      (modificationChainStack.bundle n (Y := Over.mk (pullback.fst S.hom f)) U (Fin.last m)))
    (funext (legsCompl_comp_of_surjective hζ d y))

namespace shtukaStack

variable (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ) (x : I → (S ⟶ Over.mk f))

/-- The fibres of the stack of global shtukas are groupoids. This is not an instance, because
instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    IsGroupoid ((shtukaStack ha c n x).obj T) :=
  inferInstance

/-- **Global shtukas form an fpqc stack.** This is not an instance, because instance search already
finds it. -/
theorem isStack_fpqcTopology :
    (shtukaStack ha c n x).IsStack (Scheme.fpqcTopology.over S.left) :=
  inferInstance

/-- **Global shtukas form an fppf stack.** This is not an instance, because instance search already
finds it. -/
theorem isStack_fppfTopology :
    (shtukaStack ha c n x).IsStack (Scheme.fppfTopology.over S.left) :=
  inferInstance

/-- The projection of the stack of global shtukas to the Hecke stack, which forgets the Frobenius
isomorphism. -/
abbrev chain : shtukaStack ha c n x ⟶ heckeStack c n x :=
  Stack.isoInserter.forget.{u + 1, u} _ _

/-- The projection of the stack of global shtukas to the stack of vector bundles of rank `n` on
`S ×_k X`, which sends a shtuka to its `j`-th bundle. -/
abbrev bundle (j : Fin (m + 1)) :
    shtukaStack ha c n x ⟶ vectorBundleStack n (Over.mk (pullback.fst S.hom f)) :=
  chain ha c n x ≫ heckeStack.bundle c n x j

/-- The universal Frobenius isomorphism, between the Frobenius twist of the first bundle and the
last bundle of the universal shtuka. -/
def frobeniusIso :
    bundle ha c n x 0 ≫ vectorBundleStack.frobenius f S ha n ≅ bundle ha c n x (Fin.last m) :=
  α_ _ _ _ ≪≫ Stack.isoInserter.iso.{u + 1, u} _ _

/-- On points the universal Frobenius isomorphism is the structure isomorphism of the
iso-inserter. -/
@[simp]
theorem frobeniusIso_hom_as_app_toNatTrans_app (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (shtukaStack ha c n x).obj T) :
    ((frobeniusIso ha c n x).hom.as.app T).toNatTrans.app z =
      (Stack.isoInserter.structureIso.{u + 1, u} z).hom :=
  -- The associator has identities as components, by definition.
  (Category.id_comp _).trans (Stack.isoInserter.iso_hom_as_app_toNatTrans_app z)

/-- On points the inverse of the universal Frobenius isomorphism is the inverse of the structure
isomorphism of the iso-inserter. -/
@[simp]
theorem frobeniusIso_inv_as_app_toNatTrans_app (T : LocallyDiscrete (Over S.left)ᵒᵖ)
    (z : (shtukaStack ha c n x).obj T) :
    ((frobeniusIso ha c n x).inv.as.app T).toNatTrans.app z =
      (Stack.isoInserter.structureIso.{u + 1, u} z).inv :=
  -- The associator has identities as components, by definition.
  (Category.comp_id _).trans (Stack.isoInserter.iso_inv_as_app_toNatTrans_app z)

section Fibre

variable {x} {T : Over (Spec (.of k))} [IsSeparated f] (t : T ⟶ S) {y : I → (T ⟶ Over.mk f)}
  (hy : ∀ i, t ≫ x i = y i)

/-- For a point of the Hecke stack over `t : T ⟶ S`, the Frobenius twist of its first bundle is the
vector bundle `(Frob_T × id_X)^* E₀` on `T ×_k X`, where `E₀` is the first bundle of the
corresponding chain. -/
def frobeniusBundleObjEquivIso :
    ((heckeStack.bundle c n x 0 ≫ vectorBundleStack.frobenius f S ha n).app
        (.mk (op (Over.mk t.left)))).toFunctor ⋙
      (vectorBundleStack.baseChangeObjEquiv n f t).functor ⋙
        (FixedRank.toFiniteLocallyFree _ n).core ≅
    (heckeStack.objEquiv c n t hy).functor ⋙
      (ModificationChain.bundleFunctor n (legsCompl c y) 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
        FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback T.hom f).flip ha)).core :=
  -- The composites of functors are associative, and `Functor.core` and the components of a
  -- composite of strong transformations are compatible with them, by definition.
  Functor.isoWhiskerLeft
      ((heckeStack.bundle c n x 0).app (.mk (op (Over.mk t.left)))).toFunctor
      (vectorBundleStack.frobeniusBaseChangeObjEquivIso f ha n t) ≪≫
    Functor.isoWhiskerRight (heckeStack.objEquivCompBundleIso c n t hy 0).symm
      (FixedRank.toFiniteLocallyFree _ n ⋙ FiniteLocallyFreeSheaf.frobeniusTwist f T ha).core

/-- For a point of the Hecke stack over `t : T ⟶ S`, its last bundle is the vector bundle `E_m` on
`T ×_k X`, where `E_m` is the last bundle of the corresponding chain. -/
def lastBundleObjEquivIso :
    ((heckeStack.bundle c n x (Fin.last m)).app (.mk (op (Over.mk t.left)))).toFunctor ⋙
      (vectorBundleStack.baseChangeObjEquiv n f t).functor ⋙
        (FixedRank.toFiniteLocallyFree _ n).core ≅
    (heckeStack.objEquiv c n t hy).functor ⋙
      (ModificationChain.bundleFunctor n (legsCompl c y) (Fin.last m) ⋙
        FixedRank.toFiniteLocallyFree _ n).core :=
  -- As for `frobeniusBundleObjEquivIso`, the composites of functors agree by definition.
  Functor.isoWhiskerRight (heckeStack.objEquivCompBundleIso c n t hy (Fin.last m)).symm
    (FixedRank.toFiniteLocallyFree _ n).core

/-- The comparison `frobeniusBundleObjEquivIso` is the comparison
`vectorBundleStack.frobeniusBaseChangeObjEquivIso` for the first bundle of the point, up to the
equality of this bundle with the first bundle of the chain. -/
@[simp]
theorem frobeniusBundleObjEquivIso_hom_app
    (z : (heckeStack c n x).obj (.mk (op (Over.mk t.left)))) :
    (frobeniusBundleObjEquivIso ha c n t hy).hom.app z =
      (vectorBundleStack.frobeniusBaseChangeObjEquivIso f ha n t).hom.app
          (((heckeStack.bundle c n x 0).app (.mk (op (Over.mk t.left)))).toFunctor.obj z) ≫
        eqToHom (congrArg (fun M ↦ (FixedRank.toFiniteLocallyFree _ n ⋙
            FiniteLocallyFreeSheaf.frobeniusTwist f T ha).core.obj (.mk M))
          (heckeStack.objEquiv_functor_obj_bundle t hy z 0).symm) :=
  -- The second factor is the image of an `eqToHom`, by definition.
  congrArg (_ ≫ ·) ((congrArg (FixedRank.toFiniteLocallyFree _ n ⋙
      FiniteLocallyFreeSheaf.frobeniusTwist f T ha).core.map
    (heckeStack.objEquivCompBundleIso_inv_app t hy 0 z)).trans (eqToHom_map _ _))

/-- The inverse of `frobeniusBundleObjEquivIso`, as in `frobeniusBundleObjEquivIso_hom_app`. -/
@[simp]
theorem frobeniusBundleObjEquivIso_inv_app
    (z : (heckeStack c n x).obj (.mk (op (Over.mk t.left)))) :
    (frobeniusBundleObjEquivIso ha c n t hy).inv.app z =
      eqToHom (congrArg (fun M ↦ (FixedRank.toFiniteLocallyFree _ n ⋙
            FiniteLocallyFreeSheaf.frobeniusTwist f T ha).core.obj (.mk M))
          (heckeStack.objEquiv_functor_obj_bundle t hy z 0)) ≫
        (vectorBundleStack.frobeniusBaseChangeObjEquivIso f ha n t).inv.app
          (((heckeStack.bundle c n x 0).app (.mk (op (Over.mk t.left)))).toFunctor.obj z) :=
  -- The first factor is the image of an `eqToHom`, by definition.
  congrArg (· ≫ _) ((congrArg (FixedRank.toFiniteLocallyFree _ n ⋙
      FiniteLocallyFreeSheaf.frobeniusTwist f T ha).core.map
    (heckeStack.objEquivCompBundleIso_hom_app t hy 0 z)).trans (eqToHom_map _ _))

/-- The components of `lastBundleObjEquivIso` are equalities of vector bundles. -/
@[simp]
theorem lastBundleObjEquivIso_hom_app
    (z : (heckeStack c n x).obj (.mk (op (Over.mk t.left)))) :
    (lastBundleObjEquivIso c n t hy).hom.app z =
      eqToHom (congrArg (fun M ↦ (FixedRank.toFiniteLocallyFree _ n).core.obj (.mk M))
        (heckeStack.objEquiv_functor_obj_bundle t hy z (Fin.last m)).symm) :=
  -- The component is the image of an `eqToHom`, by definition.
  (congrArg (FixedRank.toFiniteLocallyFree _ n).core.map
    (heckeStack.objEquivCompBundleIso_inv_app t hy (Fin.last m) z)).trans (eqToHom_map _ _)

/-- The components of the inverse of `lastBundleObjEquivIso` are equalities of vector bundles. -/
@[simp]
theorem lastBundleObjEquivIso_inv_app
    (z : (heckeStack c n x).obj (.mk (op (Over.mk t.left)))) :
    (lastBundleObjEquivIso c n t hy).inv.app z =
      eqToHom (congrArg (fun M ↦ (FixedRank.toFiniteLocallyFree _ n).core.obj (.mk M))
        (heckeStack.objEquiv_functor_obj_bundle t hy z (Fin.last m))) :=
  -- The component is the image of an `eqToHom`, by definition.
  (congrArg (FixedRank.toFiniteLocallyFree _ n).core.map
    (heckeStack.objEquivCompBundleIso_hom_app t hy (Fin.last m) z)).trans (eqToHom_map _ _)

-- The body is exposed because the statement of `objEquiv_functor_obj_frobeniusIso_hom` compares
-- morphisms whose sources and targets involve the bundles of the shtuka of a point.
/-- **The points of the stack of global shtukas.** If `f` is separated, the fibre over `t : T ⟶ S`
of the stack of global shtukas with legs `x_i` is the groupoid of global shtukas of rank `n` over
`T` with legs `y_i = t ≫ x_i`. -/
@[expose]
def objEquiv : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left))) ≌
    Core (GlobalShtuka ha c n y) :=
  (Stack.isoInserter.objEquiv.{u + 1, u} _ _ _).trans <|
    (Inserter.IsoInserter.mapEquivalence (heckeStack.objEquiv c n t hy)
      ((vectorBundleStack.baseChangeObjEquiv n f t).functor ⋙
        (FixedRank.toFiniteLocallyFree _ n).core)
      (frobeniusBundleObjEquivIso ha c n t hy) (lastBundleObjEquivIso c n t hy)).trans
    (Inserter.IsoInserter.coreEquivalence _ _).symm

variable {ha c n} in
/-- The chain of modifications of the shtuka corresponding to a point of the stack is the chain
corresponding to the image of the point in the Hecke stack. -/
@[simp]
theorem objEquiv_functor_obj_chain
    (z : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))) :
    ((objEquiv ha c n t hy).functor.obj z).of.chain =
      ((heckeStack.objEquiv c n t hy).functor.obj
        (((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.obj z)).of := (rfl)

variable {ha c n} in
/-- The morphism of chains underlying the morphism of shtukas corresponding to a morphism `φ` of
points of the stack is the one corresponding to the image of `φ` in the Hecke stack. -/
@[simp]
theorem objEquiv_functor_map_iso_hom_hom_hom
    {z z' : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))} (φ : z ⟶ z') :
    ((objEquiv ha c n t hy).functor.map φ).iso.hom.hom.hom =
      ((heckeStack.objEquiv c n t hy).functor.map
        (((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.map φ)).iso.hom := (rfl)

/-- The equivalence of points is compatible with the projections to chains. -/
theorem objEquiv_functor_comp_core_forget :
    (objEquiv ha c n t hy).functor ⋙ (GlobalShtuka.forget ha c n y).core =
      ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor ⋙
        (heckeStack.objEquiv c n t hy).functor := (rfl)

variable {ha c n} in
/-- The Frobenius isomorphism of the shtuka corresponding to a point `z` of the stack is the
structure isomorphism of `z`, transported along the identifications of the Frobenius twist of the
first bundle and of the last bundle of `z`. -/
@[simp]
theorem objEquiv_functor_obj_frobeniusIso_hom
    (z : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))) :
    ((objEquiv ha c n t hy).functor.obj z).of.frobeniusIso.hom =
      ((frobeniusBundleObjEquivIso ha c n t hy).inv.app _ ≫
        (FixedRank.toFiniteLocallyFree _ n).core.map
          ((vectorBundleStack.baseChangeObjEquiv n f t).functor.map
            (Stack.isoInserter.structureIso.{u + 1, u} z).hom) ≫
          (lastBundleObjEquivIso c n t hy).hom.app _).iso.hom :=
  -- By definition `objEquiv` applies `Inserter.IsoInserter.map` to the point and then keeps the
  -- structure arrow, whose value is `map_obj_obj_hom`.
  (GlobalShtuka.frobeniusIso_hom _).trans
    (congrArg (fun g ↦ g.iso.hom) (Inserter.IsoInserter.map_obj_obj_hom _ _
      (frobeniusBundleObjEquivIso ha c n t hy) (lastBundleObjEquivIso c n t hy)
      ((Stack.isoInserter.toIsoInserter.{u + 1, u} _ _ _).obj z)))

variable {ha c n} in
/-- The point of the stack corresponding to a global shtuka `E` lies over the point of the Hecke
stack corresponding to the chain of `E`. -/
@[simp]
theorem chain_app_obj_objEquiv_inverse_obj (E : Core (GlobalShtuka ha c n y)) :
    ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.obj
        ((objEquiv ha c n t hy).inverse.obj E) =
      (heckeStack.objEquiv c n t hy).inverse.obj (.mk E.of.chain) := (rfl)

variable {ha c n} in
/-- The morphism of points corresponding to an isomorphism `φ` of global shtukas lies over the
morphism of points of the Hecke stack corresponding to the isomorphism of chains underlying `φ`. -/
@[simp]
theorem chain_app_map_objEquiv_inverse_map {E E' : Core (GlobalShtuka ha c n y)} (φ : E ⟶ E') :
    ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.map
        ((objEquiv ha c n t hy).inverse.map φ) =
      (heckeStack.objEquiv c n t hy).inverse.map ((GlobalShtuka.forget ha c n y).core.map φ) :=
  -- The inverse of `objEquiv` ends with the inverse of `Stack.isoInserter.objEquiv`, and the other
  -- two factors act on underlying chains as stated, by definition.
  Stack.isoInserter.forget_app_map_objEquiv_inverse_map _

variable {ha c n} in
/-- The structure isomorphism of the point corresponding to a global shtuka `E` is the Frobenius
isomorphism of `E`, transported along the counit of `heckeStack.objEquiv` and the identifications of
the Frobenius twist of the first bundle and of the last bundle of the point. -/
theorem map_structureIso_objEquiv_inverse_obj_hom (E : Core (GlobalShtuka ha c n y)) :
    (FixedRank.toFiniteLocallyFree _ n).core.map
        ((vectorBundleStack.baseChangeObjEquiv n f t).functor.map
          (Stack.isoInserter.structureIso.{u + 1, u} ((objEquiv ha c n t hy).inverse.obj E)).hom) =
      (frobeniusBundleObjEquivIso ha c n t hy).hom.app
          ((heckeStack.objEquiv c n t hy).inverse.obj (.mk E.of.chain)) ≫
        (ModificationChain.bundleFunctor n (legsCompl c y) 0 ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
            FiniteLocallyFreeSheaf.pullback
              (partialFrobenius (IsPullback.of_hasPullback T.hom f).flip ha)).core.map
            ((heckeStack.objEquiv c n t hy).counitIso.hom.app (.mk E.of.chain)) ≫
          (Core.isoMk E.of.frobeniusIso).hom ≫
            (ModificationChain.bundleFunctor n (legsCompl c y) (Fin.last m) ⋙
                FixedRank.toFiniteLocallyFree _ n).core.map
              ((heckeStack.objEquiv c n t hy).counitIso.inv.app (.mk E.of.chain)) ≫
            (lastBundleObjEquivIso c n t hy).inv.app
              ((heckeStack.objEquiv c n t hy).inverse.obj (.mk E.of.chain)) :=
  -- By definition the point is `Stack.isoInserter.mk` of the image of `E` under
  -- `Inserter.IsoInserter.mapInverse`, whose structure arrow is `map_mapInverse_obj_obj_hom`.
  (congrArg (fun e ↦ (FixedRank.toFiniteLocallyFree _ n).core.map
      ((vectorBundleStack.baseChangeObjEquiv n f t).functor.map (Iso.hom e)))
    (Stack.isoInserter.structureIso_mk _ _)).trans <|
  (Inserter.IsoInserter.map_mapInverse_obj_obj_hom (heckeStack.objEquiv c n t hy)
      ((vectorBundleStack.baseChangeObjEquiv n f t).functor ⋙
        (FixedRank.toFiniteLocallyFree _ n).core)
      (frobeniusBundleObjEquivIso ha c n t hy) (lastBundleObjEquivIso c n t hy)
      ((Inserter.IsoInserter.coreEquivalence _ _).functor.obj E)).trans <|
  congrArg (_ ≫ _ ≫ · ≫ _ ≫ _) (Core.hom_ext (GlobalShtuka.frobeniusIso_hom E.of).symm)

variable {ha c n} in
/-- The unit of `objEquiv` lies over the unit of `heckeStack.objEquiv`. -/
@[simp]
theorem chain_app_map_objEquiv_unitIso_hom_app
    (z : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))) :
    ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.map
        ((objEquiv ha c n t hy).unitIso.hom.app z) =
      (heckeStack.objEquiv c n t hy).unitIso.hom.app
        (((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.obj z) :=
  -- The unit is that of a composite of three equivalences. On chains the units of the first and the
  -- last are identities and that of the second is the unit of `heckeStack.objEquiv`, by definition.
  (congrArg ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.map
    (CategoryTheory.Equivalence.trans_unit_app _ _ z)).trans <|
  (Functor.map_comp _ _ _).trans <|
  (congrArg₂ (· ≫ ·) (Stack.isoInserter.forget_app_map_objEquiv_unitIso_hom_app z)
    (Stack.isoInserter.forget_app_map_objEquiv_inverse_map _)).trans <|
  (Category.id_comp _).trans <|
  (congrArg (_ ≫ ·) ((heckeStack.objEquiv c n t hy).inverse.map_id _)).trans (Category.comp_id _)

variable {ha c n} in
/-- The inverse of the unit of `objEquiv` lies over the inverse of the unit of
`heckeStack.objEquiv`. -/
@[simp]
theorem chain_app_map_objEquiv_unitIso_inv_app
    (z : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))) :
    ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.map
        ((objEquiv ha c n t hy).unitIso.inv.app z) =
      (heckeStack.objEquiv c n t hy).unitIso.inv.app
        (((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.obj z) :=
  congrArg Iso.inv (Iso.ext (chain_app_map_objEquiv_unitIso_hom_app t hy z) :
    ((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.mapIso
        ((objEquiv ha c n t hy).unitIso.app z) =
      (heckeStack.objEquiv c n t hy).unitIso.app
        (((chain ha c n x).app (.mk (op (Over.mk t.left)))).toFunctor.obj z))

variable {ha c n} in
/-- The morphism of chains underlying the counit of `objEquiv` is the counit of
`heckeStack.objEquiv`. -/
@[simp]
theorem objEquiv_counitIso_hom_app_iso_hom_hom_hom (E : Core (GlobalShtuka ha c n y)) :
    ((objEquiv ha c n t hy).counitIso.hom.app E).iso.hom.hom.hom =
      ((heckeStack.objEquiv c n t hy).counitIso.hom.app (.mk E.of.chain)).iso.hom := by
  -- The counit is that of a composite of three equivalences. On chains the counits of the first and
  -- the last are identities and that of the second is the counit of `heckeStack.objEquiv`. By
  -- definition `F` and `e₃.functor` keep the underlying morphisms, and `e₂.functor` applies
  -- `heckeStack.objEquiv` to them.
  let F := (GlobalShtuka.forget ha c n y).core
  let e₂ := Inserter.IsoInserter.mapEquivalence (heckeStack.objEquiv c n t hy)
    ((vectorBundleStack.baseChangeObjEquiv n f t).functor ⋙
      (FixedRank.toFiniteLocallyFree _ n).core)
    (frobeniusBundleObjEquivIso ha c n t hy) (lastBundleObjEquivIso c n t hy)
  let e₃ : _ ≌ Core (GlobalShtuka ha c n y) := (Inserter.IsoInserter.coreEquivalence _ _).symm
  have h₃ : F.map (e₃.counitIso.hom.app E) = 𝟙 (F.obj E) :=
    Core.hom_ext (Inserter.IsoInserter.coreEquivalence_unitIso_inv_app_iso_hom_hom_hom E)
  have h₂₃ : F.map ((e₂.trans e₃).counitIso.hom.app E) =
      (heckeStack.objEquiv c n t hy).counitIso.hom.app (.mk E.of.chain) :=
    (congrArg F.map (CategoryTheory.Equivalence.trans_counit_app e₂ e₃ E)).trans <|
    (F.map_comp _ _).trans <|
    (congrArg₂ (· ≫ ·) (Inserter.IsoInserter.mapEquivalence_counitIso_hom_app_hom_hom _ _ _ _
      (e₃.inverse.obj E)) h₃).trans (Category.comp_id _)
  exact congrArg (fun g ↦ (CoreHom.iso g).hom) <|
    (congrArg F.map (CategoryTheory.Equivalence.trans_counit_app
      (Stack.isoInserter.objEquiv.{u + 1, u} _ _ _) (e₂.trans e₃) E)).trans <|
    (F.map_comp _ _).trans <|
    (congrArg₂ (· ≫ ·) ((congrArg (heckeStack.objEquiv c n t hy).functor.map
      (Stack.isoInserter.objEquiv_counitIso_hom_app_hom_hom.{u + 1, u} _)).trans
        ((heckeStack.objEquiv c n t hy).functor.map_id _)) h₂₃).trans (Category.id_comp _)

variable {ha c n} in
/-- The morphism of chains underlying the inverse of the counit of `objEquiv` is the inverse of the
counit of `heckeStack.objEquiv`. -/
@[simp]
theorem objEquiv_counitIso_inv_app_iso_hom_hom_hom (E : Core (GlobalShtuka ha c n y)) :
    ((objEquiv ha c n t hy).counitIso.inv.app E).iso.hom.hom.hom =
      ((heckeStack.objEquiv c n t hy).counitIso.inv.app (.mk E.of.chain)).iso.hom :=
  congrArg (fun e ↦ (CoreHom.iso (Iso.inv e)).hom)
    (Iso.ext (Core.hom_ext (objEquiv_counitIso_hom_app_iso_hom_hom_hom t hy E)) :
      (GlobalShtuka.forget ha c n y).core.mapIso ((objEquiv ha c n t hy).counitIso.app E) =
        (heckeStack.objEquiv c n t hy).counitIso.app (.mk E.of.chain))

end Fibre

end shtukaStack

section GlobalShtukaStack

variable (f)

/-- The **moduli stack of global shtukas** `Sht_I^(I₁, …, I_m)` of `GL_n` over the fibre power `X^I`
of `f : X ⟶ Spec k`. The blocks are `I_{j + 1} = c ⁻¹' {j}` for `j : Fin m`, so the legs in
`I_{j + 1}` are those of the modification `E_j ⤳ E_{j + 1}`. It is the stack of global shtukas with
the tautological legs, so the legs of a shtuka are the point of `X^I`. -/
abbrev globalShtukaStack (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ) :
    LocallyDiscrete (Over (widePullback (Spec (.of k)) (fun _ : I ↦ X) fun _ ↦ f))ᵒᵖ ⥤ᵖ
      Cat.{u, u + 1} :=
  shtukaStack ha c n (tautologicalLeg f)

variable {f} {T : Over (Spec (.of k))}

/-- **The points of the moduli stack of global shtukas.** If `f` is separated, the fibre of the
moduli stack over the `T`-point of `X^I` given by legs `(y_i)_{i ∈ I}` is the groupoid of global
shtukas of rank `n` over `T` with legs `y_i`. It is the equivalence `shtukaStack.objEquiv` for the
tautological legs, so that lemmas about the latter apply. -/
abbrev globalShtukaStack.objEquiv [IsSeparated f] (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ)
    (y : I → (T ⟶ Over.mk f)) :
    (globalShtukaStack f ha c n).obj
        (.mk (op (Over.mk (CategoryTheory.Limits.widePullbackOverLift y).left))) ≌
      Core (GlobalShtuka ha c n y) :=
  shtukaStack.objEquiv ha c n (CategoryTheory.Limits.widePullbackOverLift y)
    (CategoryTheory.Limits.widePullbackOverLift_comp_widePullbackOverπ y)

end GlobalShtukaStack

end

end TauCeti.AlgebraicGeometry
