/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FrobeniusTwist

/-!
# The Frobenius twist on the stack of vector bundles

Let `k` be a finite field with `q` elements, let `X` and `S` be schemes over `k`, and let `Bun` be
the stack over `S` of vector bundles of rank `n` on `S ×_k X`. Its fibre over `T ⟶ S` is the
groupoid of vector bundles of rank `n` on `T ×_k X`. This file defines the endomorphism
`vectorBundleStack.frobenius` of `Bun` which sends a vector bundle `E` on `T ×_k X` to its Frobenius
twist `(Frob_T × id_X)^* E`. The morphism `Frob_T × id_X` does not lie over `S`, but it is natural
in `T` (`TauCeti.AlgebraicGeometry.fiberProductFrobenius`), and this is all that is needed.

In terms of the stack `Bun_n` over `k` of vector bundles of rank `n` on `X`, this is the action of
the `q`-power Frobenius of `Bun_n` on points: the Frobenius of `Bun_n` sends a `T`-point to its
composite with `Frob_T`. We do not use this description.

## Main declarations

* `TauCeti.AlgebraicGeometry.vectorBundleStack.frobenius`: the Frobenius twist on the stack of
  vector bundles;
* `TauCeti.AlgebraicGeometry.vectorBundleStack.frobeniusBaseChangeObjEquivIso`: on points it is the
  Frobenius twist `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwist`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k))) (ha : Nat.card k = p ^ a)

namespace vectorBundleStack

variable (n : ℕ)

/-- The **Frobenius twist** on the stack over `S` of vector bundles of rank `n` on `S ×_k X`. Over
`T ⟶ S` it sends a vector bundle `E` on `T ×_k X` to its pullback `(Frob_T × id_X)^* E`, for the
`q`-power Frobenius of `T`, see `frobeniusBaseChangeObjEquivIso`. -/
def frobenius : vectorBundleStack n (Over.mk (pullback.fst S.hom f)) ⟶
    vectorBundleStack n (Over.mk (pullback.fst S.hom f)) :=
  (Descent.vectorBundlePseudofunctor n).core.mapNatTrans
    (NatTrans.op (fiberProductFrobenius f S ha))

/-- The Frobenius twist over `T` is the pullback functor along the component at `T` of
`fiberProductFrobenius`. -/
theorem frobenius_app (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    (frobenius f S ha n).app T = (Descent.vectorBundlePseudofunctor n).core.map
      ((fiberProductFrobenius f S ha).app T.as.unop).op.toLoc := (rfl)

variable {S} {T : Over (Spec (.of k))} (t : T ⟶ S)

/-- The pullback along `fiberProductFrobenius`, followed by the identification of `T ×_S (S ×_k X)`
with `T ×_k X`, is the Frobenius twist of vector bundles on `T ×_k X`. -/
private def pullbackFrobeniusIso :
    FixedRank.pullback (r := n) ((fiberProductFrobenius f S ha).app (Over.mk t.left)) ⋙
        FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
          FixedRank.toFiniteLocallyFree _ n ≅
      FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
        FixedRank.toFiniteLocallyFree _ n ⋙ FiniteLocallyFreeSheaf.frobeniusTwist f T ha :=
  -- Pullback of vector bundles of rank `n` is pullback of the underlying sheaves, by definition.
  Functor.isoWhiskerLeft (FixedRank.toFiniteLocallyFree _ n)
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
      ⟨partialFrobenius_comp_pullbackFstBaseChangeIso_inv f ha t⟩).symm

/-- **The Frobenius twist on points.** Over `t : T ⟶ S` the endomorphism `frobenius` of the stack of
vector bundles is the Frobenius twist of vector bundles on `T ×_k X`. -/
def frobeniusBaseChangeObjEquivIso :
    ((frobenius f S ha n).app (.mk (op (Over.mk t.left)))).toFunctor ⋙
        (baseChangeObjEquiv n f t).functor ⋙ (FixedRank.toFiniteLocallyFree _ n).core ≅
      (baseChangeObjEquiv n f t).functor ⋙
        (FixedRank.toFiniteLocallyFree _ n ⋙
          FiniteLocallyFreeSheaf.frobeniusTwist f T ha).core :=
  -- The components of `frobenius` are those of `frobenius_app`, and `objEquiv` is the core of
  -- `Descent.vectorBundlePseudofunctorEquiv`, by definition.
  Functor.isoWhiskerRight
      (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n
        ((fiberProductFrobenius f S ha).app (Over.mk t.left)))
      (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
        FixedRank.toFiniteLocallyFree _ n).core ≪≫
    Functor.isoWhiskerLeft
      (objEquiv n (Over.mk (pullback.fst S.hom f)) (Over.mk t.left)).functor
      (pullbackFrobeniusIso f ha n t).core

/-- The image of a point under `frobenius` corresponds to the pullback along `fiberProductFrobenius`
of the vector bundle on `T ×_S (S ×_k X)` that corresponds to the point. -/
@[simp]
theorem objEquiv_functor_obj_frobenius_app_obj (T : Over S.left)
    (E : (vectorBundleStack n (Over.mk (pullback.fst S.hom f))).obj (.mk (op T))) :
    (objEquiv n _ T).functor.obj (((frobenius f S ha n).app (.mk (op T))).toFunctor.obj E) =
      (FixedRank.pullback ((fiberProductFrobenius f S ha).app T)).core.obj
        ((objEquiv n _ T).functor.obj E) := by
  rw [frobenius_app]
  -- `objEquiv` is by definition the core of `Descent.vectorBundlePseudofunctorEquiv`.
  exact Descent.vectorBundlePseudofunctorEquiv_functor_core_obj_map_obj n _ E

/-- The comparison `frobeniusBaseChangeObjEquivIso` is the comparison of pullbacks around the
commutative square of `Frob_T × id_X` and the identification of `T ×_S (S ×_k X)` with
`T ×_k X`. -/
@[simp]
theorem frobeniusBaseChangeObjEquivIso_hom_app_iso_hom
    (E : (vectorBundleStack n (Over.mk (pullback.fst S.hom f))).obj (.mk (op (Over.mk t.left)))) :
    ((frobeniusBaseChangeObjEquivIso f ha n t).hom.app E).iso.hom =
      eqToHom (congrArg (fun M ↦ ((FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).obj
          (Core.of M)).obj) (objEquiv_functor_obj_frobenius_app_obj f ha n _ E)) ≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
          ⟨partialFrobenius_comp_pullbackFstBaseChangeIso_inv f ha t⟩).inv.app
            ((objEquiv n _ _).functor.obj E).of.obj :=
  -- The comparison is a composite of whiskerings. By definition its second factor is the comparison
  -- of pullbacks, and its first factor is the image of an `eqToHom` in the core under the composite
  -- functor. The latter is an `eqToHom` by `Core.eqToHom_iso` and `eqToHom_map`.
  congrArg (· ≫ _) <|
    (congrArg (fun q ↦ (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
        FixedRank.toFiniteLocallyFree _ n).map (CoreHom.iso q).hom)
      (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app n _ E)).trans <|
    (congrArg (fun i ↦ (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
        FixedRank.toFiniteLocallyFree _ n).map (Iso.hom i)) (Core.eqToHom_iso
          (objEquiv_functor_obj_frobenius_app_obj f ha n _ E))).trans
      (eqToHom_map _ (congrArg Core.of (objEquiv_functor_obj_frobenius_app_obj f ha n _ E)))

/-- The inverse of the comparison `frobeniusBaseChangeObjEquivIso`, as in
`frobeniusBaseChangeObjEquivIso_hom_app_iso_hom`. -/
@[simp]
theorem frobeniusBaseChangeObjEquivIso_inv_app_iso_hom
    (E : (vectorBundleStack n (Over.mk (pullback.fst S.hom f))).obj (.mk (op (Over.mk t.left)))) :
    ((frobeniusBaseChangeObjEquivIso f ha n t).inv.app E).iso.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
          ⟨partialFrobenius_comp_pullbackFstBaseChangeIso_inv f ha t⟩).hom.app
            ((objEquiv n _ _).functor.obj E).of.obj ≫
        eqToHom (congrArg (fun M ↦ ((FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).obj
          (Core.of M)).obj) (objEquiv_functor_obj_frobenius_app_obj f ha n _ E)).symm :=
  -- As for `frobeniusBaseChangeObjEquivIso_hom_app_iso_hom`, with the two factors exchanged.
  congrArg (_ ≫ ·) <|
    (congrArg (fun q ↦ (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
        FixedRank.toFiniteLocallyFree _ n).map (CoreHom.iso q).hom)
      (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_inv_app n _ E)).trans <|
    (congrArg (fun i ↦ (FixedRank.pullback (pullbackFstBaseChangeIso f t).inv ⋙
        FixedRank.toFiniteLocallyFree _ n).map (Iso.hom i)) (Core.eqToHom_iso
          (objEquiv_functor_obj_frobenius_app_obj f ha n _ E).symm)).trans
      (eqToHom_map _ (congrArg Core.of (objEquiv_functor_obj_frobenius_app_obj f ha n _ E).symm))

end vectorBundleStack

end

end TauCeti.AlgebraicGeometry
