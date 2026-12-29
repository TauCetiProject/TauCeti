/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.PairAction.Equivalence

/-!
# The fibre functors of the pair groupoid at different base points

Let `M` be a Hausdorff second-countable smooth manifold. The equivalence of categories
`TauCeti.PairGroupoid.equivalence` between the smooth actions of the pair groupoid of `M` and
manifolds sends an action on `p : X → M` to the fibre `p⁻¹(m₀)` over a chosen base point `m₀`.

This file shows that the choice does not matter. The transport `y ↦ (n, m) · y` identifies the
fibres of `p` over any two points `m` and `n`. These identifications are natural isomorphisms
`fiberFunctor m ≅ fiberFunctor n` (`TauCeti.PairGroupoid.fiberFunctorIso`), and they are coherent
(`TauCeti.PairGroupoid.fiberFunctorIso_trans`). So the equivalence does not depend on the base
point, up to a coherent choice of natural isomorphisms.

That a smooth action is the same as a smooth coherent family of identifications of the fibres is
`TauCeti.PairGroupoid.isLieGroupoidAction_ofFiberIdentification_iff`.

## Main definitions

* `TauCeti.PairGroupoid.fiberIso`: the transport between two fibres, as an isomorphism of manifolds.
* `TauCeti.PairGroupoid.fiberFunctorIso`: the natural isomorphism between the fibre functors at two
  points.

## Main results

* `TauCeti.PairGroupoid.fiberFunctorIso_refl`, `TauCeti.PairGroupoid.fiberFunctorIso_symm`,
  `TauCeti.PairGroupoid.fiberFunctorIso_trans`: the coherence of the natural isomorphisms.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

universe u v w

namespace TauCeti.PairGroupoid

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- The transport `y ↦ (n, m) · y` from the fibre over `m` to the fibre over `n` of a smooth action
of the pair groupoid, as an isomorphism of manifolds. -/
def fiberIso (m n : M) (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctor I m).obj X ≅ (fiberFunctor I n).obj X :=
  ManifoldCat.isoOfDiffeomorph <| IsLieGroupoidAction.fiberDiffeomorph I (I.prod I)
    (default : Codiscrete.mk m ⟶ Codiscrete.mk n)
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m))
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk n))

/-- The isomorphism between the fibres over `m` and `n` is the transport. -/
@[simp]
theorem fiberIso_hom_apply (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M))
    (y : {x : X // X.anchor x = Codiscrete.mk m}) :
    (fiberIso I m n X).hom y =
      GroupoidAction.fiberMap (default : Codiscrete.mk m ⟶ Codiscrete.mk n) y :=
  IsLieGroupoidAction.fiberDiffeomorph_apply I (I.prod I) default
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m))
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk n)) y

/-- The inverse of the isomorphism between the fibres over `m` and `n` is the transport back. -/
@[simp]
theorem fiberIso_inv_apply (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M))
    (y : {x : X // X.anchor x = Codiscrete.mk n}) :
    (fiberIso I m n X).inv y =
      GroupoidAction.fiberMap (default : Codiscrete.mk n ⟶ Codiscrete.mk m) y :=
  (IsLieGroupoidAction.fiberDiffeomorph_symm_apply I (I.prod I) default
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m))
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk n)) y).trans <|
      congrArg (GroupoidAction.fiberMap · y) (Subsingleton.elim _ _)

/-- **The fibre functor does not depend on the base point.** The natural isomorphism between the
fibre functors at `m` and at `n`: on a smooth action it is the transport `y ↦ (n, m) · y` from the
fibre over `m` to the fibre over `n`. -/
def fiberFunctorIso (m n : M) :
    (fiberFunctor I m : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅
      fiberFunctor I n :=
  NatIso.ofComponents (fiberIso I m n) fun {X Y} φ ↦ ManifoldCat.hom_ext <| ContMDiffMap.ext
    fun (y : {x : X // X.anchor x = Codiscrete.mk m}) ↦
      (fiberIso_hom_apply I m n Y (φ.isEquivariant.fiberRestrict _ y)).trans <|
        (φ.isEquivariant.fiberRestrict_fiberMap default y).symm.trans <|
          congrArg (φ.isEquivariant.fiberRestrict _) (fiberIso_hom_apply I m n X y).symm

/-- The natural isomorphism between the fibre functors is the transport between the fibres. -/
@[simp]
theorem fiberFunctorIso_hom_app (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctorIso I m n).hom.app X = (fiberIso I m n X).hom :=
  (rfl)

/-- The inverse of the natural isomorphism between the fibre functors is the transport back. -/
@[simp]
theorem fiberFunctorIso_inv_app (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctorIso I m n).inv.app X = (fiberIso I m n X).inv :=
  (rfl)

/-- The natural isomorphism from the fibre functor at `m` to itself is the identity. -/
@[simp]
theorem fiberFunctorIso_refl (m : M) :
    (fiberFunctorIso I m m :
      (fiberFunctor I m : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅ _) =
      Iso.refl _ :=
  Iso.ext <| NatTrans.ext <| funext fun X ↦ ManifoldCat.hom_ext <| ContMDiffMap.ext
    fun (y : {x : X // X.anchor x = Codiscrete.mk m}) ↦
      (fiberIso_hom_apply I m m X y).trans (GroupoidAction.fiberMap_codiscrete_self _ y)

/-- **The natural isomorphisms between the fibre functors are coherent**: passing from `m` to `n`
and then to `k` is passing from `m` to `k`. -/
@[simp]
theorem fiberFunctorIso_trans (m n k : M) :
    (fiberFunctorIso I m n :
      (fiberFunctor I m : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅ _) ≪≫
      fiberFunctorIso I n k = fiberFunctorIso I m k :=
  Iso.ext <| NatTrans.ext <| funext fun X ↦ ManifoldCat.hom_ext <| ContMDiffMap.ext
    fun (y : {x : X // X.anchor x = Codiscrete.mk m}) ↦
      (fiberIso_hom_apply I n k X ((fiberIso I m n X).hom y)).trans <|
        (congrArg (GroupoidAction.fiberMap default) (fiberIso_hom_apply I m n X y)).trans <|
          (GroupoidAction.fiberMap_fiberMap_codiscrete _ _ _ y).trans
            (fiberIso_hom_apply I m k X y).symm

/-- The inverse of the natural isomorphism from `m` to `n` is the one from `n` to `m`. -/
@[simp]
theorem fiberFunctorIso_symm (m n : M) :
    (fiberFunctorIso I m n).symm =
      (fiberFunctorIso I n m :
        (fiberFunctor I n : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅
          _) := by
  rw [← Iso.refl_trans (fiberFunctorIso I n m), ← Iso.symm_self_id (fiberFunctorIso I m n),
    Iso.trans_assoc, fiberFunctorIso_trans, fiberFunctorIso_refl, Iso.trans_refl]

end TauCeti.PairGroupoid
