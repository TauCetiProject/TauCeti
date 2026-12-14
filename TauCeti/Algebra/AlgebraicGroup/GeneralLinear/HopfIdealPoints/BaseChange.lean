/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Base change of the matrix points cut out by a Hopf ideal

A closed subgroup scheme of `GLₙ/A` is often built over an extension `A` of `k` by a Hopf ideal
`J` of `O(GLₙ/A)` together with an isomorphism identifying the quotient it cuts out with the
scalar extension of the quotient by a Hopf ideal `I` of `O(GLₙ/k)`. The points of such a presented
quotient are already the points of the quotient over `k` on the value algebra with its scalars
restricted to `k`, by `CommHopfAlgCat.baseChangeIsoPointsMulEquiv`. This file records that this
identification preserves the ambient invertible matrix.

The only input is the commuting square relating the two quotient maps through the general-linear
coordinate base-change isomorphism. Nothing here chooses either ideal, so any carrier presented
this way — in particular an explicit pinned Chevalley carrier and its scalar extension — can
instantiate the result below.

The last section treats the canonical such presentation, the scalar extension of `I` itself read
in `O(GLₙ/A)`. It cuts out the same matrix points as `I` over every `A`-algebra, which transfers
statements about base-ring points of closed subgroups of `GLₙ` to points in a value algebra.

## Main declarations

* `TauCeti.GeneralLinear.pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv`: the
  presented base-change point equivalence preserves the ambient invertible matrix.
* `TauCeti.GeneralLinear.pointsMulEquiv_quotientPointsHom_mapPointsFunctor_of_comp_baseChangeMap`:
  the same for the points of a map out of the presented carrier that is a scalar extension.
* `TauCeti.GeneralLinear.hopfIdealPointsSubgroup_map_baseChangeHopfIdeal`: the scalar extension of
  a Hopf ideal cuts out the same matrix points.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.GeneralLinear

universe u v w

noncomputable section

variable {k : Type u} [CommRing k] {A : Type max u v} [CommRing A] [Algebra k A]
variable (n : ℕ)
variable (I : HopfIdeal k (coordinateHopfAlgebra k n))
variable (J : HopfIdeal A (coordinateHopfAlgebra A n))
variable (e : CommHopfAlgCat.quotient (coordinateHopfAlgebra A n) J ≅
  CommHopfAlgCat.baseChange (K := A) (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) I))
variable (he : CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra A n) J ≫ e.hom =
  (coordinateHopfAlgebraBaseChangeIso k A n).inv ≫
    CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n) I))

include he in
/-- The inverse presenting isomorphism sends an extended generic-matrix coordinate of the quotient
over `k` to the corresponding coordinate of the quotient formed directly over `A`.

This is stated in terms of `CommHopfAlgCat.mkQuotient`, which `simp` unfolds to
`Ideal.Quotient.mk`, so it is a `rw` lemma rather than a `simp` one. -/
private theorem iso_inv_one_tmul_mkQuotient_X (i j : Fin n) :
    e.inv
        (1 ⊗ₜ[k] (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n) I).hom
          (coordinateHopfAlgebraAlgEquiv k n
            (coordinateRingMap k n (MvPolynomial.X (i, j))))) =
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra A n) J).hom
        (coordinateHopfAlgebraAlgEquiv A n
          (coordinateRingMap A n (MvPolynomial.X (i, j)))) := by
  symm
  have h := coordinateHopfAlgebraBaseChangeMap_X k A n
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) I)
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra A n) J)
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n) I) e.symm i j
  rw [← Category.assoc, ← he] at h
  simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

include he in
/-- **The presented base-change point equivalence preserves the ambient invertible matrix.** Both
sides read the same matrix over the value algebra, one through the quotient over `k` and one
through the quotient over `A`. -/
theorem pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv (B : CommAlgCat.{w} A)
    (q : HopfAlgebra.points (R := A)
      (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra A n) J) B) :
    pointsMulEquiv n
        (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra k n) I
          (CommAlgCat.restrictScalarsObj (algebraMap k A) B)
          (CommHopfAlgCat.baseChangeIsoPointsMulEquiv e B q)) =
      pointsMulEquiv n
        (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra A n) J B q) := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [pointsMulEquiv_apply, pointToGeneralLinear_apply]
  rw [CommHopfAlgCat.quotientPointsHom_apply_apply,
    CommHopfAlgCat.quotientPointsHom_apply_apply, ← CommHopfAlgCat.mkQuotient_apply,
    ← CommHopfAlgCat.mkQuotient_apply, CommHopfAlgCat.baseChangeIsoPointsMulEquiv_apply_apply]
  exact congrArg q.ofConv (iso_inv_one_tmul_mkQuotient_X n I J e he i j)

include he in
/-- On points, a map out of the base-changed presented carrier over `A` that is a scalar extension
of a map `f` out of the presented carrier over `k` has the matrix of `f` at the restricted point. -/
theorem pointsMulEquiv_quotientPointsHom_mapPointsFunctor_of_comp_baseChangeMap
    {G : CommHopfAlgCat k} {GA : CommHopfAlgCat A}
    (gG : CommHopfAlgCat.baseChange (K := A) G ⟶ GA)
    (f : CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) I ⟶ G)
    (fA : CommHopfAlgCat.quotient (coordinateHopfAlgebra A n) J ⟶ GA)
    (hcompat : e.hom ≫ CommHopfAlgCat.baseChangeMap f ≫ gG = fA)
    (B : CommAlgCat.{w} A) (q : HopfAlgebra.points (R := A) (H := GA) B) :
    pointsMulEquiv n
        (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra A n) J B
          ((CommHopfAlgCat.Hom.mapPointsFunctor fA).app B q)) =
      pointsMulEquiv n
        (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra k n) I
          (CommAlgCat.restrictScalarsObj (algebraMap k A) B)
          ((CommHopfAlgCat.Hom.mapPointsFunctor f).app _
            (CommHopfAlgCat.baseChangePointsMulEquiv (K := A) B G
              (WithConv.toConv (q.ofConv.comp gG.hom.toAlgHom))))) := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  rw [← CommHopfAlgCat.baseChangeIsoPointsMulEquiv_mapPointsFunctor _ gG f fA hcompat]
  exact (pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv n I J e he B _).symm

end

/-! ## The scalar extension of a Hopf ideal -/

section ScalarExtension

variable {k : Type u} [CommRing k] {A : Type max u v} [CommRing A] [Algebra k A]
variable (n : ℕ) (I : HopfIdeal k (coordinateHopfAlgebra k n))

/-- **The scalar extension of a closed subgroup of `GLₙ` has the same matrix points.** Let `I` be
a Hopf ideal of `O(GLₙ/k)` and `A` a commutative `k`-algebra. The scalar extension of `I`, read
in `O(GLₙ/A)`, cuts out in `GLₙ(B)` the same subgroup as `I`, for every commutative `A`-algebra
`B`. -/
@[simp]
theorem hopfIdealPointsSubgroup_map_baseChangeHopfIdeal
    (B : Type w) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B] :
    hopfIdealPointsSubgroup n
        ((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
          (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom) B =
      hopfIdealPointsSubgroup n I B := by
  ext g
  -- The point of `g` over `A`, read on `A ⊗[k] O(GLₙ/k)`, is the base change of its point over `k`.
  have hg : AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := coordinateHopfAlgebra k n)
        (R := B) (generalLinearToPoint (R := k) n g) =
      WithConv.toConv ((generalLinearToPoint (R := A) n g).ofConv.comp
        ((coordinateHopfAlgebraBaseChangeIso k A n).hom.hom :
          A ⊗[k] coordinateHopfAlgebra k n →ₐ[A] coordinateHopfAlgebra A n)) := by
    rw [← MulEquiv.eq_symm_apply]
    refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
    rw [AlgHom.baseChangePointsMulEquiv_symm_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    exact (generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul n g x).symm
  -- Membership of `g` is membership of its point, over `A` and over `k`.
  have hA := pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff n
    ((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
      (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom) B (generalLinearToPoint (R := A) n g)
  have hk := pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff n I B
    (generalLinearToPoint (R := k) n g)
  rw [pointsMulEquiv_apply, pointToGeneralLinear_generalLinearToPoint] at hA hk
  rw [hA, hk, CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← hg]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem I _).symm

end ScalarExtension

end TauCeti.GeneralLinear
