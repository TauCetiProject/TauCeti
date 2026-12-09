/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange

/-!
# Base change of the matrix points and Lie algebra cut out by a Hopf ideal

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
in `O(GLₙ/A)`. It cuts out the same matrix points as `I` over every `A`-algebra, and its Lie
algebra is the Lie algebra of `A`-valued tangent vectors of the subgroup cut out by `I`. These two
facts transfer statements about base-ring points of closed subgroups of `GLₙ` to points in an
arbitrary value algebra.

## Main declarations

* `TauCeti.GeneralLinear.pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv`: the
  presented base-change point equivalence preserves the ambient invertible matrix.
* `TauCeti.GeneralLinear.pointsMulEquiv_quotientPointsHom_mapPointsFunctor_of_comp_baseChangeMap`:
  the same for the points of a map out of the presented carrier that is a scalar extension.
* `TauCeti.GeneralLinear.hopfIdealPointsSubgroup_map_baseChangeHopfIdeal`: the scalar extension of
  a Hopf ideal cuts out the same matrix points.
* `TauCeti.GeneralLinear.tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff`
  and `TauCeti.GeneralLinear.map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal`: the
  Lie algebra of the scalar extension is the Lie algebra of coefficient-valued tangent vectors,
  as tangent vectors and as matrices.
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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {A : Type max u v} [CommRing A] [Algebra k A]
variable (n : ℕ)

/-- Evaluating the scalar extension `1 ⊗ x` of a coordinate function of `GLₙ/k`, read in
`O(GLₙ/A)`, at an invertible matrix is evaluating `x` at that matrix. -/
theorem generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul
    {B : Type w} [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    (g : Matrix.GeneralLinearGroup (Fin n) B) (x : coordinateHopfAlgebra k n) :
    (generalLinearToPoint (R := A) n g).ofConv
        ((coordinateHopfAlgebraBaseChangeIso k A n).hom.hom (1 ⊗ₜ[k] x)) =
      (generalLinearToPoint (R := k) n g).ofConv x := by
  have h : (AlgHom.restrictScalars k
        (((generalLinearToPoint (R := A) n g).ofConv.comp
          (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom.toAlgHom :
            A ⊗[k] coordinateHopfAlgebra k n →ₐ[A] B))).comp
      Algebra.TensorProduct.includeRight = (generalLinearToPoint (R := k) n g).ofConv := by
    apply coordinateHopfAlgebra_algHom_ext k n
    intro i j
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]
    rw [coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X.{u, v}, generalLinearToPoint_apply,
      generalLinearToPoint_apply]
  exact DFunLike.congr_fun h x

variable (I : HopfIdeal k (coordinateHopfAlgebra k n))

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
  rw [mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint,
    mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul (A := A)]
    exact h _ (HopfIdeal.mem_map_of_mem _ (CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal hx))
  · have hle : ((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
        (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom).toIdeal ≤
        RingHom.ker ((generalLinearToPoint (R := A) n g).ofConv : _ →+* B) := by
      rw [HopfIdeal.map_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal,
        Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker]
      exact (generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul n g x).trans
        (h x hx)
    exact fun x hx ↦ hle hx

/-- **The Lie algebra of the scalar extension of a closed subgroup of `GLₙ`.** Under the
matrix-preserving comparison `tangentCoefficientLieEquiv`, the Lie algebra of the scalar extension
of `I` to `A`, read in `O(GLₙ/A)`, corresponds to the `A`-valued tangent vectors of `GLₙ/k`
vanishing on `I`. -/
theorem tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff
    (d : Derivation k (coordinateHopfAlgebra k n)
      (Bialgebra.CounitAlgebra k (coordinateHopfAlgebra k n) A)) :
    tangentCoefficientLieEquiv k A n d ∈
        ((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
          (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom).lieSubalgebra (B := A) ↔
      d ∈ I.lieSubalgebra (B := A) := by
  rw [HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
    derivationComp_tangentCoefficientLieEquiv,
    CommHopfAlgCat.tangentBaseChangeLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff]

/-- **The scalar extension of a closed subgroup of `GLₙ` has the same matrix Lie algebra.** The
Lie algebra of the scalar extension of `I` to `A` and the `A`-valued tangent vectors of the
subgroup cut out by `I` are the same Lie subalgebra of `𝔤𝔩ₙ(A)`. -/
theorem map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal :
    (((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
        (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom).lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := A) (B := A) n).toLieHom =
      (I.lieSubalgebra (B := A)).map (tangentLieEquivMatrix (R := k) (B := A) n).toLieHom := by
  ext X
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, tangentLieEquivMatrix_apply]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(tangentCoefficientLieEquiv k A n).symm d, ?_,
      tangentMatrix_tangentCoefficientLieEquiv_symm k A n d⟩
    rwa [← tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff,
      LieEquiv.apply_symm_apply]
  · rintro ⟨d, hd, rfl⟩
    exact ⟨tangentCoefficientLieEquiv k A n d,
      (tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff n I d).mpr hd,
      tangentMatrix_tangentCoefficientLieEquiv k A n d⟩

end ScalarExtension

end TauCeti.GeneralLinear
