/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Reduction
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Congruence.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Determinant
import TauCeti.Algebra.Ring.SquareZero

/-!
# Reduction of the quadratic orthogonal group

Preservation of `q` itself, not just its polar form, defines `O(q)`. Inside `O(q)` the
nilradical of its coordinate ring cuts out `O(q)_red`. Over a reduced base `k`, if the
reduced coordinate ring has reduced tensor square, this is a closed subgroup with the
same points as `O(q)` on reduced algebras.

Over a perfect field, importing `HopfIdeal.Scheme.Reduction` supplies the tensor-square
instance and `CommHopfAlgCat.reductionSpecIso`. Applied to `coordinateHopfAlgebra k n q`, this
isomorphism identifies `reducedGroupScheme k n q` with `GroupScheme.reduced (groupScheme k n q)`
compatibly with `reducedInclusion`. Smoothness follows from
`smoothCommHopfAlgProperty_of_perfectField_of_isReduced` in `Smooth.PerfectField`.
These are the orthogonal factors used for residue quadratic spaces in S. Cho, *Group schemes
and local densities of quadratic lattices in residue characteristic 2*, §4.1.

For a discriminant-nondegenerate form in characteristic two, the determinant on the
reduction is trivial even on points with values in nonreduced algebras. In particular,
in rank one the reduction has only the identity point over every algebra, unlike `O(q)`
which admits all square roots of unity (`mem_pointsSubgroup_fin_one_iff`). In every odd
rank `reducedPointsHom_surjective_iff` detects reducedness of the value algebra.
-/

public section

open CategoryTheory Matrix WithConv
open scoped TensorProduct
open QuadraticForm (IsDiscrNondegenerate)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable (k : Type u) [CommRing k] [IsReduced k] (n : ℕ) (q : QuadraticForm k (Fin n → k))
variable [let H := coordinateHopfAlgebra k n q
          IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]

/-- The coordinate Hopf algebra of the reduction of `O(q)`. -/
noncomputable abbrev reducedCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} k :=
  _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k (coordinateHopfAlgebra k n q))

/-- The reduced orthogonal group scheme `O(q)_red`. -/
noncomputable abbrev reducedGroupScheme :=
  CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k (coordinateHopfAlgebra k n q))

/-- The canonical closed immersion `O(q)_red → O(q)`. -/
noncomputable abbrev reducedInclusion : reducedGroupScheme k n q ⟶ groupScheme k n q :=
  CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k (coordinateHopfAlgebra k n q))

variable (A : Type w) [CommRing A] [Algebra k A]

/-- The matrix of a point of `O(q)_red` over any value algebra, as a point of `O(q)`. -/
noncomputable def reducedPointsHom :
    HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q) (CommAlgCat.of k A) →*
      pointsSubgroup k n q A :=
  (pointsMulEquiv k n q A).toMonoidHom.comp
    (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra k n q)
      (HopfIdeal.reduction k (coordinateHopfAlgebra k n q)) (CommAlgCat.of k A)).hom

/-- The point map reads the matrix after inclusion into `O(q)`. -/
theorem reducedPointsHom_apply
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    reducedPointsHom k n q A p = pointsMulEquiv k n q A
      (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra k n q)
        (HopfIdeal.reduction k (coordinateHopfAlgebra k n q)) (CommAlgCat.of k A) p) := (rfl)

/-- Points of the reduction are determined by their matrices. -/
theorem reducedPointsHom_injective : Function.Injective (reducedPointsHom k n q A) := by
  intro p p' h
  rw [reducedPointsHom_apply, reducedPointsHom_apply] at h
  exact CommHopfAlgCat.quotientPointsHom_injective _ _ _ ((pointsMulEquiv k n q A).injective h)

/-- Over any algebra an isometry lifts to the reduction exactly when its coordinate point
annihilates the nilradical. -/
theorem mem_range_reducedPointsHom_iff (g : pointsSubgroup k n q A) :
    g ∈ Set.range (reducedPointsHom k n q A) ↔
      ∀ x ∈ nilradical (coordinateHopfAlgebra k n q),
        ((pointsMulEquiv k n q A).symm g).ofConv x = 0 := by
  have h := CommHopfAlgCat.mem_range_quotientPointsHom_iff (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k _) (CommAlgCat.of k A) ((pointsMulEquiv k n q A).symm g)
  simp only [HopfIdeal.mem_reduction, ← mem_nilradical] at h
  rw [← h]
  refine exists_congr fun p ↦ ?_
  rw [reducedPointsHom_apply, MulEquiv.eq_symm_apply]

/-- The matrix of a point of the reduction is natural in the value algebra. -/
theorem coe_reducedPointsHom_mapValue {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    (reducedPointsHom k n q B (AlgHom.mapValue φ p) : GL (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B) (reducedPointsHom k n q A p : GL (Fin n) A) := by
  rw [reducedPointsHom_apply, reducedPointsHom_apply, ← CommHopfAlgCat.mapValue_quotientPointsHom,
    coe_pointsMulEquiv_mapValue]

/-- Over a reduced algebra the points of the reduction are exactly the matrices preserving
`q` after scalar extension. -/
noncomputable def reducedPointsMulEquiv [IsReduced A] :
    HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q) (CommAlgCat.of k A) ≃*
      pointsSubgroup k n q A :=
  (_root_.CommHopfAlgCat.reductionPointsMulEquiv (coordinateHopfAlgebra k n q) A).trans
    (pointsMulEquiv k n q A)

/-- On a reduced algebra the equivalence takes the same matrix as the inclusion. -/
@[simp]
theorem reducedPointsMulEquiv_apply [IsReduced A]
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    reducedPointsMulEquiv k n q A p = reducedPointsHom k n q A p := by
  rw [reducedPointsMulEquiv, MulEquiv.trans_apply,
    _root_.CommHopfAlgCat.reductionPointsMulEquiv_apply, reducedPointsHom_apply]

/-- The lift of an isometry over a reduced algebra has the original matrix. -/
@[simp↓]
theorem reducedPointsHom_reducedPointsMulEquiv_symm_apply [IsReduced A]
    (g : pointsSubgroup k n q A) :
    reducedPointsHom k n q A ((reducedPointsMulEquiv k n q A).symm g) = g := by
  rw [← reducedPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Over a reduced algebra, lifting the matrix of a point of `O(q)_red` recovers the point. -/
@[simp↓]
theorem reducedPointsMulEquiv_symm_reducedPointsHom [IsReduced A]
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    (reducedPointsMulEquiv k n q A).symm (reducedPointsHom k n q A p) = p := by
  rw [← reducedPointsMulEquiv_apply, MulEquiv.symm_apply_apply]

/-! ### Change of basis -/

section Congruence

variable {k n q} {q' : QuadraticForm k (Fin n → k)}
variable [let H := coordinateHopfAlgebra k n q'
          IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]

/-- An isometry of forms identifies the reduced coordinate Hopf algebras by descending
`coordinateHopfAlgebraCongr` through the nilradical quotients. -/
noncomputable def reducedCoordinateHopfAlgebraCongr (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x) :
    reducedCoordinateHopfAlgebra k n q ≅ reducedCoordinateHopfAlgebra k n q' :=
  CommHopfAlgCat.quotientIsoOfComapEq (coordinateHopfAlgebraCongr P hP) _ (by
    ext x
    rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_reduction, HopfIdeal.mem_reduction]
    exact IsNilpotent.map_iff (ConcreteCategory.bijective_of_isIso
      (coordinateHopfAlgebraCongr P hP).hom).1)

/-- Change of basis on orthogonal coordinates commutes with quotienting by the nilradical. -/
theorem mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_hom (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q) (HopfIdeal.reduction k _) ≫
        (reducedCoordinateHopfAlgebraCongr P hP).hom =
      (coordinateHopfAlgebraCongr P hP).hom ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q') (HopfIdeal.reduction k _) := by
  rw [reducedCoordinateHopfAlgebraCongr, CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom]

/-- Inverse change of basis on orthogonal coordinates commutes with the nilradical quotient. -/
theorem mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_inv (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q') (HopfIdeal.reduction k _) ≫
        (reducedCoordinateHopfAlgebraCongr P hP).inv =
      (coordinateHopfAlgebraCongr P hP).inv ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q) (HopfIdeal.reduction k _) := by
  rw [reducedCoordinateHopfAlgebraCongr, CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_inv]

/-- Pulling a point of the reduction back along the coordinate isomorphism conjugates its
matrix by `P⁻¹` after extending scalars. -/
theorem reducedPointsHom_mapPointsFunctor_reducedCoordinateHopfAlgebraCongr (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q')
      (CommAlgCat.of k A)) :
    (reducedPointsHom k n q A ((CommHopfAlgCat.Hom.mapPointsFunctor
        (reducedCoordinateHopfAlgebraCongr P hP).hom).app (CommAlgCat.of k A) p) : GL (Fin n) A) =
      GeneralLinearGroup.map (algebraMap k A) P⁻¹ * (reducedPointsHom k n q' A p : GL (Fin n) A) *
        (GeneralLinearGroup.map (algebraMap k A) P⁻¹)⁻¹ := by
  refine (congrArg Subtype.val (reducedPointsHom_apply k n q A _)).trans ?_
  rw [reducedPointsHom_apply,
    ← CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_hom P hP),
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, CommHopfAlgCat.quotientPointsHom]
  -- `quotientPointsHom` is pullback along `mkQuotient` by definition, so both sides now
  -- use the same ambient point of `O(q')` in the unreduced conjugation formula.
  exact pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr A P hP _

/-- Pulling a point of the reduction back along the inverse coordinate isomorphism conjugates
its matrix by `P` after extending scalars. -/
theorem reducedPointsHom_mapPointsFunctor_reducedCoordinateHopfAlgebraCongr_inv (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    (reducedPointsHom k n q' A ((CommHopfAlgCat.Hom.mapPointsFunctor
        (reducedCoordinateHopfAlgebraCongr P hP).inv).app (CommAlgCat.of k A) p) : GL (Fin n) A) =
      GeneralLinearGroup.map (algebraMap k A) P * (reducedPointsHom k n q A p : GL (Fin n) A) *
        (GeneralLinearGroup.map (algebraMap k A) P)⁻¹ := by
  refine (congrArg Subtype.val (reducedPointsHom_apply k n q' A _)).trans ?_
  rw [reducedPointsHom_apply,
    ← CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_inv P hP),
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, CommHopfAlgCat.quotientPointsHom]
  -- Pullback along `mkQuotient` gives the ambient point of `O(q)` on both sides.
  exact pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr_inv A P hP _

end Congruence

/-! ### The determinant in characteristic two -/

variable {k n q A} [CharP k 2]

/-- In characteristic two the determinant on the reduction of the orthogonal group of a
discriminant-nondegenerate form is trivial. The value algebra need not be reduced: the
identity already holds at the universal point. -/
@[simp]
theorem det_reducedPointsHom (hq : IsDiscrNondegenerate q)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    Matrix.GeneralLinearGroup.det (reducedPointsHom k n q A p : GL (Fin n) A) = 1 := by
  let H := reducedCoordinateHopfAlgebra k n q
  let u : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k H) := toConv (AlgHom.id k H)
  have hu : Matrix.GeneralLinearGroup.det (reducedPointsHom k n q H u : GL (Fin n) H) = 1 := by
    have : CharP H 2 := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := k)
      (A := H)) 2
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    apply frobenius_inj H 2
    rw [map_one, frobenius_def]
    exact det_sq_eq_one_of_mem_pointsSubgroup hq (reducedPointsHom k n q H u).property
  have hp : AlgHom.mapValue p.ofConv u = p := by
    simp only [u, AlgHom.mapValue_apply, AlgHom.comp_id, toConv_ofConv]
  rw [← hp, coe_reducedPointsHom_mapValue, Matrix.GeneralLinearGroup.map_det, hu, map_one]

/-- In characteristic two the reduced orthogonal group of a discriminant-nondegenerate
rank-one form has only the identity point over every algebra. -/
theorem reducedPoint_fin_one_eq_one {q : QuadraticForm k (Fin 1 → k)}
    [let H := coordinateHopfAlgebra k 1 q
     IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]
    (hq : IsDiscrNondegenerate q)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k 1 q)
      (CommAlgCat.of k A)) :
    p = 1 := by
  apply reducedPointsHom_injective k 1 q A
  rw [map_one]
  apply Subtype.ext
  have h := (mem_detKernelPointsSubgroup_iff_det_eq_one _).mpr
    ⟨(reducedPointsHom k 1 q A p).property, det_reducedPointsHom hq p⟩
  rw [detKernelPointsSubgroup_fin_one_eq_bot, Subgroup.mem_bot] at h
  simpa only [OneMemClass.coe_one] using h

/-- In characteristic two, for a discriminant-nondegenerate form of odd rank, `O(q)` and its
reduction have the same `A`-points exactly when `A` is reduced. A square-zero `x` supplies the
scalar isometry `1 + x`, whose determinant must be one if it comes from the reduction. -/
theorem reducedPointsHom_surjective_iff (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Function.Surjective (reducedPointsHom k n q A) ↔ IsReduced A := by
  constructor
  · intro h
    refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦ ?_
    have htwo : (2 : A) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap k A) (CharTwo.two_eq_zero (R := k))
    have hsq : (1 + x) ^ 2 = 1 := by
      simp [one_add_pow_of_sq_eq_zero hx 2, nsmul_eq_mul, htwo]
    let ζ : rootsOfUnity 2 A := rootsOfUnity.mkOfPowEq (1 + x) hsq
    obtain ⟨p, hp⟩ := h (scalarMulPoints k n q A (ζ, 1))
    have hdet := det_reducedPointsHom hq p
    rw [hp, det_scalarMulPoints_of_odd hn] at hdet
    simpa [ζ] using congrArg Units.val hdet
  · intro h g
    exact ⟨(reducedPointsMulEquiv k n q A).symm g,
      reducedPointsHom_reducedPointsMulEquiv_symm_apply k n q A g⟩

end TauCeti.QuadraticOrthogonal
