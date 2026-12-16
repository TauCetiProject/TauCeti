/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Reduction
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Determinant
public import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
public import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Reduction of the quadratic orthogonal group

Over a perfect field `k`, the nilradical of the coordinate ring of `O(q)` is a Hopf
ideal. The resulting smooth closed subgroup `O(q)_red` has the same points as `O(q)` on
reduced algebras. These are the orthogonal factors used for residue quadratic spaces in
S. Cho, *Group schemes and local densities of quadratic lattices in residue characteristic 2*,
§4.1. The defining equations are those of `QuadraticOrthogonal.groupScheme`, preserving
`q` itself, not just its polar form.

For a discriminant-nondegenerate form in characteristic two, the determinant on the
reduction is trivial even on points with values in nonreduced algebras. In particular,
in rank one the reduction has only the identity point over every algebra, unlike `O(q)`
which admits all square roots of unity (`mem_pointsSubgroup_fin_one_iff`). In every odd
rank `reducedPointsHom_surjective_iff` detects reducedness of the value algebra.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsDiscrNondegenerate)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable (k : Type u) [Field k] [PerfectField k] (n : ℕ) (q : QuadraticForm k (Fin n → k))

/-- The coordinate Hopf algebra of the reduction of `O(q)` over a perfect field. -/
noncomputable abbrev reducedCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} k :=
  _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k (coordinateHopfAlgebra k n q))

/-- The reduced orthogonal group scheme `O(q)_red`. -/
noncomputable abbrev reducedGroupScheme :=
  CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k (coordinateHopfAlgebra k n q))

/-- The canonical closed immersion `O(q)_red → O(q)`. -/
noncomputable def reducedInclusion : reducedGroupScheme k n q ⟶ groupScheme k n q :=
  CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra k n q)
    (HopfIdeal.reduction k (coordinateHopfAlgebra k n q))

/-- The inclusion is induced by quotienting by the nilradical. -/
theorem reducedInclusion_def :
    reducedInclusion k n q = CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra k n q)
      (HopfIdeal.reduction k (coordinateHopfAlgebra k n q)) := (rfl)

instance isClosedImmersion_reducedInclusion :
    AlgebraicGeometry.IsClosedImmersion (reducedInclusion k n q).hom.hom.left := by
  rw [reducedInclusion_def]
  infer_instance

/-- The reduced orthogonal group is smooth, even for a singular form. -/
theorem smoothCommHopfAlgProperty_reducedCoordinateHopfAlgebra :
    smoothCommHopfAlgProperty k (reducedCoordinateHopfAlgebra k n q) :=
  smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _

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

/-! ### The determinant in characteristic two -/

variable {k n q A} [CharP k 2]

/-- The determinant on the reduced group scheme is trivial. The value algebra need not be
reduced: the identity already holds at the universal point. -/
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

/-- In rank one the reduction of a regular quadratic orthogonal group has trivial points
on every algebra. -/
theorem reducedPoint_fin_one_eq_one {q : QuadraticForm k (Fin 1 → k)}
    (hq : IsDiscrNondegenerate q)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k 1 q)
      (CommAlgCat.of k A)) :
    p = 1 := by
  apply reducedPointsHom_injective k 1 q A
  rw [map_one]
  apply Subtype.ext
  have h := (mem_detKernelPointsSubgroup_iff_det_eq_one _).mpr
    ⟨(reducedPointsHom k 1 q A p).property, det_reducedPointsHom hq p⟩
  rwa [detKernelPointsSubgroup_fin_one_eq_bot, Subgroup.mem_bot] at h

/-- In odd rank a discriminant-nondegenerate `O(q)` and its reduction have the same
`A`-points exactly when `A` is reduced. A square-zero element `x` supplies the scalar
isometry `1 + x`, whose determinant must be one if it comes from the reduction. -/
theorem reducedPointsHom_surjective_iff (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Function.Surjective (reducedPointsHom k n q A) ↔ IsReduced A := by
  constructor
  · intro h
    refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦ ?_
    have htwo : (2 : A) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap k A) (CharTwo.two_eq_zero (R := k))
    have hsq : (1 + x) ^ 2 = 1 := by simp [add_sq, hx, htwo]
    let ζ : rootsOfUnity 2 A := rootsOfUnity.mkOfPowEq (1 + x) hsq
    obtain ⟨p, hp⟩ := h (scalarMulPoints k n q A (ζ, 1))
    have hdet := det_reducedPointsHom hq p
    rw [hp, det_scalarMulPoints_of_odd hn] at hdet
    simpa [ζ] using congrArg Units.val hdet
  · intro h g
    exact ⟨(reducedPointsMulEquiv k n q A).symm g, by
      rw [← reducedPointsMulEquiv_apply, MulEquiv.apply_symm_apply]⟩

end TauCeti.QuadraticOrthogonal
