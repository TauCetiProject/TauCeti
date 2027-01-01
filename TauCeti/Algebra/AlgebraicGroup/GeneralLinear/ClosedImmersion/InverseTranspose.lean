/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose

/-!
# Inverse transpose in matrix coordinates

Let `e` be a closed immersion of an affine group, or only an affine monoid, `G = Spec H` over a
commutative ring `k` into `GLₙ`, and let `φ` be an endomorphism of `G`. This file compares three
ways to say that `φ` is inverse transpose, or the inverse adjoint for a bilinear form, in the
coordinates `e`: on coordinate algebras, on the universal point, which is the identity of `H`, and
on the points with values in every commutative `k`-algebra.

## Main results

* `TauCeti.GeneralLinear.ClosedImmersion.coord_inverseTransposeCoordinateIso_iff`: an endomorphism
  is inverse transpose in given matrix coordinates if it is so on the universal point.
* `TauCeti.GeneralLinear.ClosedImmersion.map_transpose_onPoints_mapDomain_mul_mul`: the matrix
  `φ(x)ᵀ * S * x` of a point `x` is the image of this matrix for the universal point.
* `TauCeti.GeneralLinear.ClosedImmersion.transpose_onPoints_mapDomain_mul_mul_eq`: an endomorphism
  which is the inverse adjoint for a form on the universal point is so on every point.
* `TauCeti.GeneralLinear.ClosedImmersion.coord_conj_inverseTransposeCoordinateIso`: an endomorphism
  which is the inverse adjoint for the form `Pᵀ * P` is inverse transpose after the change of basis
  with `P`.
-/

public section

open Matrix WithConv
open scoped MatrixGroups

namespace TauCeti.GeneralLinear.ClosedImmersion

universe u

variable {k : Type u} [CommRing k] {H : Type*} [CommRing H] [Bialgebra k H] {φ : H →ₐc[k] H}
  (e : ClosedImmersion k H)

/-- If `φ` is inverse transpose in the matrix coordinates `e`, then it sends every point, with
values in any algebra, to the point with the inverse transpose matrix. -/
theorem onPoints_mapDomain_eq_inverseTranspose
    (he : ∀ x, e.coord ((inverseTransposeCoordinateIso k e.dim).hom.hom x) = φ (e.coord x))
    {A : Type*} [CommRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    e.onPoints A (BialgHom.mapDomain φ x) =
      GeneralLinearGroup.inverseTranspose (e.onPoints A x) := by
  rw [onPoints_eq, onPoints_eq, ← pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso]
  refine congrArg (pointsMulEquiv e.dim) (WithConv.ext (AlgHom.ext fun y ↦ ?_))
  simp only [BialgHom.mapDomain_apply_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  rw [he]

/-- An endomorphism `φ` is inverse transpose in the matrix coordinates `e` exactly when it sends the
universal point, the identity of `H`, to the point with the inverse transpose matrix. -/
theorem coord_inverseTransposeCoordinateIso_iff :
    (∀ x, e.coord ((inverseTransposeCoordinateIso k e.dim).hom.hom x) = φ (e.coord x)) ↔
      e.onPoints H (BialgHom.mapDomain φ (toConv (AlgHom.id k H))) =
        GeneralLinearGroup.inverseTranspose (e.onPoints H (toConv (AlgHom.id k H))) := by
  refine ⟨fun h ↦ e.onPoints_mapDomain_eq_inverseTranspose h _, fun h x ↦ ?_⟩
  rw [onPoints_eq, onPoints_eq, ← pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
    (pointsMulEquiv e.dim).injective.eq_iff, WithConv.ext_iff, AlgHom.ext_iff] at h
  simpa only [BialgHom.mapDomain_apply_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    AlgHom.id_apply] using (h x).symm

/-- The matrix `φ(x)ᵀ * S * x` of a point `x`, with values in any commutative `k`-algebra, is the
image of this matrix for the universal point, the identity of `H`. -/
theorem map_transpose_onPoints_mapDomain_mul_mul (φ : H →ₐc[k] H)
    (S : Matrix (Fin e.dim) (Fin e.dim) k) {A : Type*} [CommRing A] [Algebra k A]
    (x : WithConv (H →ₐ[k] A)) :
    ((e.onPoints H (BialgHom.mapDomain φ (toConv (AlgHom.id k H)))).valᵀ *
      S.map (algebraMap k H) * (e.onPoints H (toConv (AlgHom.id k H))).val).map x.ofConv =
        (e.onPoints A (BialgHom.mapDomain φ x)).valᵀ * S.map (algebraMap k A) *
          (e.onPoints A x).val := by
  have hS : (S.map (algebraMap k H)).map x.ofConv = S.map (algebraMap k A) := by
    ext i j
    simp
  rw [e.onPoints_mapDomain_eq_map A φ x, e.onPoints_eq_map A x, GeneralLinearGroup.val_map_apply,
    GeneralLinearGroup.val_map_apply, RingHom.coe_coe, ← hS, ← transpose_map, Matrix.map_mul,
    Matrix.map_mul]

/-- **The inverse-adjoint equation on all points.** If `φ` is the inverse adjoint for the form `S`
on the universal point, then `φ(x)ᵀ * S * x = S` for the points `x` with values in every commutative
`k`-algebra, in any universe. -/
theorem transpose_onPoints_mapDomain_mul_mul_eq {S : Matrix (Fin e.dim) (Fin e.dim) k}
    (h : (e.onPoints H (BialgHom.mapDomain φ (toConv (AlgHom.id k H)))).valᵀ *
      S.map (algebraMap k H) * (e.onPoints H (toConv (AlgHom.id k H))).val =
        S.map (algebraMap k H))
    {A : Type*} [CommRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    (e.onPoints A (BialgHom.mapDomain φ x)).valᵀ * S.map (algebraMap k A) * (e.onPoints A x).val =
      S.map (algebraMap k A) := by
  rw [← map_transpose_onPoints_mapDomain_mul_mul, h]
  ext i j
  simp

/-- If `φ` is the inverse adjoint for the form `Pᵀ * P`, then it is inverse transpose after the
change of basis with `P`. -/
theorem coord_conj_inverseTransposeCoordinateIso (P : GL (Fin e.dim) k)
    (h : (e.onPoints H (BialgHom.mapDomain φ (toConv (AlgHom.id k H)))).valᵀ *
      (P.valᵀ * P.val).map (algebraMap k H) * (e.onPoints H (toConv (AlgHom.id k H))).val =
        (P.valᵀ * P.val).map (algebraMap k H)) (x : coordinateHopfAlgebra k e.dim) :
    (e.conj P).coord ((inverseTransposeCoordinateIso k e.dim).hom.hom x) =
      φ ((e.conj P).coord x) := by
  -- The dimension of `e.conj P` is `e.dim` by definition, and it occurs in the types of the
  -- coordinates, so the criterion for `e.conj P` is applied up to this unfolding.
  refine (e.conj P).coord_inverseTransposeCoordinateIso_iff.2 ?_ x
  set Q := GeneralLinearGroup.map (algebraMap k H) P
  set X := e.onPoints H (toConv (AlgHom.id k H))
  set Y := e.onPoints H (BialgHom.mapDomain φ (toConv (AlgHom.id k H)))
  have hPQ : (P.valᵀ * P.val).map (algebraMap k H) = Q.valᵀ * Q.val := by
    rw [Matrix.map_mul, transpose_map, GeneralLinearGroup.val_map_apply]
  rw [hPQ] at h
  have hQ₁ : Q.val * (Q⁻¹).val = 1 := Q.mul_inv
  have hQ₂ : (Q⁻¹).valᵀ * Q.valᵀ = 1 := by rw [← transpose_mul, hQ₁, transpose_one]
  have hYX : (Q * Y * Q⁻¹).valᵀ * (Q * X * Q⁻¹).val = 1 := by
    calc (Q * Y * Q⁻¹).valᵀ * (Q * X * Q⁻¹).val
        = (Q⁻¹).valᵀ * (Y.valᵀ * (Q.valᵀ * Q.val) * X.val) * (Q⁻¹).val := by
          simp only [Units.val_mul, transpose_mul, mul_assoc]
      _ = (Q⁻¹).valᵀ * Q.valᵀ * (Q.val * (Q⁻¹).val) := by rw [h]; simp only [mul_assoc]
      _ = 1 := by rw [hQ₁, hQ₂, one_mul]
  have hconj : Q * Y * Q⁻¹ = GeneralLinearGroup.inverseTranspose (Q * X * Q⁻¹) := by
    refine Units.ext ?_
    rw [GeneralLinearGroup.coe_inverseTranspose, ← transpose_inj, transpose_transpose]
    exact (Units.inv_eq_of_mul_eq_one_left hYX).symm
  -- For the same reason `onPoints_conj`, about matrices of size `(e.conj P).dim`, is composed with
  -- an equation of matrices of size `e.dim` and not rewritten with.
  exact (e.onPoints_conj H P _).trans
    (hconj.trans (congrArg GeneralLinearGroup.inverseTranspose (e.onPoints_conj H P _).symm))

end TauCeti.GeneralLinear.ClosedImmersion
