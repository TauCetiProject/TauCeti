/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.Basic

/-!
# The gauge action of the projective general linear group on connection matrices

A connection `D + A` on the trivial `GLₙ`-torsor over a differential ring `B` is given by a matrix
`A`, and `g ∈ GLₙ(B)` transforms it to `g A g⁻¹ - (Dg) g⁻¹` (`Derivation.matrixGauge`). This file
describes connections on the trivial `PGLₙ`-torsor, that is, tangent vectors of `PGLₙ` at the
identity with values in `B`, by the same matrices. The homomorphism `GLₙ → PGLₙ` sends the matrix
`A` to a tangent vector `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix n A`, every tangent vector
arises in this way, and two matrices give the same one exactly when they differ by a scalar matrix.
On points, `g` goes to `TauCeti.ProjectiveGeneralLinear.pointOfMatrix n g`, and the intrinsic gauge
action `Derivation.pointGauge` of `PGLₙ(B)` becomes the gauge action of matrices.

So a gauge transformation between `PGLₙ`-connections can be given, and checked, by matrices over `B`
modulo scalars, over every coefficient ring `B`. Not every point of `PGLₙ(B)` need come from a
matrix; it does when `B` is local
(`TauCeti.ProjectiveGeneralLinear.mapPointsFunctor_conjugationMap_app_surjective`).

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix`: the differential of `GLₙ → PGLₙ` on matrices.
* `TauCeti.ProjectiveGeneralLinear.pointOfMatrix`: the map `GLₙ(B) → PGLₙ(B)`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix_surjective`,
  `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix_eq_iff`: tangent vectors of `PGLₙ` are matrices
  modulo scalars.
* `TauCeti.ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff`: the kernel of `GLₙ(B) → PGLₙ(B)` is
  the centre.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_pointOfMatrix_tangentOfMatrix`: the gauge action in
  terms of matrices.
-/

public section

open Matrix WithConv

namespace TauCeti.ProjectiveGeneralLinear

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable (n : ℕ) {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The tangent vector of `PGLₙ` given by a matrix: the differential of `GLₙ → PGLₙ`, with the
tangent space of `GLₙ` identified with matrices. As a connection on the trivial `PGLₙ`-torsor it is
the one induced by the connection `D + A` on the trivial `GLₙ`-torsor. -/
def tangentOfMatrix : Matrix (Fin n) (Fin n) B →ₗ⁅B⁆
    Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B) :=
  (derivationCompLieHom (B := B) (conjugationMap n R).hom).comp
    (GeneralLinear.tangentLieEquivMatrix (R := R) (B := B) n).symm.toLieHom

/-- The matrix of a tangent vector of `GLₙ` gives its image in the tangent space of `PGLₙ`. -/
@[simp]
theorem tangentOfMatrix_tangentMatrix
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    tangentOfMatrix n (GeneralLinear.tangentMatrix n d) =
      derivationComp (B := B) (conjugationMap n R).hom d := by
  rw [tangentOfMatrix, LieHom.comp_apply, derivationCompLieHom_apply, LieEquiv.coe_toLieHom,
    ← GeneralLinear.tangentLieEquivMatrix_apply, LieEquiv.symm_apply_apply]

/-- The tangent vector of a matrix `A` acts on the matrix algebra by the commutator with `A`. -/
@[simp]
theorem tangentEnd_tangentOfMatrix (A : Matrix (Fin n) (Fin n) B) :
    tangentEnd n (tangentOfMatrix (R := R) n A) =
      LinearMap.mulLeft B A - LinearMap.mulRight B A := by
  obtain ⟨d, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, tangentOfMatrix_tangentMatrix,
    tangentEnd_derivationComp_conjugationMap]

/-- Every tangent vector of `PGLₙ` is given by a matrix, over every coefficient ring. -/
theorem tangentOfMatrix_surjective :
    Function.Surjective (tangentOfMatrix (R := R) (B := B) n) := fun d ↦ by
  obtain ⟨A, hA⟩ := (mem_range_tangentEnd_iff n (tangentEnd (R := R) n d)).mp ⟨d, rfl⟩
  exact ⟨A, tangentEnd_injective n (by rw [tangentEnd_tangentOfMatrix, hA])⟩

/-- Two matrices give the same tangent vector of `PGLₙ` exactly when they differ by a scalar
matrix. -/
theorem tangentOfMatrix_eq_iff {A A' : Matrix (Fin n) (Fin n) B} :
    tangentOfMatrix (R := R) n A = tangentOfMatrix n A' ↔ ∃ c : B, A = A' + scalar (Fin n) c := by
  rw [← (tangentEnd_injective n).eq_iff, tangentEnd_tangentOfMatrix, tangentEnd_tangentOfMatrix]
  constructor
  · intro h
    have hc : ∀ i j, i ≠ j → Commute (single i j 1) (A - A') := fun i j _ ↦ by
      have hij := LinearMap.congr_fun h (single i j 1)
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hij
      rw [commute_iff_eq, mul_sub, sub_mul]
      linear_combination (norm := noncomm_ring) -hij
    obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single hc
    exact ⟨c, by rw [hc, add_sub_cancel]⟩
  · rintro ⟨c, rfl⟩
    ext1 M
    have hc := (scalar_commute c (Commute.all c) M).eq
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, add_mul,
      mul_add, hc]
    abel

/-- The homomorphism `GLₙ(B) → PGLₙ(B)`, with `GLₙ(B)` the group of invertible matrices. -/
def pointOfMatrix : GL (Fin n) B →* WithConv (coordinateHopfAlgebra n R →ₐ[R] B) :=
  (BialgHom.mapDomain (conjugationMap n R).hom).comp
    (GeneralLinear.pointsMulEquiv (R := R) (A := B) n).symm.toMonoidHom

/-- The point of `PGLₙ` given by the matrix of a point of `GLₙ` is the image of that point. -/
theorem pointOfMatrix_pointsMulEquiv
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] B)) :
    pointOfMatrix n (GeneralLinear.pointsMulEquiv n g) =
      BialgHom.mapDomain (conjugationMap n R).hom g := by
  simp [pointOfMatrix]

/-- The point of `PGLₙ` given by a matrix `g` acts on the matrix algebra by conjugation by `g`. -/
@[simp]
theorem pointsMulEquiv_pointOfMatrix (g : GL (Fin n) B) :
    pointsMulEquiv n R (CommAlgCat.of R B) (pointOfMatrix n g) =
      Matrix.GeneralLinearGroup.innerAut g := by
  obtain ⟨g, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := R) (A := B) n).surjective g
  rw [pointOfMatrix_pointsMulEquiv, BialgHom.mapDomain_apply]
  exact pointsMulEquiv_conjugationMap n R (CommAlgCat.of R B) g

/-- The kernel of `GLₙ(B) → PGLₙ(B)` is the centre of `GLₙ(B)`. -/
@[simp]
theorem pointOfMatrix_eq_one_iff {g : GL (Fin n) B} :
    pointOfMatrix (R := R) n g = 1 ↔ g ∈ Subgroup.center (GL (Fin n) B) := by
  rw [← Matrix.GeneralLinearGroup.innerAut_eq_one_iff, ← pointsMulEquiv_pointOfMatrix (R := R)]
  exact ((pointsMulEquiv n R (CommAlgCat.of R B)).map_eq_one_iff).symm

/-- **The gauge action of `PGLₙ` in terms of matrices.** The gauge transform of the connection given
by `A` by the point given by `g` is the connection given by `g A g⁻¹ - (Dg) g⁻¹`. -/
@[simp]
theorem pointGauge_pointOfMatrix_tangentOfMatrix (D : Derivation R B B) (g : GL (Fin n) B)
    (A : Matrix (Fin n) (Fin n) B) :
    D.pointGauge (pointOfMatrix n g) (tangentOfMatrix n A) =
      tangentOfMatrix n (D.matrixGauge g A) := by
  obtain ⟨g, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := R) (A := B) n).surjective g
  obtain ⟨d, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, pointOfMatrix_pointsMulEquiv,
    ← GeneralLinear.tangentMatrix_pointGauge, tangentOfMatrix_tangentMatrix,
    tangentOfMatrix_tangentMatrix, Derivation.derivationComp_pointGauge]

end

end TauCeti.ProjectiveGeneralLinear
