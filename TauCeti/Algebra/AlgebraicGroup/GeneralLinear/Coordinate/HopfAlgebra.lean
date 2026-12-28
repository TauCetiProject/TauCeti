/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Bialgebra
public import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The general linear coordinate Hopf algebra

For a commutative ring `R`, this file constructs the coordinate Hopf algebra of `GLₙ` as

`R[Xᵢⱼ][det(X)⁻¹]`.

The matrix-monoid comultiplication and counit extend across the localization because the generic
determinant is group-like. The antipode evaluates the polynomial generators at the nonsingular
inverse of the localized generic matrix. The bialgebra and Hopf laws are proved by localization
extensionality and polynomial-generator calculations; in particular, the construction never
assumes that the localization map is injective.

The raw structure dictionaries are named values rather than global instances. The bundled
`coordinateHopfAlgebra` is the coherence boundary for the chosen matrix-coordinate structure,
and `finiteTypeCoordinateHopfAlgebra` records that this localization is of finite type. The
construction includes rank zero and the zero ring, with no nontriviality or positive-rank
hypothesis.

## Main declarations

* `TauCeti.GeneralLinear.CoordinateRing`: the determinant localization.
* `TauCeti.GeneralLinear.comul`, `TauCeti.GeneralLinear.counit`: the localized coalgebra maps.
* `TauCeti.GeneralLinear.antipode`: the inverse-matrix antipode.
* `TauCeti.GeneralLinear.hopfAlgebra`: the selected Hopf-algebra dictionary.
* `TauCeti.GeneralLinear.coordinateHopfAlgebra`: the bundled commutative Hopf algebra.
* `TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X`: its generic entries
  and their antipode images generate its carrier as an algebra.
* `TauCeti.GeneralLinear.algebraMap_coordinateHopfAlgebra_zero_surjective`: `O(GL₀)` is the
  base ring.
* `TauCeti.GeneralLinear.adjoin_range_map_genericMatrix`: the images of the generic entries
  generate the target of a surjective morphism once they generate the inverse image matrix.
* `TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra`: its finite-type package, which is
  `FiniteTypeCommHopfAlgCat.of` of `coordinateHopfAlgebra`
  (`TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra_eq_of`).

## References

* J. S. Milne, *Basic Theory of Affine Group Schemes*, Chapter IV, §1.8.
* The Stacks Project, Tags
  [022W](https://stacks.math.columbia.edu/tag/022W),
  [022X](https://stacks.math.columbia.edu/tag/022X), and
  [00CM](https://stacks.math.columbia.edu/tag/00CM).
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace GeneralLinear

open Algebra.TensorProduct

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The coordinate ring of `GLₙ`, obtained by inverting the determinant of Mathlib's generic
matrix in the matrix-monoid coordinate ring. -/
abbrev CoordinateRing :=
  Localization.Away
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))

/-- The canonical algebra map from the matrix-monoid coordinate ring into its determinant
localization. -/
noncomputable def coordinateRingMap :
    MatrixMonoid.CoordinateRing R (Fin n) →ₐ[R] CoordinateRing R n :=
  IsScalarTower.toAlgHom R (MatrixMonoid.CoordinateRing R (Fin n)) (CoordinateRing R n)

/-- The canonical map into the determinant localization agrees with its algebra map. -/
@[simp ←]
theorem coordinateRingMap_apply (x : MatrixMonoid.CoordinateRing R (Fin n)) :
    coordinateRingMap R n x =
      algebraMap (MatrixMonoid.CoordinateRing R (Fin n)) (CoordinateRing R n) x :=
  (rfl)

/-- Mathlib's generic matrix after applying the canonical map into the determinant localization. -/
noncomputable def localizedGenericMatrix :
    Matrix (Fin n) (Fin n) (CoordinateRing R n) :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) R).map (coordinateRingMap R n)

/-- An entry of the localized generic matrix is the image of the corresponding polynomial
generator. -/
@[simp]
theorem localizedGenericMatrix_apply (i j : Fin n) :
    localizedGenericMatrix R n i j =
      coordinateRingMap R n (MvPolynomial.X (i, j)) := by
  simp [localizedGenericMatrix, Matrix.mvPolynomialX]

/-- The matrix-monoid comultiplication followed by localization in both tensor factors. -/
private noncomputable def comulBase :
    MatrixMonoid.CoordinateRing R (Fin n) →ₐ[R]
      CoordinateRing R n ⊗[R] CoordinateRing R n :=
  (Algebra.TensorProduct.map (coordinateRingMap R n) (coordinateRingMap R n)).comp
    (MatrixMonoid.comul R (Fin n))

/-- The determinant of the localized generic matrix is the image of the generic determinant. -/
@[simp]
theorem det_localizedGenericMatrix :
    Matrix.det (localizedGenericMatrix R n) =
      coordinateRingMap R n
        (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)) := by
  rw [localizedGenericMatrix, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]

/-- The determinant of the localized generic matrix is a unit. -/
theorem isUnit_det_localizedGenericMatrix :
    IsUnit (Matrix.det (localizedGenericMatrix R n)) := by
  rw [det_localizedGenericMatrix]
  exact IsLocalization.Away.algebraMap_isUnit
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))

private theorem comulBase_determinant_isUnit :
    IsUnit (comulBase R n
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) := by
  rw [comulBase, AlgHom.comp_apply, MatrixMonoid.comul_determinant, map_tmul]
  have h : IsUnit
      (coordinateRingMap R n
        (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) :=
    IsLocalization.Away.algebraMap_isUnit
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
  have hl : IsUnit
      ((includeLeft : CoordinateRing R n →ₐ[R]
        CoordinateRing R n ⊗[R] CoordinateRing R n)
        (coordinateRingMap R n
          (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)))) :=
    h.map includeLeft
  have hr : IsUnit
      ((includeRight : CoordinateRing R n →ₐ[R]
        CoordinateRing R n ⊗[R] CoordinateRing R n)
        (coordinateRingMap R n
          (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)))) :=
    h.map includeRight
  convert hl.mul hr using 1
  simp

/-- The matrix-multiplication comultiplication extended across the determinant localization. -/
noncomputable def comul :
    CoordinateRing R n →ₐ[R] CoordinateRing R n ⊗[R] CoordinateRing R n :=
  IsLocalization.Away.liftAlgHom
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
    (comulBase_determinant_isUnit R n)

private theorem counitBase_determinant_isUnit :
    IsUnit (MatrixMonoid.counit R (Fin n)
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) := by
  rw [MatrixMonoid.counit_determinant]
  exact isUnit_one

/-- The identity-matrix counit extended across the determinant localization. -/
noncomputable def counit : CoordinateRing R n →ₐ[R] R :=
  IsLocalization.Away.liftAlgHom
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
    (counitBase_determinant_isUnit R n)

/-- The localized comultiplication restricts to the matrix-monoid comultiplication followed by
the two canonical localization maps. -/
@[simp low]
theorem comul_coordinateRingMap (x : MatrixMonoid.CoordinateRing R (Fin n)) :
    comul R n (coordinateRingMap R n x) =
      Algebra.TensorProduct.map (coordinateRingMap R n) (coordinateRingMap R n)
        (MatrixMonoid.comul R (Fin n) x) := by
  simp [-coordinateRingMap_apply, comul, coordinateRingMap, comulBase]

/-- The localized counit restricts to the matrix-monoid counit. -/
@[simp low]
theorem counit_coordinateRingMap (x : MatrixMonoid.CoordinateRing R (Fin n)) :
    counit R n (coordinateRingMap R n x) = MatrixMonoid.counit R (Fin n) x := by
  simp [-coordinateRingMap_apply, counit, coordinateRingMap]

/-- Evaluation of matrix coordinates at the inverse of the localized generic matrix. -/
private noncomputable def antipodeBase :
    MatrixMonoid.CoordinateRing R (Fin n) →ₐ[R] CoordinateRing R n :=
  MvPolynomial.aeval fun ij : Fin n × Fin n => ((localizedGenericMatrix R n)⁻¹) ij.1 ij.2

private theorem antipodeBase_determinant_isUnit :
    IsUnit (antipodeBase R n
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) := by
  rw [antipodeBase, AlgHom.map_det]
  rw [Matrix.mvPolynomialX_mapMatrix_aeval]
  exact Matrix.isUnit_nonsing_inv_det _ (isUnit_det_localizedGenericMatrix R n)

/-- The antipode of the general linear coordinate ring. It evaluates the polynomial generators
at the nonsingular inverse of the localized generic matrix and extends across the localization. -/
noncomputable def antipode : CoordinateRing R n →ₐ[R] CoordinateRing R n :=
  IsLocalization.Away.liftAlgHom
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
    (antipodeBase_determinant_isUnit R n)

/-- On the polynomial subalgebra, the antipode is evaluation at the nonsingular inverse of the
localized generic matrix. -/
@[simp low]
theorem antipode_coordinateRingMap (x : MatrixMonoid.CoordinateRing R (Fin n)) :
    antipode R n (coordinateRingMap R n x) =
      MvPolynomial.aeval
        (fun ij : Fin n × Fin n => ((localizedGenericMatrix R n)⁻¹) ij.1 ij.2) x := by
  simp [-coordinateRingMap_apply, antipode, coordinateRingMap, antipodeBase]

/-- Two algebra homomorphisms out of the determinant localization are equal if they agree on the
matrix-monoid coordinate ring. -/
theorem algHom_ext_away {T : Type*} [Semiring T] [Algebra R T]
    {f g : CoordinateRing R n →ₐ[R] T}
    (h : f.comp (coordinateRingMap R n) = g.comp (coordinateRingMap R n)) : f = g :=
  IsLocalization.algHom_ext
    (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) h

/-- Comultiplication sends a localized generic entry to the matrix-multiplication sum. -/
@[simp]
theorem comul_X (i j : Fin n) :
    comul R n (coordinateRingMap R n (MvPolynomial.X (i, j))) =
      ∑ k : Fin n,
        coordinateRingMap R n (MvPolynomial.X (i, k)) ⊗ₜ[R]
          coordinateRingMap R n (MvPolynomial.X (k, j)) := by
  rw [comul_coordinateRingMap]
  simp [MatrixMonoid.comul_X]

/-- The counit sends a localized generic entry to the corresponding identity-matrix entry. -/
@[simp]
theorem counit_X (i j : Fin n) :
    counit R n (coordinateRingMap R n (MvPolynomial.X (i, j))) =
      if i = j then 1 else 0 := by
  rw [counit_coordinateRingMap]
  exact MatrixMonoid.counit_X R (Fin n) i j

/-- The antipode sends a localized generic entry to the corresponding entry of the nonsingular
inverse. -/
@[simp]
theorem antipode_X (i j : Fin n) :
    antipode R n (coordinateRingMap R n (MvPolynomial.X (i, j))) =
      ((localizedGenericMatrix R n)⁻¹) i j := by
  rw [antipode_coordinateRingMap]
  simp

/-- Applying comultiplication entrywise to the localized generic matrix gives the product of its
left- and right-tensor copies, in the order representing ordinary matrix multiplication. -/
@[simp]
theorem map_comul_localizedGenericMatrix :
    (localizedGenericMatrix R n).map (comul R n) =
      (localizedGenericMatrix R n).map
          (includeLeft : CoordinateRing R n →ₐ[R]
            CoordinateRing R n ⊗[R] CoordinateRing R n) *
        (localizedGenericMatrix R n).map
          (includeRight : CoordinateRing R n →ₐ[R]
            CoordinateRing R n ⊗[R] CoordinateRing R n) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Applying the counit entrywise to the localized generic matrix gives the identity matrix. -/
@[simp]
theorem map_counit_localizedGenericMatrix :
    (localizedGenericMatrix R n).map (counit R n) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Applying the antipode entrywise to the localized generic matrix gives its nonsingular
inverse. -/
@[simp]
theorem map_antipode_localizedGenericMatrix :
    (localizedGenericMatrix R n).map (antipode R n) =
      (localizedGenericMatrix R n)⁻¹ := by
  ext i j
  simp

/-- The determinant of the localized generic matrix remains group-like for the localized
comultiplication. -/
theorem comul_det_localizedGenericMatrix :
    comul R n (Matrix.det (localizedGenericMatrix R n)) =
      Matrix.det (localizedGenericMatrix R n) ⊗ₜ[R]
        Matrix.det (localizedGenericMatrix R n) := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_comul_localizedGenericMatrix,
    Matrix.det_mul]
  rw [← AlgHom.mapMatrix_apply
      (includeLeft : CoordinateRing R n →ₐ[R]
        CoordinateRing R n ⊗[R] CoordinateRing R n),
    ← AlgHom.mapMatrix_apply
      (includeRight : CoordinateRing R n →ₐ[R]
        CoordinateRing R n ⊗[R] CoordinateRing R n),
    ← AlgHom.map_det, ← AlgHom.map_det]
  simp

/-- The counit sends the determinant of the localized generic matrix to one. -/
theorem counit_det_localizedGenericMatrix :
    counit R n (Matrix.det (localizedGenericMatrix R n)) = 1 := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_counit_localizedGenericMatrix,
    Matrix.det_one]

/-- The antipode sends the localized generic determinant to its ring inverse. -/
theorem antipode_det_localizedGenericMatrix :
    antipode R n (Matrix.det (localizedGenericMatrix R n)) =
      Ring.inverse (Matrix.det (localizedGenericMatrix R n)) := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_antipode_localizedGenericMatrix,
    Matrix.det_nonsing_inv]

private theorem adjoin_X_union_antipode_X :
    Algebra.adjoin R
        (Set.range (fun ij : Fin n × Fin n =>
          coordinateRingMap R n (MvPolynomial.X ij)) ∪
        Set.range (fun ij : Fin n × Fin n =>
          antipode R n (coordinateRingMap R n (MvPolynomial.X ij)))) =
      ⊤ := by
  let B : Subalgebra R (CoordinateRing R n) :=
    Algebra.adjoin R
      (Set.range (fun ij : Fin n × Fin n =>
        coordinateRingMap R n (MvPolynomial.X ij)) ∪
      Set.range (fun ij : Fin n × Fin n =>
        antipode R n (coordinateRingMap R n (MvPolynomial.X ij))))
  -- The variables generate the polynomial ring, so each map's range is generated by its
  -- corresponding family of entries.
  have hpoly : (coordinateRingMap R n).range ≤ B := by
    rw [MvPolynomial.aeval_unique (coordinateRingMap R n), MvPolynomial.aeval_range]
    exact Algebra.adjoin_mono Set.subset_union_left
  have hantipodePoly : ((antipode R n).comp (coordinateRingMap R n)).range ≤ B := by
    rw [MvPolynomial.aeval_unique ((antipode R n).comp (coordinateRingMap R n)),
      MvPolynomial.aeval_range]
    exact Algebra.adjoin_mono Set.subset_union_right
  have hinv : Ring.inverse (Matrix.det (localizedGenericMatrix R n)) ∈ B := by
    rw [← antipode_det_localizedGenericMatrix, det_localizedGenericMatrix]
    exact hantipodePoly ⟨_, rfl⟩
  apply Algebra.eq_top_iff.mpr
  intro z
  obtain ⟨m, p, hz⟩ :=
    IsLocalization.Away.surj (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)) z
  simp only [← coordinateRingMap_apply, ← det_localizedGenericMatrix] at hz
  rw [(Ring.eq_mul_inverse_iff_mul_eq _ _ _
    ((isUnit_det_localizedGenericMatrix R n).pow m)).mpr hz, ← Ring.inverse_pow]
  exact B.mul_mem (hpoly ⟨p, rfl⟩) (B.pow_mem hinv m)

private theorem comul_coassoc :
    (Algebra.TensorProduct.assoc R R R
        (CoordinateRing R n) (CoordinateRing R n) (CoordinateRing R n)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul R n) (.id R (CoordinateRing R n))).comp
        (comul R n)) =
      (Algebra.TensorProduct.map (.id R (CoordinateRing R n)) (comul R n)).comp
        (comul R n) := by
  apply algHom_ext_away R n
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, comul_X, map_sum, map_tmul, AlgHom.id_apply]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  simp only [map_sum]
  rw [Finset.sum_comm]
  rfl

private theorem comul_rTensor_counit :
    (Algebra.TensorProduct.map (counit R n) (.id R (CoordinateRing R n))).comp
        (comul R n) =
      (Algebra.TensorProduct.lid R (CoordinateRing R n)).symm := by
  apply algHom_ext_away R n
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, comul_X, map_sum, map_tmul, counit_X, AlgHom.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki.symm]
  · simp

private theorem comul_lTensor_counit :
    (Algebra.TensorProduct.map (.id R (CoordinateRing R n)) (counit R n)).comp
        (comul R n) =
      (Algebra.TensorProduct.rid R R (CoordinateRing R n)).symm := by
  apply algHom_ext_away R n
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, comul_X, map_sum, map_tmul, counit_X, AlgHom.id_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · simp

/-- The bialgebra structure on the determinant localization, with matrix-multiplication
comultiplication and identity-matrix counit.

This is intentionally a named value rather than a global instance. -/
@[instance_reducible]
noncomputable def bialgebra : Bialgebra R (CoordinateRing R n) :=
  Bialgebra.ofAlgHom (comul R n) (counit R n)
    (comul_coassoc R n) (comul_rTensor_counit R n) (comul_lTensor_counit R n)

private theorem mul_antipode_rTensor_comul :
    (Algebra.TensorProduct.lift (antipode R n) (.id R (CoordinateRing R n))
      fun _ _ ↦ Commute.all _ _).comp (comul R n) =
        (Algebra.ofId R (CoordinateRing R n)).comp (counit R n) := by
  apply algHom_ext_away R n
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, comul_X, map_sum, counit_X]
  simpa [antipodeBase, Matrix.mul_apply, Matrix.one_apply] using congrFun
    (congrFun (Matrix.nonsing_inv_mul (localizedGenericMatrix R n)
      (isUnit_det_localizedGenericMatrix R n)) i) j

private theorem mul_antipode_lTensor_comul :
    (Algebra.TensorProduct.lift (.id R (CoordinateRing R n)) (antipode R n)
      fun _ _ ↦ Commute.all _ _).comp (comul R n) =
        (Algebra.ofId R (CoordinateRing R n)).comp (counit R n) := by
  apply algHom_ext_away R n
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, comul_X, map_sum, counit_X]
  simpa [antipodeBase, Matrix.mul_apply, Matrix.one_apply] using congrFun
    (congrFun (Matrix.mul_nonsing_inv (localizedGenericMatrix R n)
      (isUnit_det_localizedGenericMatrix R n)) i) j

/-- The Hopf-algebra structure on the determinant localization whose antipode is inverse-matrix
evaluation.

This is intentionally a named value rather than a global instance. Use `coordinateHopfAlgebra`
as the bundled coherence boundary. -/
@[instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra R (CoordinateRing R n) := by
  letI : Bialgebra R (CoordinateRing R n) := bialgebra R n
  exact HopfAlgebra.ofAlgHom (antipode R n)
    (mul_antipode_rTensor_comul R n) (mul_antipode_lTensor_comul R n)

/-- Selecting `hopfAlgebra R n` makes its comultiplication the explicit localized map `comul R n`.
The equality is heterogeneous because opacity hides the stored module structure. -/
theorem hopfAlgebra_comul :
    HEq (letI : Module R (CoordinateRing R n) :=
        (hopfAlgebra R n).toAlgebra.toModule
      letI : Coalgebra R (CoordinateRing R n) := (hopfAlgebra R n).toCoalgebra
      Coalgebra.comul (R := R) (A := CoordinateRing R n)) (comul R n).toLinearMap :=
  heq_of_eq rfl

/-- Selecting `hopfAlgebra R n` makes its counit the explicit localized map `counit R n`.
The equality is heterogeneous because opacity hides the stored module structure. -/
theorem hopfAlgebra_counit :
    HEq (letI : Module R (CoordinateRing R n) :=
        (hopfAlgebra R n).toAlgebra.toModule
      letI : Coalgebra R (CoordinateRing R n) := (hopfAlgebra R n).toCoalgebra
      Coalgebra.counit (R := R) (A := CoordinateRing R n)) (counit R n).toLinearMap :=
  heq_of_eq rfl

/-- Selecting `hopfAlgebra R n` makes its antipode the explicit inverse-matrix map `antipode R n`.
The equality is heterogeneous because opacity hides the stored module structure. -/
theorem hopfAlgebra_antipode :
    HEq (letI : Module R (CoordinateRing R n) :=
        (hopfAlgebra R n).toAlgebra.toModule
      letI : HopfAlgebra R (CoordinateRing R n) := hopfAlgebra R n
      HopfAlgebra.antipode R (A := CoordinateRing R n)) (antipode R n).toLinearMap :=
  heq_of_eq rfl

/-- The determinant localization bundled with the selected general linear Hopf-algebra
structure. -/
noncomputable def coordinateHopfAlgebra : _root_.CommHopfAlgCat R :=
  letI : HopfAlgebra R (CoordinateRing R n) := hopfAlgebra R n
  _root_.CommHopfAlgCat.of R (CoordinateRing R n)

/-- The canonical algebra equivalence from the determinant localization to the carrier of its
bundled coordinate Hopf algebra. -/
noncomputable def coordinateHopfAlgebraAlgEquiv :
    CoordinateRing R n ≃ₐ[R] coordinateHopfAlgebra R n := by
  letI : HopfAlgebra R (CoordinateRing R n) := hopfAlgebra R n
  exact AlgEquiv.refl

/-- The coordinate Hopf algebra of `GLₙ` is flat over the base ring: it is a localization of a
polynomial ring. -/
instance : Module.Flat R (coordinateHopfAlgebra R n) :=
  .of_linearEquiv (coordinateHopfAlgebraAlgEquiv R n).symm.toLinearEquiv

/-- The localized generic matrix, read in the bundled coordinate Hopf algebra of `GLₙ`. -/
noncomputable def genericMatrix :
    Matrix (Fin n) (Fin n) (coordinateHopfAlgebra R n) :=
  (localizedGenericMatrix R n).map (coordinateHopfAlgebraAlgEquiv R n)

/-- An entry of the bundled generic matrix is the corresponding bundled coordinate. -/
@[simp]
theorem genericMatrix_apply (i j : Fin n) :
    genericMatrix R n i j =
      coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (MvPolynomial.X (i, j))) := by
  rw [genericMatrix, Matrix.map_apply, localizedGenericMatrix_apply]

/-- The determinant of the bundled generic matrix is a unit. -/
theorem isUnit_det_genericMatrix : IsUnit (genericMatrix R n).det := by
  rw [genericMatrix, ← AlgEquiv.mapMatrix_apply, ← AlgEquiv.map_det]
  exact (isUnit_det_localizedGenericMatrix R n).map
    (coordinateHopfAlgebraAlgEquiv R n).toAlgHom

/-- An entry of the inverse bundled generic matrix is the bundled image of the corresponding
localized inverse entry. -/
theorem genericMatrix_inv_apply (i j : Fin n) :
    (genericMatrix R n)⁻¹ i j =
      coordinateHopfAlgebraAlgEquiv R n ((localizedGenericMatrix R n)⁻¹ i j) := by
  simpa only [genericMatrix, AlgEquiv.coe_toAlgHom, Matrix.map_apply] using
    (congrFun (congrFun (Matrix.map_nonsing_inv
      (coordinateHopfAlgebraAlgEquiv R n).toAlgHom (localizedGenericMatrix R n)) i) j).symm

/-- Algebra morphisms out of `O(GLₙ)` commute with inverting the generic matrix. -/
theorem map_inv_genericMatrix {T : Type*} [CommRing T] [Algebra R T]
    (φ : coordinateHopfAlgebra R n →ₐ[R] T) :
    ((genericMatrix R n)⁻¹).map φ = ((genericMatrix R n).map φ)⁻¹ := by
  simpa only [← Matrix.nonsing_inv_eq_ringInverse, AlgHom.mapMatrix_apply] using
    ((genericMatrix R n).isUnit_iff_isUnit_det.mpr
      (isUnit_det_genericMatrix R n)).map_ringInverse φ.mapMatrix

/-- Mathlib has no `CommHopfAlgCat.of_comul` lemma exposing the comultiplication stored by
`CommHopfAlgCat.of`. This bridge locally crosses the two definitional wrappers:
`coordinateHopfAlgebra` stores `(hopfAlgebra R n).toCoalgebra` on the raw coordinate ring, and
`coordinateHopfAlgebraAlgEquiv` is the identity algebra equivalence on that carrier. After those
reductions, transporting the stored comultiplication is `Algebra.TensorProduct.map_id`. -/
private theorem coordinateHopfAlgebra_comul_transport (x : CoordinateRing R n) :
    Coalgebra.comul (R := R) (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n x) =
      Algebra.TensorProduct.map (coordinateHopfAlgebraAlgEquiv R n).toAlgHom
          (coordinateHopfAlgebraAlgEquiv R n).toAlgHom
          ((hopfAlgebra R n).toCoalgebra.toCoalgebraStruct.comul x) := by
  change (hopfAlgebra R n).toCoalgebra.toCoalgebraStruct.comul x =
    Algebra.TensorProduct.map (AlgHom.id R (CoordinateRing R n))
      (AlgHom.id R (CoordinateRing R n))
      ((hopfAlgebra R n).toCoalgebra.toCoalgebraStruct.comul x)
  rw [Algebra.TensorProduct.map_id]
  rfl

private theorem coordinateHopfAlgebra_counit_transport (x : CoordinateRing R n) :
    Coalgebra.counit (R := R) (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n x) =
      (hopfAlgebra R n).toCoalgebra.toCoalgebraStruct.counit x := by
  rfl

/-- Mathlib has no lemma exposing the antipode stored by `CommHopfAlgCat.of`. This bridge locally
crosses the bundled carrier and its identity algebra equivalence, while selecting exactly the
module and Hopf-algebra dictionaries stored by `coordinateHopfAlgebra`. -/
private theorem coordinateHopfAlgebra_antipode_transport (x : CoordinateRing R n) :
    HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n x) =
      coordinateHopfAlgebraAlgEquiv R n
        (letI : Module R (CoordinateRing R n) :=
            (hopfAlgebra R n).toAlgebra.toModule;
          letI : HopfAlgebra R (CoordinateRing R n) := hopfAlgebra R n;
          HopfAlgebra.antipode R (A := CoordinateRing R n) x) := by
  rfl

/-- Comultiplication on the bundled coordinate Hopf algebra agrees with the explicit localized
comultiplication after transport through `coordinateHopfAlgebraAlgEquiv`. -/
@[simp low]
theorem coordinateHopfAlgebra_comul_apply (x : CoordinateRing R n) :
    Coalgebra.comul (R := R) (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n x) =
      Algebra.TensorProduct.map (coordinateHopfAlgebraAlgEquiv R n).toAlgHom
          (coordinateHopfAlgebraAlgEquiv R n).toAlgHom (comul R n x) := by
  rw [coordinateHopfAlgebra_comul_transport, eq_of_heq (hopfAlgebra_comul R n),
    AlgHom.toLinearMap_apply]

/-- The counit on the bundled coordinate Hopf algebra agrees with the explicit localized
counit after transport through `coordinateHopfAlgebraAlgEquiv`. -/
@[simp low]
theorem coordinateHopfAlgebra_counit_apply (x : CoordinateRing R n) :
    Coalgebra.counit (R := R) (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n x) = counit R n x := by
  rw [coordinateHopfAlgebra_counit_transport, eq_of_heq (hopfAlgebra_counit R n),
    AlgHom.toLinearMap_apply]

/-- The antipode on the bundled coordinate Hopf algebra agrees with inverse-matrix evaluation
after transport through `coordinateHopfAlgebraAlgEquiv`. -/
@[simp low]
theorem coordinateHopfAlgebra_antipode_apply (x : CoordinateRing R n) :
    HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n x) =
      coordinateHopfAlgebraAlgEquiv R n (antipode R n x) := by
  rw [coordinateHopfAlgebra_antipode_transport,
    eq_of_heq (hopfAlgebra_antipode R n), AlgHom.toLinearMap_apply]

/-- The bundled coordinate Hopf algebra retains the matrix-multiplication comultiplication on
localized generic entries. -/
@[simp]
theorem coordinateHopfAlgebra_comul_X (i j : Fin n) :
    Coalgebra.comul (R := R) (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n
          (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      (∑ k : Fin n,
        coordinateHopfAlgebraAlgEquiv R n
            (coordinateRingMap R n (MvPolynomial.X (i, k))) ⊗ₜ[R]
          coordinateHopfAlgebraAlgEquiv R n
            (coordinateRingMap R n (MvPolynomial.X (k, j))) :
        coordinateHopfAlgebra R n ⊗[R] coordinateHopfAlgebra R n) := by
  rw [coordinateHopfAlgebra_comul_apply, comul_X, map_sum]
  simp

/-- The bundled coordinate Hopf algebra retains the identity-matrix counit on localized generic
entries. -/
@[simp]
theorem coordinateHopfAlgebra_counit_X (i j : Fin n) :
    Coalgebra.counit (R := R) (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n
          (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      if i = j then 1 else 0 := by
  rw [coordinateHopfAlgebra_counit_apply]
  exact counit_X R n i j

/-- The bundled coordinate Hopf algebra sends a localized generic entry under the antipode to
the corresponding inverse-matrix entry. -/
@[simp]
theorem coordinateHopfAlgebra_antipode_X (i j : Fin n) :
    HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n)
        (coordinateHopfAlgebraAlgEquiv R n
          (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      coordinateHopfAlgebraAlgEquiv R n ((localizedGenericMatrix R n)⁻¹ i j) := by
  rw [coordinateHopfAlgebra_antipode_apply, antipode_X]

/-- The counit sends the bundled generic matrix to the identity matrix. -/
@[simp]
theorem map_counit_genericMatrix :
    (genericMatrix R n).map (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n)) = 1 := by
  ext i j
  rw [Matrix.map_apply, genericMatrix_apply, Bialgebra.counitAlgHom_apply,
    coordinateHopfAlgebra_counit_X, Matrix.one_apply]

/-- The comultiplication sends the bundled generic matrix to the product of its two tensor
inclusions: `Δ X = (X ⊗ 1)(1 ⊗ X)`. -/
@[simp]
theorem map_comul_genericMatrix :
    (genericMatrix R n).map (Bialgebra.comulAlgHom R (coordinateHopfAlgebra R n)) =
      (genericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (genericMatrix R n).map (Algebra.TensorProduct.includeRight (R := R)) := by
  ext i j
  rw [Matrix.map_apply, genericMatrix_apply, Bialgebra.comulAlgHom_apply,
    coordinateHopfAlgebra_comul_X, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, genericMatrix_apply, genericMatrix_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The antipode sends the bundled generic matrix to its bundled inverse. -/
@[simp]
theorem map_antipode_genericMatrix :
    (genericMatrix R n).map
        (HopfAlgebra.antipodeAlgHom (R := R) (A := coordinateHopfAlgebra R n)) =
      (genericMatrix R n)⁻¹ := by
  ext i j
  rw [Matrix.map_apply, genericMatrix_apply, HopfAlgebra.antipodeAlgHom_apply,
    coordinateHopfAlgebra_antipode_X, genericMatrix_inv_apply]

/-- Two algebra homomorphisms out of the bundled coordinate Hopf algebra of `GLₙ` are equal if
they agree on the localized generic entries. This is the bundled counterpart of
`algHom_ext_away`. -/
theorem coordinateHopfAlgebra_algHom_ext {T : Type*} [Semiring T] [Algebra R T]
    {f g : coordinateHopfAlgebra R n →ₐ[R] T}
    (h : ∀ i j, f (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      g (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (MvPolynomial.X (i, j))))) :
    f = g := by
  have hcomp : f.comp (coordinateHopfAlgebraAlgEquiv R n).toAlgHom =
      g.comp (coordinateHopfAlgebraAlgEquiv R n).toAlgHom := by
    apply algHom_ext_away R n
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using h i j
  exact (AlgHom.cancel_right (coordinateHopfAlgebraAlgEquiv R n).surjective).mp hcomp

/-- Algebra maps out of `O(GLₙ)` with the same value on the generic matrix are equal. -/
theorem coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix {T : Type*} [Semiring T]
    [Algebra R T] {f g : coordinateHopfAlgebra R n →ₐ[R] T}
    (h : (genericMatrix R n).map f = (genericMatrix R n).map g) : f = g :=
  coordinateHopfAlgebra_algHom_ext R n fun i j ↦ by
    simpa only [Matrix.map_apply, genericMatrix_apply] using congrFun₂ h i j

/-- Two bialgebra homomorphisms out of the bundled coordinate Hopf algebra of `GLₙ` are equal
if they agree on the localized generic entries. -/
theorem coordinateHopfAlgebra_bialgHom_ext {T : Type*} [Semiring T] [Algebra R T]
    [CoalgebraStruct R T]
    {f g : coordinateHopfAlgebra R n →ₐc[R] T}
    (h : ∀ i j, f (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      g (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (MvPolynomial.X (i, j))))) :
    f = g := by
  apply BialgHom.coe_toAlgHom_injective
  apply coordinateHopfAlgebra_algHom_ext R n
  exact h

/-- The localized generic entries and their images under the stored antipode generate the carrier
of the bundled general linear coordinate Hopf algebra. -/
theorem adjoin_coordinateHopfAlgebra_X_union_antipode_X :
    Algebra.adjoin R
        (Set.range (fun ij : Fin n × Fin n =>
          coordinateHopfAlgebraAlgEquiv R n
            (coordinateRingMap R n (MvPolynomial.X ij))) ∪
        Set.range (fun ij : Fin n × Fin n =>
          HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n)
            (coordinateHopfAlgebraAlgEquiv R n
              (coordinateRingMap R n (MvPolynomial.X ij))))) =
      ⊤ := by
  -- The bundled generators are the image of the raw ones: the stored antipode acts through the
  -- transport equivalence, so each range is the equivalence's image of the corresponding raw range.
  have himage :
      Set.range (fun ij : Fin n × Fin n =>
          coordinateHopfAlgebraAlgEquiv R n
            (coordinateRingMap R n (MvPolynomial.X ij))) ∪
        Set.range (fun ij : Fin n × Fin n =>
          HopfAlgebra.antipode R (A := coordinateHopfAlgebra R n)
            (coordinateHopfAlgebraAlgEquiv R n
              (coordinateRingMap R n (MvPolynomial.X ij)))) =
        (coordinateHopfAlgebraAlgEquiv R n).toAlgHom ''
          (Set.range (fun ij : Fin n × Fin n =>
            coordinateRingMap R n (MvPolynomial.X ij)) ∪
          Set.range (fun ij : Fin n × Fin n =>
            antipode R n (coordinateRingMap R n (MvPolynomial.X ij)))) := by
    simp only [Set.image_union, ← Set.range_comp, Function.comp_def, AlgEquiv.coe_toAlgHom,
      coordinateHopfAlgebra_antipode_apply]
  rw [himage, Algebra.adjoin_image_eq_range _ (adjoin_X_union_antipode_X R n),
    AlgHom.range_eq_top]
  exact (coordinateHopfAlgebraAlgEquiv R n).surjective

/-- `O(GL₀)` is the base ring: the generic matrix of `GL₀` is empty, so the algebra map from the
scalars is surjective. -/
theorem algebraMap_coordinateHopfAlgebra_zero_surjective :
    Function.Surjective (algebraMap R (coordinateHopfAlgebra R 0)) := fun f ↦ by
  have hf : f ∈ (⊤ : Subalgebra R (coordinateHopfAlgebra R 0)) := Algebra.mem_top
  rwa [← adjoin_coordinateHopfAlgebra_X_union_antipode_X R 0, Set.range_eq_empty,
    Set.range_eq_empty, Set.union_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hf

/-- Under a surjective algebra morphism `q` out of `O(GLₙ)`, the images of the generic entries
generate the target as soon as the entries of the inverse of the image matrix lie in the
subalgebra they generate. -/
theorem adjoin_range_map_genericMatrix {T : Type*} [CommRing T] [Algebra R T]
    {q : coordinateHopfAlgebra R n →ₐ[R] T} (hq : Function.Surjective q)
    (hinv : ∀ i j, ((genericMatrix R n).map q)⁻¹ i j ∈
      Algebra.adjoin R (Set.range fun ij : Fin n × Fin n ↦ (genericMatrix R n).map q ij.1 ij.2)) :
    Algebra.adjoin R (Set.range fun ij : Fin n × Fin n ↦ (genericMatrix R n).map q ij.1 ij.2) =
      ⊤ := by
  -- The images of the generators of `O(GLₙ)` are the entries of the image matrix and of its
  -- inverse.
  have himage :=
    Algebra.adjoin_image_eq_range q (adjoin_coordinateHopfAlgebra_X_union_antipode_X R n)
  rw [(AlgHom.range_eq_top q).mpr hq, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    at himage
  rw [eq_top_iff, ← himage, Algebra.adjoin_le_iff]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact Algebra.subset_adjoin ⟨(i, j), by
      beta_reduce
      rw [Function.comp_apply, Matrix.map_apply, genericMatrix_apply]⟩
  · rw [Function.comp_apply, ← HopfAlgebra.antipodeAlgHom_apply, ← genericMatrix_apply,
      ← Matrix.map_apply (f := HopfAlgebra.antipodeAlgHom R _), map_antipode_genericMatrix,
      ← Matrix.map_apply (f := q), map_inv_genericMatrix]
    exact hinv i j

/-- The general linear coordinate Hopf algebra bundled with its finite-type algebra property. -/
noncomputable def finiteTypeCoordinateHopfAlgebra : FiniteTypeCommHopfAlgCat R :=
  ⟨coordinateHopfAlgebra R n,
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType R (CoordinateRing R n))
      (coordinateHopfAlgebraAlgEquiv R n)⟩

/-- The underlying commutative Hopf algebra of `finiteTypeCoordinateHopfAlgebra` is
`coordinateHopfAlgebra`. -/
@[simp]
theorem finiteTypeCoordinateHopfAlgebra_obj :
    (finiteTypeCoordinateHopfAlgebra R n).obj = coordinateHopfAlgebra R n :=
  (rfl)

/-- The coordinate Hopf algebra of `GL_n` carries the finite-type instance recorded by its
bundled finite-type coordinate algebra. -/
instance instAlgebraFiniteTypeCoordinateHopfAlgebra :
    Algebra.FiniteType R (coordinateHopfAlgebra R n) := by
  rw [← finiteTypeCoordinateHopfAlgebra_obj R n]
  exact (finiteTypeCommHopfAlgProperty_iff _).mp
    (finiteTypeCoordinateHopfAlgebra R n).property

/-- The finite-type object is `coordinateHopfAlgebra R n`, bundled by
`FiniteTypeCommHopfAlgCat.of`. -/
theorem finiteTypeCoordinateHopfAlgebra_eq_of :
    finiteTypeCoordinateHopfAlgebra R n =
      FiniteTypeCommHopfAlgCat.of R (coordinateHopfAlgebra R n) :=
  CategoryTheory.ObjectProperty.FullSubcategory.ext (finiteTypeCoordinateHopfAlgebra_obj R n)

end GeneralLinear

end TauCeti
