/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.ScalarPoint
import TauCeti.Algebra.Coalgebra.Subcomodule.Finrank
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# The standard representation of the special linear group

The standard representation of `SL_n` is obtained by restricting the standard representation of
`GL_n` along the determinant-one closed immersion. In coordinate algebras, this is corestriction
of the standard `O(GL_n)`-comodule along the quotient map

```text
O(GL_n) ⟶ O(SL_n).
```

This representation is faithful in every rank. Over a field it is simple in every positive rank.
For `n ≥ 2`, the special linear group acts transitively on nonzero column vectors, so a nonzero
invariant subspace contains every nonzero vector; rank one follows from one-dimensional submodule
theory.

## Main declarations

* `TauCeti.SpecialLinear.standardComodule`: the standard `O(SL_n)`-comodule on `R^n`.
* `TauCeti.SpecialLinear.coefficientMatrix_basisFun`: its coefficient matrix is the generic
  matrix of `SL_n`; `map_antipode_coefficientMatrix` identifies its antipode with the adjugate,
  and `antipode_coefficientMatrix_zero_zero` and its siblings spell this out for `SL₂`.
* `TauCeti.SpecialLinear.det_coefficientMatrix_basisFun`: the coefficient matrix has determinant
  one; `coefficientMatrix_mul_sub_mul_eq_one` is the equation `a d - b c = 1` for `SL₂`.
* `TauCeti.SpecialLinear.matrixCoefficientSubalgebra_standard`: the matrix coefficients of the
  standard representation generate `O(SL_n)`.
* `TauCeti.SpecialLinear.ofConv_coefficientMatrix`: a point evaluates the coefficient matrix to
  its matrix.
* `TauCeti.SpecialLinear.endOfPoint_eq_smul_id`: a point with scalar matrix acts by this scalar.
* `TauCeti.SpecialLinear.isFaithful_standardComodule`: the standard representation is faithful.
* `TauCeti.SpecialLinear.mulVec_mem`: a standard subcomodule is stable under every determinant-one
  matrix.
* `TauCeti.SpecialLinear.instIsSimpleOrderSubcomodule`: over a field, the standard comodule is
  simple in every positive rank.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.

The construction and the invariant-subspace argument extend
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule`, with the determinant correction
supplied by `TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero`.

Faithfulness and simplicity are the representation-theoretic inputs for proving that `SL_n` is
reductive.
-/

public section

open Module WithConv
open scoped Matrix TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The standard right comodule of the special linear coordinate Hopf algebra, obtained by
corestricting the standard `GL_n`-comodule along the determinant-one quotient map. -/
@[instance_reducible]
noncomputable def standardComodule :
    Comodule R (coordinateHopfAlgebra R n) (Fin n → R) :=
  let _ := GeneralLinear.standardComodule R n
  Comodule.Corestrict (coordinateMap R n).hom.toCoalgHom

attribute [local instance] GeneralLinear.standardComodule standardComodule

/-- The standard `SL_n` coaction is the standard `GL_n` coaction followed by the quotient map on
the coordinate factor. -/
@[simp]
theorem standardComodule_coact :
    let _ := GeneralLinear.standardComodule R n
    Comodule.corestrictCoact
        (R := R) (C := GeneralLinear.coordinateHopfAlgebra R n)
        (D := coordinateHopfAlgebra R n) (M := Fin n → R)
        (Bialgebra.Quotient.mkBialgHom (R := R)
          (definingHopfIdeal R n).toIdeal).toCoalgHom =
      TensorProduct.map LinearMap.id
          (Bialgebra.Quotient.mkBialgHom (R := R)
            (definingHopfIdeal R n).toIdeal).toLinearMap ∘ₗ
        GeneralLinear.standardCoact R n := by
  apply LinearMap.ext
  intro v
  rw [Comodule.corestrictCoact_apply, LinearMap.comp_apply,
    GeneralLinear.standardComodule_coact]

/-- The coefficient matrix of the standard comodule of `SL_n` is the image of the generic matrix
of `GL_n` in `O(SL_n)`. -/
theorem coefficientMatrix_basisFun :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) =
      (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom := by
  rw [standardComodule, Comodule.coefficientMatrix_corestrict,
    GeneralLinear.coefficientMatrix_basisFun]
  ext i j
  simp

-- `@[simp]` would fail `simpNF`: the left-hand side already simplifies via
-- `Comodule.matrixCoefficientSubalgebra_corestrict`.
/-- The matrix coefficients of the standard representation of `SL_n` generate the coordinate
algebra, over every commutative ring. -/
theorem matrixCoefficientSubalgebra_standard :
    Comodule.matrixCoefficientSubalgebra (R := R) (C := coordinateHopfAlgebra R n)
      (M := Fin n → R) = ⊤ := by
  have h (i j : Fin n) : (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom i j ∈
      Comodule.matrixCoefficientSubalgebra (R := R) (C := coordinateHopfAlgebra R n)
        (M := Fin n → R) := by
    rw [← coefficientMatrix_basisFun, Comodule.coefficientMatrix_apply]
    exact Comodule.matrixCoefficient_mem_subalgebra _ _
  rw [eq_top_iff, ← adjoin_range_map_genericMatrix R n, Algebra.adjoin_le_iff]
  rintro _ ⟨ij, rfl⟩
  exact h ij.1 ij.2

/-- The coefficient matrix of the standard comodule of `SL_n` has determinant one. -/
theorem det_coefficientMatrix_basisFun :
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))).det =
      1 := by
  rw [coefficientMatrix_basisFun, det_map_genericMatrix_coordinateMap]

/-- The determinant equation `a d - b c = 1` for the coordinates `[[a, b], [c, d]]` of `SL₂`. -/
theorem coefficientMatrix_mul_sub_mul_eq_one :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 0 0 *
        Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 1 1 -
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 0 1 *
        Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 1 0 =
      1 := by
  rw [← Matrix.det_fin_two, det_coefficientMatrix_basisFun]

/-- In `O(SL_n)` the antipode of the coefficient matrix of the standard comodule is its adjugate:
the inverse of a determinant-one matrix. -/
theorem map_antipode_coefficientMatrix :
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))).map
        (HopfAlgebra.antipode R) =
      (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n)
        (Pi.basisFun R (Fin n))).adjugate := by
  rw [← Matrix.inv_eq_left_inv (Comodule.map_antipode_mul_coefficientMatrix _), Matrix.inv_def,
    det_coefficientMatrix_basisFun, Ring.inverse_one, one_smul]

/-- In `O(SL₂)` the antipode sends the coordinate `a` of `[[a, b], [c, d]]` to `d`. -/
theorem antipode_coefficientMatrix_zero_zero :
    HopfAlgebra.antipode R
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 0 0) =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 1 1 := by
  simpa [Matrix.adjugate_fin_two] using
    congrFun (congrFun (map_antipode_coefficientMatrix R 2) 0) 0

/-- In `O(SL₂)` the antipode sends the coordinate `b` of `[[a, b], [c, d]]` to `-b`. -/
theorem antipode_coefficientMatrix_zero_one :
    HopfAlgebra.antipode R
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 0 1) =
      -Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 0 1 := by
  simpa [Matrix.adjugate_fin_two] using
    congrFun (congrFun (map_antipode_coefficientMatrix R 2) 0) 1

/-- In `O(SL₂)` the antipode sends the coordinate `c` of `[[a, b], [c, d]]` to `-c`. -/
theorem antipode_coefficientMatrix_one_zero :
    HopfAlgebra.antipode R
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 1 0) =
      -Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 1 0 := by
  simpa [Matrix.adjugate_fin_two] using
    congrFun (congrFun (map_antipode_coefficientMatrix R 2) 1) 0

/-- In `O(SL₂)` the antipode sends the coordinate `d` of `[[a, b], [c, d]]` to `a`. -/
theorem antipode_coefficientMatrix_one_one :
    HopfAlgebra.antipode R
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 1 1) =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) 0 0 := by
  simpa [Matrix.adjugate_fin_two] using
    congrFun (congrFun (map_antipode_coefficientMatrix R 2) 1) 1

/-- **The standard comodule of `SL_n` is faithful.** -/
theorem isFaithful_standardComodule :
    Comodule.IsFaithful (k := R) (H := coordinateHopfAlgebra R n) (V := Fin n → R) := by
  exact Comodule.isFaithful_corestrict_of_surjective (coordinateMap R n).hom
    (CommHopfAlgCat.mkQuotient_surjective
      (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n))
    (GeneralLinear.isFaithful_standardComodule R n)

section PointAction

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Under the canonical scalar-extension identification `A ⊗[R] R^n ≃ A^n`, a point of
`SL_n` acts on the standard comodule by multiplication with its determinant-one matrix. -/
theorem piScalarRight_comp_endOfPoint
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    (TensorProduct.piScalarRight R A A (Fin n)).toLinearMap.comp
        (Comodule.endOfPoint (Fin n → R) g.ofConv) =
      (Matrix.GeneralLinearGroup.toLin
          (Matrix.SpecialLinearGroup.toGL
            ((pointsMulEquiv (R := R) (A := A) n) g)) :
          (Fin n → A) →ₗ[A] Fin n → A).comp
        (TensorProduct.piScalarRight R A A (Fin n)).toLinearMap := by
  rw [Comodule.endOfPoint_corestrict]
  have hpoint :
      g.ofConv.comp ((coordinateMap R n).hom :
        GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n) =
        (CommHopfAlgCat.quotientPointsHom
          (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n)
          (CommAlgCat.of R A) g).ofConv := by
    rw [CommHopfAlgCat.quotientPointsHom_apply]
  rw [hpoint]
  let q := CommHopfAlgCat.quotientPointsHom
    (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n)
    (CommAlgCat.of R A) g
  have hmatrix : GeneralLinear.pointToGeneralLinear n q =
      Matrix.SpecialLinearGroup.toGL ((pointsMulEquiv (R := R) (A := A) n) g) := by
    rw [← GeneralLinear.pointsMulEquiv_apply, pointsMulEquiv_toGL]
  rw [← hmatrix]
  exact GeneralLinear.piScalarRight_comp_endOfPoint R n q

variable {R n} in
/-- A point of `SL_n` whose matrix is the scalar matrix `c` acts on the standard comodule by `c`. -/
theorem endOfPoint_eq_smul_id {g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} {c : A}
    (hg : (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) =
      Matrix.scalar (Fin n) c) :
    Comodule.endOfPoint (Fin n → R) g.ofConv = c • LinearMap.id := by
  -- The standard comodule is corestricted from `GL_n`, so `g` acts as its image in `GL_n`.
  rw [Comodule.endOfPoint_corestrict]
  refine GeneralLinear.endOfPoint_eq_smul_id
    (g := toConv (g.ofConv.comp ((coordinateMap R n).hom :
      GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n))) ?_
  rw [← GeneralLinear.pointsMulEquiv_apply, ← toGL_pointsMulEquiv,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hg]

variable {R n} in
/-- A point of `SL_n` takes the coefficient matrix of the standard comodule to its matrix. -/
theorem ofConv_coefficientMatrix (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A))
    (i j : Fin n) :
    g.ofConv (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n)
        (Pi.basisFun R (Fin n)) i j) =
      (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) i j := by
  rw [← Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ← pointsMulEquiv_toGL,
    coefficientMatrix_basisFun, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply, CommHopfAlgCat.quotientPointsHom_apply_apply]
  simp

end PointAction

-- `@[simp]` would fail `simpNF`: the left-hand side already simplifies via
-- `basePointsRepresentation_corestrict` and the general-linear action formula.
/-- A base-valued point acts on the standard special-linear comodule by its matrix. -/
theorem basePointsRepresentation_eq_mulVec
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (v : Fin n → R) :
    Comodule.basePointsRepresentation (R := R) (H := coordinateHopfAlgebra R n)
        (Fin n → R) g v =
      ((pointsMulEquiv (R := R) (A := R) n g : Matrix (Fin n) (Fin n) R) *ᵥ v) := by
  rw [Comodule.basePointsRepresentation_corestrict (coordinateMap R n).hom g,
    GeneralLinear.basePointsRepresentation_eq_mulVec]
  have hg : BialgHom.mapDomain (coordinateMap R n).hom g =
      CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R n)
        (definingHopfIdeal R n) (CommAlgCat.of R R) g := by
    rw [BialgHom.mapDomain_apply, CommHopfAlgCat.quotientPointsHom_apply]
  rw [hg, ← GeneralLinear.pointsMulEquiv_apply, pointsMulEquiv_toGL]
  rfl

/-- A scalar point in the standard representation of `SL_n` has scalar an `n`th root of unity. -/
theorem scalar_pow_eq_one_of_basePointsRepresentation_eq_smul {R : Type u} [CommRing R] {n : ℕ}
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (c : R)
    (hc : Comodule.basePointsRepresentation (R := R) (H := coordinateHopfAlgebra R n)
      (Fin n → R) g = c • (1 : Module.End R (Fin n → R))) : c ^ n = 1 := by
  have hm : (pointsMulEquiv (R := R) (A := R) n g : Matrix (Fin n) (Fin n) R) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun hc v
    rw [basePointsRepresentation_eq_mulVec] at hv
    change _ *ᵥ v = (c • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ v
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact hv
  have hd := Matrix.SpecialLinearGroup.det_coe (pointsMulEquiv (R := R) (A := R) n g)
  rw [hm, Matrix.det_smul] at hd
  simpa using hd

/-- **A subcomodule of the standard comodule of `SL_n` is stable under every determinant-one
matrix.** -/
theorem mulVec_mem (N : Subcomodule R (coordinateHopfAlgebra R n) (Fin n → R))
    (g : Matrix.SpecialLinearGroup (Fin n) R) {w : Fin n → R} (hw : w ∈ N) :
    (g : Matrix (Fin n) (Fin n) R) *ᵥ w ∈ N := by
  let q := (pointsMulEquiv (R := R) (A := R) n).symm g
  have h := Comodule.basePointsRepresentation_mem N q hw
  rw [Comodule.basePointsRepresentation_corestrict (coordinateMap R n).hom q,
    GeneralLinear.basePointsRepresentation_eq_mulVec] at h
  have hpoint :
      BialgHom.mapDomain (coordinateMap R n).hom q =
        CommHopfAlgCat.quotientPointsHom
          (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n)
          (CommAlgCat.of R R) q := by
    rw [BialgHom.mapDomain_apply, CommHopfAlgCat.quotientPointsHom_apply]
  rw [hpoint, ← GeneralLinear.pointsMulEquiv_apply, pointsMulEquiv_toGL,
    MulEquiv.apply_symm_apply] at h
  exact h

section Simple

variable (k : Type u) [Field k] (m : ℕ) [NeZero m]

/-- **The standard comodule of `SL_m` over a field is simple** for `m ≠ 0`: its only
subcomodules are the zero comodule and the whole column space. -/
instance instIsSimpleOrderSubcomodule :
    IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k m) (Fin m → k)) := by
  by_cases hm : m = 1
  · have hfin : Module.finrank k (Fin m → k) = 1 := by
      rw [Module.finrank_pi k, Fintype.card_fin, hm]
    exact Subcomodule.isSimpleOrder_of_finrank_eq_one hfin
  · refine Subcomodule.isSimpleOrder_of_transitive
      (Pi.single (0 : Fin m) (1 : k) : Fin m → k) ?_
      (fun (g : Matrix.SpecialLinearGroup (Fin m) k) w ↦
        (g : Matrix (Fin m) (Fin m) k) *ᵥ w) ?_ ?_
    · intro h
      simpa using congrFun h (0 : Fin m)
    · intro v w hv hw
      obtain ⟨g, hg⟩ := TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero
        (by rwa [Fintype.card_fin]) hw hv
      exact ⟨g, by rwa [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] at hg⟩
    · exact fun N g _ hw ↦ mulVec_mem k m N g hw

end Simple

end TauCeti.SpecialLinear
