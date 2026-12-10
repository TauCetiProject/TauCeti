/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import Mathlib.LinearAlgebra.Transvection.Basic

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
* `TauCeti.SpecialLinear.ofConv_coefficientMatrix`: a point evaluates the coefficient matrix to
  its matrix, and `ofConv_matrixCoefficient_single` evaluates a matrix coefficient at a standard
  basis vector to a functional applied to a column.
* `TauCeti.SpecialLinear.isFaithful_standardComodule`: the standard representation is faithful.
* `TauCeti.SpecialLinear.mulVec_mem`: a standard subcomodule is stable under every determinant-one
  matrix.
* `TauCeti.SpecialLinear.exists_specialLinearGroup_mulVec`: over a field, in rank at least two,
  determinant-one matrices act transitively on nonzero vectors.
* `TauCeti.SpecialLinear.instIsSimpleOrderSubcomodule`: over a field, the standard comodule is
  simple in every positive rank.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.

The construction and the invariant-subspace argument extend
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule`; the determinant-correction step
is new here.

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

/-- The coefficient matrix of the standard comodule of `SL_n` has determinant one. -/
theorem det_coefficientMatrix_basisFun :
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))).det =
      1 := by
  rw [coefficientMatrix_basisFun, det_map_genericMatrix_coordinateMap]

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

variable {R n} in
/-- A point of `SL_n` evaluates the matrix coefficient of a functional `φ` at the standard basis
vector `eⱼ` to `φ` applied to the `j`-th column of its matrix. -/
theorem ofConv_matrixCoefficient_single (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A))
    (φ : Module.Dual R (Fin n → R)) (j : Fin n) :
    g.ofConv (Comodule.matrixCoefficient (C := coordinateHopfAlgebra R n) φ (Pi.single j 1)) =
      ∑ i, algebraMap R A (φ (Pi.single i 1)) *
        (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) i j := by
  -- Expand `φ` in the coordinate functionals, whose matrix coefficients are the generic matrix.
  conv_lhs => rw [← (Pi.basisFun R (Fin n)).sum_dual_apply_smul_coord φ]
  rw [← Comodule.matrixCoefficientBilinear_apply_apply, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, Comodule.matrixCoefficientBilinear_apply_apply,
    map_smul, Algebra.smul_def, ← Pi.basisFun_apply R (Fin n) j,
    ← Comodule.coefficientMatrix_apply, ofConv_coefficientMatrix, Pi.basisFun_apply]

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

omit [NeZero m] in
/-- For `m ≥ 2`, every nonzero vector of `k^m` is the image of every other one under a
determinant-one matrix. -/
theorem exists_specialLinearGroup_mulVec {v w : Fin m → k} (hm : 2 ≤ m)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin m) k,
      (g : Matrix (Fin m) (Fin m) k) *ᵥ w = v := by
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero hw hv
  let φ : (Fin m → k) ≃ₗ[k] (Fin m → k) := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have hφw : φ w = v := by
    simpa [φ, Units.smul_def, ← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.coe_toLin]
      using hg
  -- A second direction modulo `k · v` gives a rank-one correction that fixes `v` and has
  -- determinant inverse to that of `φ`.
  obtain ⟨f', z, hf'z, hf'ker⟩ :=
    Submodule.exists_dual_apply_eq_one_of_ne_top
      (span_lt_top_of_card_lt_finrank (R := k) (s := {v}) (by
        simp only [Set.toFinset_singleton, Finset.card_singleton, Module.finrank_pi,
          Fintype.card_fin]
        omega)).ne
  have hf'v : f' v = 0 := hf'ker (Submodule.mem_span_singleton_self v)
  let d := LinearEquiv.det φ
  let z' : Fin m → k := ((↑d⁻¹ : k) - 1) • z
  have hf'z' : f' z' = (↑d⁻¹ : k) - 1 := by
    simp [z', hf'z]
  have hunit : IsUnit (1 + f' z') := by
    rw [hf'z']
    have heq : 1 + ((↑d⁻¹ : k) - 1) = (↑d⁻¹ : k) := by ring
    rw [heq]
    exact Units.isUnit _
  let ψ : (Fin m → k) ≃ₗ[k] (Fin m → k) := LinearEquiv.dilatransvection hunit
  have hψv : ψ v = v := by
    rw [LinearEquiv.dilatransvection.apply]
    simp [hf'v]
  have hψdet : LinearEquiv.det ψ = d⁻¹ := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    rw [LinearEquiv.dilatransvection.coe_toLinearMap, LinearMap.transvection.det, hf'z']
    simp
  let θ := ψ * φ
  have hθdet : LinearEquiv.det θ = 1 := by
    simp [θ, hψdet, d]
  have hθw : θ w = v := by
    simp [θ, hφw, hψv]
  -- Read the corrected equivalence as a determinant-one matrix.
  refine ⟨⟨LinearMap.toMatrix' (θ : (Fin m → k) →ₗ[k] Fin m → k), ?_⟩, ?_⟩
  · rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det, hθdet]
    rfl
  · rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    exact hθw

/-- **The standard comodule of `SL_m` over a field is simple** for `m ≠ 0`: its only
subcomodules are the zero comodule and the whole column space. -/
instance instIsSimpleOrderSubcomodule :
    IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k m) (Fin m → k)) := by
  by_cases hm : m = 1
  · have hfin : Module.finrank k (Fin m → k) = 1 := by
      rw [Module.finrank_pi k, Fintype.card_fin, hm]
    let hsimple : IsSimpleOrder (Submodule k (Fin m → k)) :=
      is_simple_module_of_finrank_eq_one hfin
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top := ?_ }
    · refine ⟨⊥, ⊤, fun h ↦ ?_⟩
      have hone : (Pi.single (0 : Fin m) (1 : k) : Fin m → k) ∈
          (⊥ : Subcomodule k (coordinateHopfAlgebra k m) (Fin m → k)) :=
        h ▸ Subcomodule.mem_top _
      rw [Subcomodule.mem_bot] at hone
      simpa using congrFun hone (0 : Fin m)
    · intro N
      rcases hsimple.eq_bot_or_eq_top N.toSubmodule with hN | hN
      · left
        exact Subcomodule.ext fun x ↦ by
          have hx : x ∈ N.toSubmodule ↔ x ∈ (⊥ : Submodule k (Fin m → k)) :=
            SetLike.ext_iff.mp hN x
          exact hx
      · right
        exact Subcomodule.ext fun x ↦ by
          have hx : x ∈ N.toSubmodule ↔ x ∈ (⊤ : Submodule k (Fin m → k)) :=
            SetLike.ext_iff.mp hN x
          exact hx
  · have hm2 : 2 ≤ m := by
      have hm0 : m ≠ 0 := NeZero.ne m
      omega
    refine Subcomodule.isSimpleOrder_of_transitive
      (Pi.single (0 : Fin m) (1 : k) : Fin m → k) ?_
      (fun (g : Matrix.SpecialLinearGroup (Fin m) k) w ↦
        (g : Matrix (Fin m) (Fin m) k) *ᵥ w) ?_ ?_
    · intro h
      simpa using congrFun h (0 : Fin m)
    · exact fun hv hw ↦ exists_specialLinearGroup_mulVec k m hm2 hv hw
    · exact fun N g _ hw ↦ mulVec_mem k m N g hw

end Simple

end TauCeti.SpecialLinear
