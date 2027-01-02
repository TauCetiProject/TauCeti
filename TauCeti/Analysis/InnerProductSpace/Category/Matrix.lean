/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.Category.QSystem.Normalization
public import TauCeti.Analysis.InnerProductSpace.Category.MonObj
public import TauCeti.CategoryTheory.Dagger.QSystem.Standard

/-!
# Matrix algebras as Q-systems in finite-dimensional Hilbert spaces

Let `n` be a finite type with `N` elements. The matrix algebra `M_n(𝕜)`, with the inner product
`⟪a, b⟫ = N⁻¹ Tr(a* b)` and the usual product and unit, is a dagger Frobenius object of
`TauCeti.FDHilbertCat 𝕜`. Its multiplication `m` satisfies `m m† = N ^ 2` and, for nonempty `n`, its
unit `i` satisfies `i†i = 1`. For `N = 0` the algebra is zero. From here on let `n` be nonempty.
Over `ℂ` the number `N ^ 2` is the intrinsic dimension of `M_n(ℂ)`, so this is the unit-isometric
normalization. Multiplying `i` by `N` and `m` by `N⁻¹` gives a Q-system: `m m† = 1` and
`i†i = N ^ 2`, with the same pairing `i†m`.

These facts are deduced from the dagger Frobenius object `X ⊗ X*` of the standard duality of
`X = 𝕜ⁿ`, with multiplication `1 ⊗ ev ⊗ 1` and unit `coev`: the map `v ⊗ φ ↦ √N • v φ` is a unitary
isomorphism of monoid objects from `X ⊗ X*`, rescaled by `(√N)⁻¹`, to `M_n(𝕜)`.

## Main declarations

* `TauCeti.FDHilbertCat.matrix`, `TauCeti.FDHilbertCat.ofMatrix`: the Hilbert space `M_n(𝕜)`, with
  inner product `TauCeti.FDHilbertCat.inner_ofMatrix`.
* `TauCeti.FDHilbertCat.matrixMonObj`: the matrix algebra as a monoid object.
* `TauCeti.FDHilbertCat.rescaledTensorDual`: the dagger Frobenius object `X ⊗ X*`, rescaled by
  `(√N)⁻¹`.
* `TauCeti.FDHilbertCat.tensorDualIsoMatrix`: the unitary isomorphism `X ⊗ X* ≅ M_n(𝕜)`, which is a
  morphism of monoid objects from `TauCeti.FDHilbertCat.rescaledTensorDual` by
  `TauCeti.FDHilbertCat.isQSystemEquiv_rescaledTensorDual_tensorDualIsoMatrix_hom`.
* `TauCeti.FDHilbertCat.matrix_one_comp_dagger_one`,
  `TauCeti.FDHilbertCat.matrix_dagger_mul_comp_mul`: `i†i = 1` and `m m† = N ^ 2`.
* `TauCeti.FDHilbertCat.matrixQSystem`: the Q-system `M_n(𝕜)`, bundled, with multiplication
  `Matrix.matrixQSystem_mul_hom_tmul` and unit
  `TauCeti.FDHilbertCat.matrixQSystem_one_hom_apply_one`.
* `TauCeti.FDHilbertCat.euclideanEvaluation`: the evaluation of the duality of `𝕜ⁿ`.
* `TauCeti.FDHilbertCat.normalizedEuclideanPairing`: the duality of `𝕜ⁿ`, rescaled by `√N`, with
  `ev ev† = 1` by
  `TauCeti.FDHilbertCat.normalizedEuclideanPairing_dagger_evaluation_comp_evaluation`, so that
  `𝕜ⁿ ⊗ (𝕜ⁿ)*` is a Q-system.
* `TauCeti.FDHilbertCat.isQSystemEquiv_tensorDualIsoMatrix_inv`: the splitting of `matrixQSystem`
  by the normalized duality.
* `TauCeti.FDHilbertCat.isQSystem_rescale_matrix`: the rescaled matrix algebra is a Q-system, with
  `TauCeti.FDHilbertCat.matrix_rescale_one_comp_dagger_rescale_one` and
  `TauCeti.FDHilbertCat.matrix_rescale_mul_comp_dagger_rescale_one`.
* `TauCeti.FDHilbertCat.isUnitIsometricQSystem_matrix`,
  `TauCeti.FDHilbertCat.isStandardQSystem_rescale_matrix`: the two normalizations over `ℂ`.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1, the example after Definition 3.2, for the dagger
  Frobenius object of a standard pairing.
* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Example 3.9 and Theorem 3.36, for the splitting of a Q-system
  as the tensor product of an object with its dual.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module InnerProductSpace
open scoped MonObj Matrix

universe u

namespace TauCeti.FDHilbertCat

variable (𝕜 : Type u) [RCLike 𝕜] (n : Type u) [Fintype n] [DecidableEq n]

/-! ### The Hilbert space of matrices -/

open scoped ComplexOrder in
/-- The scalar matrix `N⁻¹`, for `N` the size of the matrices, is positive definite. -/
private theorem posDef_inv_card_smul_one :
    ((Fintype.card n : 𝕜)⁻¹ • (1 : Matrix n n 𝕜)).PosDef := by
  obtain _ | _ := isEmpty_or_nonempty n
  · have h : (Fintype.card n : 𝕜)⁻¹ • (1 : Matrix n n 𝕜) = 1 := Matrix.ext fun i ↦ isEmptyElim i
    rw [h]
    exact Matrix.PosDef.one
  · exact Matrix.PosDef.one.smul (by simp [Fintype.card_pos])

open scoped ComplexOrder in
/-- The space of `n × n` matrices with the inner product `⟪a, b⟫ = N⁻¹ Tr(a* b)`, for `N` the number
of elements of `n`, as an object of `FDHilbertCat 𝕜`. Matrices are regarded as vectors of this
space through `TauCeti.FDHilbertCat.ofMatrix`. -/
def matrix : FDHilbertCat.{u, u} 𝕜 :=
  letI := Matrix.toMatrixNormedAddCommGroup n _ (posDef_inv_card_smul_one 𝕜 n)
  letI := Matrix.toMatrixInnerProductSpace n _ (posDef_inv_card_smul_one 𝕜 n).posSemidef
  haveI : FiniteDimensional 𝕜 (Matrix n n 𝕜) := Module.Finite.matrix
  of 𝕜 (Matrix n n 𝕜)

variable {𝕜 n}

/-- The identification of matrices with the vectors of `matrix 𝕜 n`. -/
def ofMatrix : Matrix n n 𝕜 ≃ₗ[𝕜] matrix 𝕜 n :=
  { Equiv.refl (Matrix n n 𝕜) with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- The inner product of `matrix 𝕜 n` is `⟪a, b⟫ = N⁻¹ Tr(a* b)`. -/
@[simp] theorem inner_ofMatrix (a b : Matrix n n 𝕜) :
    ⟪(ofMatrix a : matrix 𝕜 n), ofMatrix b⟫_𝕜 = (Fintype.card n : 𝕜)⁻¹ * (aᴴ * b).trace := by
  have h : ⟪(ofMatrix a : matrix 𝕜 n), ofMatrix b⟫_𝕜 =
      (b * ((Fintype.card n : 𝕜)⁻¹ • (1 : Matrix n n 𝕜)) * aᴴ).trace :=
    -- By definition: Mathlib has no lemma for the inner product of `toMatrixInnerProductSpace`.
    rfl
  rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm]

variable (𝕜 n) in
/-- The space of `n × n` matrices has dimension `N ^ 2`. -/
@[simp] theorem finrank_matrix : finrank 𝕜 (matrix 𝕜 n) = Fintype.card n ^ 2 := by
  rw [← (ofMatrix (𝕜 := 𝕜) (n := n)).finrank_eq, Module.finrank_matrix, finrank_self, mul_one, sq]

/-! ### The monoid object -/

/-- The matrix algebra as a monoid object of `FDHilbertCat 𝕜`: the multiplication sends `a ⊗ b` to
`a * b`, and the unit sends `1` to the identity matrix. -/
instance matrixMonObj : MonObj (matrix 𝕜 n) :=
  monObjOfBilin
    ((LinearMap.mul 𝕜 (Matrix n n 𝕜)).compl₁₂ ofMatrix.symm.toLinearMap ofMatrix.symm.toLinearMap
      |>.compr₂ ofMatrix.toLinearMap)
    (ofMatrix 1) (by simp) (by simp) (by simp [mul_assoc])

/-- The multiplication of the monoid object `matrix 𝕜 n` is the product of matrices. -/
-- Not a simp lemma: `simp` proves it by unfolding `matrixMonObj`.
theorem matrix_mul_hom_tmul (a b : Matrix n n 𝕜) :
    (μ[matrix 𝕜 n].hom : matrix 𝕜 n ⊗[𝕜] matrix 𝕜 n →L[𝕜] matrix 𝕜 n)
      (ofMatrix a ⊗ₜ ofMatrix b) = ofMatrix (a * b) := by
  refine (monObjOfBilin_mul_hom_tmul _ _ _ _ _ _ _).trans ?_
  simp

/-- The unit of the monoid object `matrix 𝕜 n` is the identity matrix. -/
-- Not a simp lemma: `simp` proves it by unfolding `matrixMonObj`.
theorem matrix_one_hom_apply_one :
    (η[matrix 𝕜 n].hom : 𝕜 →L[𝕜] matrix 𝕜 n) 1 = ofMatrix 1 :=
  monObjOfBilin_one_hom_apply_one _ _ _ _ _

/-! ### The comparison with `𝕜ⁿ ⊗ (𝕜ⁿ)*` -/

variable (𝕜 n) in
/-- The coordinate space `𝕜ⁿ` as an object of `FDHilbertCat 𝕜`. -/
abbrev euclidean : FDHilbertCat.{u, u} 𝕜 := of 𝕜 (EuclideanSpace 𝕜 n)

omit [DecidableEq n] in
private theorem finrank_euclidean : finrank 𝕜 (euclidean 𝕜 n) = Fintype.card n :=
  finrank_euclideanSpace

/-- The coordinates `φ eⱼ` of a functional on `𝕜ⁿ`, as a linear map in the functional `φ`. -/
private def coordinates : StrongDual 𝕜 (EuclideanSpace 𝕜 n) →ₗ[𝕜] n → 𝕜 :=
  (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).toLinearMap ∘ₗ
    (EuclideanSpace.basisFun n 𝕜).strongDualBasis.repr.toLinearEquiv.toLinearMap

private theorem coordinates_apply (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    coordinates φ j = φ (EuclideanSpace.single j 1) := by
  rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.strongDualBasis_repr_apply]
  -- By definition `coordinates φ` is the function underlying `strongDualBasis.repr φ`.
  rfl

omit [DecidableEq n] in
private theorem coordinates_dotProduct (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n))
    (w : EuclideanSpace 𝕜 n) : coordinates φ ⬝ᵥ w.ofLp = φ w := by
  classical
  conv_rhs => rw [← (EuclideanSpace.basisFun n 𝕜).sum_repr w]
  simp [dotProduct, coordinates_apply, mul_comm]

/-- The matrix of the operator `w ↦ φ w • v`, bilinearly in `v` and `φ`. -/
private def outer : EuclideanSpace 𝕜 n →ₗ[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) →ₗ[𝕜]
    Matrix n n 𝕜 :=
  (vecMulVecBilin 𝕜 𝕜).compl₁₂ (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).toLinearMap coordinates

omit [DecidableEq n] in
private theorem outer_eq_vecMulVec (v : EuclideanSpace 𝕜 n)
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    outer v φ = Matrix.vecMulVec v.ofLp (coordinates φ) :=
  -- By definition of `outer`, `LinearMap.compl₁₂` and `vecMulVecBilin`.
  rfl

omit [DecidableEq n] in
private theorem outer_mul_outer (v w : EuclideanSpace 𝕜 n)
    (φ ψ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    outer v φ * outer w ψ = φ w • outer v ψ := by
  rw [outer_eq_vecMulVec, outer_eq_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
    coordinates_dotProduct, Matrix.vecMulVec_smul, outer_eq_vecMulVec]

omit [DecidableEq n] in
private theorem trace_outer (v w : EuclideanSpace 𝕜 n)
    (φ ψ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    ((outer v φ)ᴴ * outer w ψ).trace = ⟪v, w⟫_𝕜 * ⟪φ, ψ⟫_𝕜 := by
  -- The right side is by definition the inner product of the images under `strongDualBasis.repr`,
  -- as in `EuclideanSpace.inner_eq_star_dotProduct`.
  have h : ⟪φ, ψ⟫_𝕜 = coordinates ψ ⬝ᵥ star (coordinates φ) :=
    ((EuclideanSpace.basisFun n 𝕜).strongDualBasis.repr.inner_map_map φ ψ).symm
  rw [h, EuclideanSpace.inner_eq_star_dotProduct, outer_eq_vecMulVec, outer_eq_vecMulVec,
    Matrix.conjTranspose_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (star _) w.ofLp,
    dotProduct_comm (star _) (coordinates ψ)]

/-- The linear map `v ⊗ φ ↦ √N • v φ`. -/
private def tensorDualToMatrix :
    EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) →ₗ[𝕜] matrix 𝕜 n :=
  ((√(Fintype.card n : ℝ) : ℝ) : 𝕜) • TensorProduct.lift (outer.compr₂ ofMatrix.toLinearMap)

private theorem tensorDualToMatrix_tmul (v : EuclideanSpace 𝕜 n)
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    tensorDualToMatrix (v ⊗ₜ φ) = ofMatrix (((√(Fintype.card n : ℝ) : ℝ) : 𝕜) • outer v φ) := by
  rw [tensorDualToMatrix, LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.compr₂_apply,
    LinearEquiv.coe_toLinearMap, map_smul]

private theorem inner_tensorDualToMatrix
    (x y : EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    ⟪tensorDualToMatrix x, tensorDualToMatrix y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  induction x with
  | add x₁ x₂ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
  | tmul v φ =>
    induction y with
    | add y₁ y₂ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | tmul w ψ =>
      obtain _ | _ := isEmpty_or_nonempty n
      · have : Subsingleton (EuclideanSpace 𝕜 n) := (WithLp.equiv 2 (n → 𝕜)).injective.subsingleton
        rw [Subsingleton.elim v 0, TensorProduct.zero_tmul, map_zero, inner_zero_left,
          inner_zero_left]
      · have h : star ((√(Fintype.card n : ℝ) : ℝ) : 𝕜) * ((√(Fintype.card n : ℝ) : ℝ) : 𝕜) =
            Fintype.card n := by
          rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
            Real.mul_self_sqrt (Nat.cast_nonneg _), RCLike.ofReal_natCast]
        rw [tensorDualToMatrix_tmul, tensorDualToMatrix_tmul, inner_ofMatrix,
          Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
          Matrix.trace_smul, trace_outer, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul,
          TensorProduct.inner_tmul]

variable (𝕜 n) in
/-- The linear isometry equivalence `v ⊗ φ ↦ √N • v φ`. -/
private def tensorDualIsometry :
    EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) ≃ₗᵢ[𝕜] matrix 𝕜 n :=
  have h : finrank 𝕜 (EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n)) =
      finrank 𝕜 (matrix 𝕜 n) := by
    rw [Module.finrank_tensorProduct, finrank_matrix,
      finrank_eq_card_basis (EuclideanSpace.basisFun n 𝕜).strongDualBasis.toBasis,
      finrank_euclideanSpace, sq]
  (tensorDualToMatrix.isometryOfInner inner_tensorDualToMatrix).toLinearIsometryEquiv h

variable (𝕜 n) in
/-- The unitary isomorphism from `𝕜ⁿ ⊗ (𝕜ⁿ)*` to the space of matrices which sends `v ⊗ φ` to `√N`
times the matrix of `w ↦ φ w • v`. -/
def tensorDualIsoMatrix : euclidean 𝕜 n ⊗ dual (euclidean 𝕜 n) ≅ matrix 𝕜 n :=
  LinearIsometryEquiv.toFDHilbertCatIso (X := euclidean 𝕜 n ⊗ dual (euclidean 𝕜 n))
    (tensorDualIsometry 𝕜 n)

private theorem tensorDualIsoMatrix_hom_hom_apply
    (x : EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    ((tensorDualIsoMatrix 𝕜 n).hom.hom :
      EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) →L[𝕜] matrix 𝕜 n) x =
      tensorDualToMatrix x := by
  refine (congrArg (fun f : EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) →L[𝕜]
    matrix 𝕜 n ↦ f x) (LinearIsometryEquiv.toFDHilbertCatIso_hom_hom
      (X := euclidean 𝕜 n ⊗ dual (euclidean 𝕜 n)) (tensorDualIsometry 𝕜 n))).trans ?_
  simp [tensorDualIsometry]

/-- The isomorphism `tensorDualIsoMatrix` sends `v ⊗ φ` to `√N` times the product of the column
vector `v` with the row vector of the values `φ eⱼ`. -/
@[simp] theorem tensorDualIsoMatrix_hom_hom_tmul (v : EuclideanSpace 𝕜 n)
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    ((tensorDualIsoMatrix 𝕜 n).hom.hom :
      EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) →L[𝕜] matrix 𝕜 n) (v ⊗ₜ φ) =
      ofMatrix (((√(Fintype.card n : ℝ) : ℝ) : 𝕜) •
        Matrix.vecMulVec v.ofLp fun j ↦ φ (EuclideanSpace.single j 1)) := by
  rw [tensorDualIsoMatrix_hom_hom_apply, tensorDualToMatrix_tmul, outer_eq_vecMulVec,
    funext (coordinates_apply φ)]

/-- The matrix of `v ⊗ φ` under the isomorphism `tensorDualIsoMatrix` acts on column vectors by
`w ↦ (√N * φ w) • v`. -/
theorem _root_.EuclideanSpace.tensorDualIsoMatrix_hom_hom_tmul_mulVec (v w : EuclideanSpace 𝕜 n)
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    ofMatrix.symm (((tensorDualIsoMatrix 𝕜 n).hom.hom :
      EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n) →L[𝕜] matrix 𝕜 n) (v ⊗ₜ φ)) *ᵥ
        w.ofLp = (((√(Fintype.card n : ℝ) : ℝ) : 𝕜) * φ w) • v.ofLp := by
  rw [tensorDualIsoMatrix_hom_hom_tmul, LinearEquiv.symm_apply_apply, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, ← funext (coordinates_apply φ), coordinates_dotProduct,
    op_smul_eq_smul, smul_smul]

variable (𝕜 n) in
/-- The isomorphism `tensorDualIsoMatrix` is unitary. -/
@[simp] theorem isUnitary_tensorDualIsoMatrix_hom : IsUnitary (tensorDualIsoMatrix 𝕜 n).hom :=
  LinearIsometryEquiv.isUnitary_toFDHilbertCatIso_hom _

variable [Nonempty n]

variable (𝕜 n) in
/-- The scalar `√N` as a unit. -/
private abbrev sqrtCard : 𝕜ˣ :=
  RCLike.ofRealSqrtUnit 𝕜 (d := Fintype.card n) (Nat.cast_pos.2 Fintype.card_pos)

omit [DecidableEq n] in
private theorem star_sqrtCard_mul_self :
    star (sqrtCard 𝕜 n : 𝕜) * sqrtCard 𝕜 n = Fintype.card n := by
  rw [RCLike.star_ofRealSqrtUnit_mul_self, RCLike.ofReal_natCast]

variable (𝕜 n) in
/-- The dagger Frobenius object `𝕜ⁿ ⊗ (𝕜ⁿ)*` of the standard duality of `𝕜ⁿ`, with multiplication
`1 ⊗ ev ⊗ 1` and unit `coev`, rescaled by `(√N)⁻¹`. -/
abbrev rescaledTensorDual : DaggerFrobenius (FDHilbertCat.{u, u} 𝕜) :=
  (exactPairing (euclidean 𝕜 n)).daggerFrobenius.rescale
    (RCLike.ofRealSqrtUnit 𝕜 (d := Fintype.card n) (Nat.cast_pos.2 Fintype.card_pos))⁻¹

private theorem rescaledTensorDual_mul_hom_tmul (v w : EuclideanSpace 𝕜 n)
    (φ ψ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) :
    tensorDualToMatrix (((rescaledTensorDual 𝕜 n).monObj.mul.hom : _ →L[𝕜] _)
      ((v ⊗ₜ[𝕜] φ) ⊗ₜ[𝕜] (w ⊗ₜ[𝕜] ψ))) =
      ofMatrix ((((√(Fintype.card n : ℝ) : ℝ) : 𝕜) • outer v φ) *
        (((√(Fintype.card n : ℝ) : ℝ) : 𝕜) • outer w ψ)) := by
  refine (congrArg tensorDualToMatrix ((rescale_mul_hom_apply _ _ _).trans
    (congrArg _ (exactPairing_monObj_mul_hom_tmul (euclidean 𝕜 n) v w φ ψ)))).trans ?_
  rw [inv_inv, RCLike.val_ofRealSqrtUnit, map_smul, map_smul, tensorDualToMatrix_tmul,
    Matrix.smul_mul, Matrix.mul_smul, outer_mul_outer]
  simp only [map_smul, smul_comm (φ w)]

private theorem rescaledTensorDual_one_hom_apply_one :
    tensorDualToMatrix (((rescaledTensorDual 𝕜 n).monObj.one.hom : 𝕜 →L[𝕜] _) (1 : 𝕜)) =
      (ofMatrix 1 : matrix 𝕜 n) := by
  refine (congrArg tensorDualToMatrix ((rescale_one_hom_apply _ _ _).trans
    (congrArg _ ?_))).trans (b := tensorDualToMatrix ((↑(sqrtCard 𝕜 n)⁻¹ : 𝕜) •
      ∑ i, EuclideanSpace.basisFun n 𝕜 i ⊗ₜ[𝕜] innerSL 𝕜 (EuclideanSpace.basisFun n 𝕜 i))) ?_
  · rw [ExactPairing.daggerFrobenius_monObj, ExactPairing.monObj_one]
    exact (EuclideanSpace.basisFun n 𝕜).coevaluation_hom_apply_one_eq_sum (X := euclidean 𝕜 n)
  · simp only [map_smul, map_sum, tensorDualToMatrix_tmul, ← Finset.smul_sum, smul_smul,
      ← RCLike.val_ofRealSqrtUnit 𝕜 (d := Fintype.card n) (Nat.cast_pos.2 Fintype.card_pos),
      Units.inv_mul, one_smul]
    rw [← map_sum]
    congr 1
    ext i j
    simpa [Matrix.sum_apply, outer_eq_vecMulVec, Matrix.vecMulVec_apply, coordinates_apply,
      Matrix.one_apply, Pi.single_apply] using (EuclideanSpace.basisFun n 𝕜).inner_eq_ite i j

variable (𝕜 n) in
/-- The splitting `M_n(𝕜) ≅ 𝕜ⁿ ⊗ (𝕜ⁿ)*`. The isomorphism `tensorDualIsoMatrix` is a unitary
isomorphism of monoid objects, from the dagger Frobenius object `rescaledTensorDual` to the matrix
algebra. The rescaling is needed: without it the multiplications differ by the factor `√N`. -/
theorem isQSystemEquiv_rescaledTensorDual_tensorDualIsoMatrix_hom :
    IsQSystemEquiv (P := (rescaledTensorDual 𝕜 n).X) (tensorDualIsoMatrix 𝕜 n).hom where
  toIsMonHom := by
    -- The vectors of `(rescaledTensorDual 𝕜 n).X` are those of the tensor product `𝕜ⁿ ⊗ (𝕜ⁿ)*`, by
    -- definition of `DaggerFrobenius.rescale`, `ExactPairing.daggerFrobenius` and `X ⊗ Y`. This is
    -- used to apply the lemmas on `tensorDualToMatrix` and the induction on tensors.
    refine (isMonHom_iff (X := (rescaledTensorDual 𝕜 n).X) _).2 ⟨?_, fun x y ↦ ?_⟩
    · exact (tensorDualIsoMatrix_hom_hom_apply _).trans
        (rescaledTensorDual_one_hom_apply_one.trans matrix_one_hom_apply_one.symm)
    · induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul v φ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul w ψ =>
          refine (tensorDualIsoMatrix_hom_hom_apply _).trans
            ((rescaledTensorDual_mul_hom_tmul v w φ ψ).trans ?_)
          rw [← matrix_mul_hom_tmul, ← tensorDualToMatrix_tmul, ← tensorDualToMatrix_tmul,
            ← tensorDualIsoMatrix_hom_hom_apply, ← tensorDualIsoMatrix_hom_hom_apply]
  isUnitary := isUnitary_tensorDualIsoMatrix_hom 𝕜 n

/-! ### The Q-system -/

variable (𝕜 n)

attribute [local instance] isQSystemEquiv_rescaledTensorDual_tensorDualIsoMatrix_hom

omit [Nonempty n] in
/-- The algebra of matrices of size zero is a zero object. -/
private theorem isZero_matrix [IsEmpty n] :
    Limits.IsZero (matrix 𝕜 n) :=
  have : Subsingleton (Matrix n n 𝕜) := ⟨fun _ _ ↦ Matrix.ext fun i ↦ isEmptyElim i⟩
  (isZero_iff_subsingleton _).2 (ofMatrix (𝕜 := 𝕜) (n := n)).symm.injective.subsingleton

omit [Nonempty n] in
/-- The matrix algebra with the normalized trace is a dagger Frobenius object. -/
instance daggerFrobeniusObj_matrix : DaggerFrobeniusObj (matrix 𝕜 n) := by
  obtain _ | _ := isEmpty_or_nonempty n
  · exact ⟨by simp [(isZero_matrix 𝕜 n).eq_zero_of_tgt μ[matrix 𝕜 n]]⟩
  · exact IsQSystemEquiv.daggerFrobeniusObj (P := (rescaledTensorDual 𝕜 n).X)
      (tensorDualIsoMatrix 𝕜 n).hom

omit [Nonempty n] in
/-- The self-duality of the matrix algebra with the normalized trace is standard. -/
theorem isStandard_exactPairing_matrix :
    (DaggerFrobeniusObj.exactPairing (matrix 𝕜 n)).IsStandard := by
  obtain _ | _ := isEmpty_or_nonempty n
  · refine (DaggerFrobeniusObj.isStandard_exactPairing_iff _).2 fun f ↦ ?_
    simp [(isZero_matrix 𝕜 n).eq_zero_of_tgt η[matrix 𝕜 n]]
  · exact IsQSystemEquiv.isStandard_exactPairing (P := (rescaledTensorDual 𝕜 n).X)
      (tensorDualIsoMatrix 𝕜 n).hom
      ((DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff
        (exactPairing (euclidean 𝕜 n)).daggerFrobenius.X _).2
        (isStandard_exactPairing _).isStandard_exactPairing_monObj)

/-- The unit of the matrix algebra with the normalized trace is an isometry, `i†i = 1`. -/
theorem matrix_one_comp_dagger_one :
    η[matrix 𝕜 n] ≫ dagger η[matrix 𝕜 n] = 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  refine (IsQSystemEquiv.one_comp_dagger_one (P := (rescaledTensorDual 𝕜 n).X)
    (tensorDualIsoMatrix 𝕜 n).hom).trans
      (ExactPairing.one_comp_dagger_one_daggerFrobenius_rescale_inv _ ?_ star_sqrtCard_mul_self)
  rw [coevaluation_comp_dagger_coevaluation, finrank_euclidean]

omit [Nonempty n] in
/-- The multiplication of the matrix algebra with the normalized trace satisfies `m m† = N ^ 2`. -/
theorem matrix_dagger_mul_comp_mul :
    dagger μ[matrix 𝕜 n] ≫ μ[matrix 𝕜 n] = (Fintype.card n : 𝕜) ^ 2 • 𝟙 (matrix 𝕜 n) := by
  obtain _ | _ := isEmpty_or_nonempty n
  · exact (isZero_matrix 𝕜 n).eq_of_src _ _
  have hε := dagger_evaluation_comp_evaluation (euclidean 𝕜 n)
  rw [finrank_euclidean] at hε
  refine (cancel_epi (tensorDualIsoMatrix 𝕜 n).hom).1 ?_
  refine (IsQSystemEquiv.comp_dagger_mul_comp_mul (P := (rescaledTensorDual 𝕜 n).X)
    (tensorDualIsoMatrix 𝕜 n).hom).trans ?_
  rw [ExactPairing.dagger_mul_comp_mul_daggerFrobenius_rescale_inv _ hε star_sqrtCard_mul_self,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id]
  dsimp only [DaggerFrobenius.rescale_X, ExactPairing.daggerFrobenius_X]
  rw [Category.id_comp]

/-- **Matrix algebras are Q-systems.** The matrix algebra with the normalized trace, its unit
multiplied by `N` and its multiplication by `N⁻¹`, is a Q-system. -/
theorem isQSystem_rescale_matrix :
    @IsQSystem _ _ _ _ (matrix 𝕜 n)
      (matrixMonObj.rescale (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))) :=
  DaggerFrobeniusObj.isQSystem_rescale (matrix 𝕜 n) _ (by
    rw [matrix_dagger_mul_comp_mul]
    simp [sq])

/-- The Q-system `M_n(𝕜)`: the matrix algebra with inner product `N⁻¹ Tr(a* b)`, its unit multiplied
by `N` and its multiplication by `N⁻¹`. -/
@[expose, implicit_reducible, simps]
def matrixQSystem : Mon (FDHilbertCat.{u, u} 𝕜) where
  X := matrix 𝕜 n
  mon := matrixMonObj.rescale (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))

/-- The rescaled matrix algebra `matrixQSystem` is a Q-system. -/
instance isQSystem_matrixQSystem : IsQSystem (matrixQSystem 𝕜 n).X :=
  -- The object and its structure are those of `matrixQSystem_X` and `matrixQSystem_mon`.
  isQSystem_rescale_matrix 𝕜 n

variable {𝕜 n} in
-- Not `@[simp]`: `simp` proves it from `MonObj.rescale_mul` and `monObjOfBilin_mul_hom_tmul`.
/-- The multiplication of the matrix Q-system is `N⁻¹` times the product of matrices. -/
theorem _root_.Matrix.matrixQSystem_mul_hom_tmul (a b : Matrix n n 𝕜) :
    (μ[(matrixQSystem 𝕜 n).X].hom : matrix 𝕜 n ⊗[𝕜] matrix 𝕜 n →L[𝕜] matrix 𝕜 n)
      (ofMatrix a ⊗ₜ ofMatrix b) = (Fintype.card n : 𝕜)⁻¹ • ofMatrix (a * b) := by
  rw [matrixQSystem_mon, rescale_mul_hom_apply, matrix_mul_hom_tmul, Units.val_inv_eq_inv_val,
    Units.val_mk0]

-- Not `@[simp]`: `simp` proves it from `MonObj.rescale_one` and `monObjOfBilin_one_hom_apply_one`.
/-- The unit of the matrix Q-system is `N` times the identity matrix. -/
theorem matrixQSystem_one_hom_apply_one :
    (η[(matrixQSystem 𝕜 n).X].hom : 𝕜 →L[𝕜] matrix 𝕜 n) 1 = (Fintype.card n : 𝕜) • ofMatrix 1 := by
  rw [matrixQSystem_mon, rescale_one_hom_apply, matrix_one_hom_apply_one, Units.val_mk0]

/-- The duality of `𝕜ⁿ` with its dual, normalized so that the evaluation is a coisometry: the
coevaluation is multiplied by `√N` and the evaluation by `(√N)⁻¹`. -/
abbrev normalizedEuclideanPairing : ExactPairing (euclidean 𝕜 n) (dual (euclidean 𝕜 n)) :=
  (exactPairing (euclidean 𝕜 n)).rescale
    (RCLike.ofRealSqrtUnit 𝕜 (d := Fintype.card n) (Nat.cast_pos.2 Fintype.card_pos))

/-- The evaluation `φ ⊗ v ↦ φ v` of a row vector, that is a functional on `𝕜ⁿ`, at a column vector:
the evaluation of the standard duality `exactPairing` of `𝕜ⁿ`. -/
abbrev euclideanEvaluation :
    dual (euclidean 𝕜 n) ⊗ euclidean 𝕜 n ⟶ 𝟙_ (FDHilbertCat.{u, u} 𝕜) :=
  @ExactPairing.evaluation _ _ _ _ _ (exactPairing (euclidean 𝕜 n))

omit [DecidableEq n] in
/-- The morphism `N⁻¹ ev†` is a section of the evaluation `ev : φ ⊗ v ↦ φ v`. -/
theorem inv_card_smul_dagger_euclideanEvaluation_comp :
    ((Fintype.card n : 𝕜)⁻¹ • dagger (euclideanEvaluation 𝕜 n)) ≫
      euclideanEvaluation 𝕜 n = 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [Linear.smul_comp, dagger_evaluation_comp_evaluation, smul_smul, finrank_euclideanSpace,
    inv_mul_cancel₀ (NeZero.ne _), one_smul]

omit [DecidableEq n] in
/-- The evaluation of the normalized duality is a coisometry, `ev ev† = 1`. -/
theorem normalizedEuclideanPairing_dagger_evaluation_comp_evaluation :
    dagger (@ExactPairing.evaluation _ _ _ _ _ (normalizedEuclideanPairing 𝕜 n)) ≫
      @ExactPairing.evaluation _ _ _ _ _ (normalizedEuclideanPairing 𝕜 n) =
        𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [ExactPairing.rescale_evaluation, dagger_smul, Linear.smul_comp, Linear.comp_smul,
    dagger_evaluation_comp_evaluation, finrank_euclidean, smul_smul, smul_smul,
    Units.val_inv_eq_inv_val, star_inv₀, ← mul_inv, star_sqrtCard_mul_self,
    inv_mul_cancel₀ (NeZero.ne _), one_smul]

omit [DecidableEq n] in
/-- The coevaluation of the normalized duality satisfies `coev† coev = N ^ 2`. -/
theorem normalizedEuclideanPairing_coevaluation_comp_dagger_coevaluation :
    @ExactPairing.coevaluation _ _ _ _ _ (normalizedEuclideanPairing 𝕜 n) ≫
      dagger (@ExactPairing.coevaluation _ _ _ _ _ (normalizedEuclideanPairing 𝕜 n)) =
        (Fintype.card n : 𝕜) ^ 2 • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [ExactPairing.rescale_coevaluation, dagger_smul, Linear.smul_comp, Linear.comp_smul,
    coevaluation_comp_dagger_coevaluation, finrank_euclidean, smul_smul, smul_smul,
    mul_comm _ (star _), star_sqrtCard_mul_self, sq]

omit [DecidableEq n] in
/-- The monoid object `𝕜ⁿ ⊗ (𝕜ⁿ)*` of the normalized duality is a Q-system. -/
instance isQSystem_normalizedEuclideanPairing : IsQSystem (normalizedEuclideanPairing 𝕜 n).mon.X :=
  -- The object and its structure are those of `ExactPairing.mon_X` and `ExactPairing.mon_mon`.
  ExactPairing.isQSystem_monObj _ (normalizedEuclideanPairing_dagger_evaluation_comp_evaluation 𝕜 n)

omit [DecidableEq n] in
private theorem sqrtCard_mul_self :
    sqrtCard 𝕜 n * sqrtCard 𝕜 n = Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _) := by
  ext
  rw [Units.val_mul, RCLike.ofRealSqrtUnit_mul_self, RCLike.ofReal_natCast, Units.val_mk0]

omit [DecidableEq n] in
/-- Rescaling the monoid object `rescaledTensorDual` by `N` gives that of the normalized duality:
`(√N)⁻¹ N = √N`. -/
private theorem rescaledTensorDual_monObj_rescale :
    (rescaledTensorDual 𝕜 n).monObj.rescale (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _)) =
      (normalizedEuclideanPairing 𝕜 n).monObj := by
  rw [ExactPairing.rescale_monObj, ← sqrtCard_mul_self, DaggerFrobenius.rescale_monObj,
    ExactPairing.daggerFrobenius_monObj, MonObj.rescale_rescale, inv_mul_cancel_left]

/-- The splitting `M_n(𝕜) ≅ 𝕜ⁿ ⊗ (𝕜ⁿ)*` of the matrix Q-system: the inverse of
`tensorDualIsoMatrix` is a unitary isomorphism of monoid objects, for the normalized duality. -/
instance isQSystemEquiv_tensorDualIsoMatrix_inv :
    IsQSystemEquiv (P := (matrixQSystem 𝕜 n).X) (Q := (normalizedEuclideanPairing 𝕜 n).mon.X)
      (tensorDualIsoMatrix 𝕜 n).inv := by
  have h := @IsMonHom.rescale _ _ _ _ _ 𝕜 _ _ _ _ _ (rescaledTensorDual 𝕜 n).monObj
    matrixMonObj (tensorDualIsoMatrix 𝕜 n).hom
    (isQSystemEquiv_rescaledTensorDual_tensorDualIsoMatrix_hom 𝕜 n).toIsMonHom
    (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _)) (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))
  rw [mul_inv_cancel, Units.val_one, one_smul, rescaledTensorDual_monObj_rescale] at h
  have hu := isUnitary_tensorDualIsoMatrix_hom 𝕜 n
  -- `h` is stated for the structures `monObj` and `matrixMonObj.rescale _`, which are those of the
  -- two bundled objects by `ExactPairing.mon_mon` and `matrixQSystem_mon`.
  have he : IsQSystemEquiv (P := (normalizedEuclideanPairing 𝕜 n).mon.X)
      (Q := (matrixQSystem 𝕜 n).X) (tensorDualIsoMatrix 𝕜 n).hom :=
    { toIsMonHom := h
      isUnitary := hu }
  rw [← Iso.dagger_hom_eq_inv_of_isUnitary _ hu]
  -- The dagger of a unitary equivalence is one. The source and target are given because instance
  -- search does not find their monoid structures from the objects `matrix 𝕜 n` and `𝕜ⁿ ⊗ (𝕜ⁿ)*`.
  exact inferInstanceAs (IsQSystemEquiv (P := (matrixQSystem 𝕜 n).X)
    (Q := (normalizedEuclideanPairing 𝕜 n).mon.X) (dagger (tensorDualIsoMatrix 𝕜 n).hom))

/-- The unit `i' = N i` of the rescaled matrix algebra satisfies `i'†i' = N ^ 2`. -/
theorem matrix_rescale_one_comp_dagger_rescale_one :
    ((matrixMonObj (𝕜 := 𝕜) (n := n)).rescale (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))).one ≫
        dagger ((matrixMonObj (𝕜 := 𝕜) (n := n)).rescale
          (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))).one =
      (Fintype.card n : 𝕜) ^ 2 • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [rescale_one_comp_dagger_rescale_one, matrix_one_comp_dagger_one]
  simp [sq]

/-- The rescaled matrix algebra has the same pairing `i†m` as the original one. -/
theorem matrix_rescale_mul_comp_dagger_rescale_one :
    ((matrixMonObj (𝕜 := 𝕜) (n := n)).rescale (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))).mul ≫
        dagger ((matrixMonObj (𝕜 := 𝕜) (n := n)).rescale
          (Units.mk0 (Fintype.card n : 𝕜) (NeZero.ne _))).one =
      μ[matrix 𝕜 n] ≫ dagger η[matrix 𝕜 n] :=
  rescale_mul_comp_dagger_rescale_one (Q := matrix 𝕜 n) _
    (by rw [Units.val_mk0, star_natCast])

omit [Nonempty n] in
/-- Multiplying the multiplication by `(N ^ 2)⁻¹` instead of `N⁻¹` does not give a Q-system unless
`N ≤ 1`: the resulting `m'` has `m' m'† = (N ^ 2)⁻¹`. -/
theorem matrix_dagger_inv_sq_smul_mul_comp_inv_sq_smul_mul :
    dagger (((Fintype.card n : 𝕜) ^ 2)⁻¹ • μ[matrix 𝕜 n]) ≫
        (((Fintype.card n : 𝕜) ^ 2)⁻¹ • μ[matrix 𝕜 n]) =
      ((Fintype.card n : 𝕜) ^ 2)⁻¹ • 𝟙 (matrix 𝕜 n) := by
  obtain _ | _ := isEmpty_or_nonempty n
  · exact (isZero_matrix 𝕜 n).eq_of_src _ _
  have hN : (Fintype.card n : 𝕜) ≠ 0 := NeZero.ne _
  rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, matrix_dagger_mul_comp_mul, smul_smul,
    smul_smul]
  congr 1
  simp only [star_inv₀, star_pow, star_natCast]
  field_simp

section Complex

variable (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

/-- The matrix algebra `M_n(ℂ)` with the normalized trace is in the unit-isometric normalization:
`i†i = 1`, and `m m† = N ^ 2` is its intrinsic dimension. -/
theorem isUnitIsometricQSystem_matrix :
    (DaggerFrobenius.mk (matrix ℂ n)).IsUnitIsometricQSystem where
  one_comp_dagger_one := matrix_one_comp_dagger_one ℂ n
  dagger_mul_comp_mul := by
    rw [matrix_dagger_mul_comp_mul]
    simp
  isStandard := isStandard_exactPairing_matrix ℂ n

/-- The matrix algebra `M_n(ℂ)` with the normalized trace, its unit multiplied by `N` and its
multiplication by `N⁻¹`, is a standard Q-system. -/
theorem isStandardQSystem_rescale_matrix :
    ((DaggerFrobenius.mk (matrix ℂ n)).rescale
      (Units.mk0 (Fintype.card n : ℂ) (NeZero.ne _))).IsStandardQSystem where
  not_isZero h := by
    have h0 := finrank_matrix ℂ n
    have := (isZero_iff_subsingleton (matrix ℂ n)).1 h
    rw [finrank_zero_of_subsingleton] at h0
    exact Fintype.card_ne_zero (pow_eq_zero_iff two_ne_zero |>.1 h0.symm)
  isQSystem := isQSystem_rescale_matrix ℂ n
  isStandard :=
    (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff (matrix ℂ n) _).2
      (isStandard_exactPairing_matrix ℂ n)

end Complex

end TauCeti.FDHilbertCat
