/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular
import TauCeti.Analysis.InnerProductSpace.Adjoint.Norm
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Column and row Hilbert spaces

A complex inner product space `H` carries two operator space structures of particular importance:
the **column space** `C(H) = B(ℂ, H)` and the **row space** `R(H) = B(H, ℂ)`. The underlying normed
space of `C(H)` is `H`, and that of `R(H)` is the dual of `H`, which for a Hilbert space is the
conjugate of `H`. For `H = ℂⁿ` they are the first column `Cₙ` and the first row `Rₙ` of `M_n`: a
matrix over either is a family of scalar matrices `x₁, …, xₙ`, and
`‖[xₐ]‖_{Cₙ} = ‖∑ₐ xₐ* xₐ‖^{1/2}`, while `‖[xₐ]‖_{Rₙ} = ‖∑ₐ xₐ xₐ*‖^{1/2}`.

The spaces `Rₙ` and `Cₙ` are isometric, both being `ℓ²ₙ`, but not completely isometric for `n ≥ 2`:
the completely bounded norm of the identity `Rₙ → Cₙ` is `√n`.

## Main declarations

* `TauCeti.ColumnHilbertSpace`, `TauCeti.RowHilbertSpace`: the operator spaces `C(H)` and `R(H)`,
  with the isometries `ColumnHilbertSpace.of : H ≃ₗᵢ[ℂ] C(H)`,
  `RowHilbertSpace.toCLM : R(H) ≃ₗᵢ[ℂ] (H →L[ℂ] ℂ)` and the conjugate-linear
  `RowHilbertSpace.bra : H →ₗᵢ⋆[ℂ] R(H)`, `x ↦ ⟪x, ·⟫`.
* `ColumnHilbertSpace.matrixNorm_map_of_sq`, `RowHilbertSpace.matrixNorm_map_bra_sq`: the matrix
  norms in terms of the Gram matrices `[∑ᵢ ⟪x i j, x i k⟫]` and `[∑ⱼ ⟪x i j, x k j⟫]`.
* `RowHilbertSpace.matrixNorm_transpose_map_bra`: `RowHilbertSpace.bra` identifies the conjugate of
  the opposite of `C(H)` with a subspace of `R(H)`, which is all of `R(H)` when `H` is a Hilbert
  space (`RowHilbertSpace.bra_surjective`).
* `ColumnHilbertSpace.matrixNorm_euclidean_sq`, `RowHilbertSpace.matrixNorm_euclidean_sq`: the
  formulas `‖∑ₐ xₐ* xₐ‖` and `‖∑ₐ xₐ xₐ*‖` for `Cₙ` and `Rₙ`.
* `RowHilbertSpace.matrixNorm_le_iff_forall_column`,
  `ColumnHilbertSpace.matrixNorm_le_iff_forall_row`: a matrix over `R(H)`, as a map from `C(H)` to
  scalar matrices, has completely bounded norm equal to its norm over `R(H)`, and conversely. The
  first is the duality `C(H)* = R(H)` on the matrix norms. The second says that `C(H)` embeds
  completely isometrically in `R(H)*`.
* `RowHilbertSpace.exists_forall_eq_toCLM_apply`: when `H` is a Hilbert space, every bounded
  functional on `R(H)` is the evaluation at a vector of `H`, so that `R(H)* = C(H)`.
* `RowHilbertSpace.toColumn`, `RowHilbertSpace.isLeast_matrixNorm_map_toColumn_le`: the identity
  `Rₙ → Cₙ` and its completely bounded norm `√n`.

## References

* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000.
* G. Pisier, *Grothendieck's theorem, past and present*, Bull. Amer. Math. Soc. 49 (2012),
  Theorem 13.10.
-/

public section

open Matrix CStarMatrix ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder ComplexConjugate Matrix

namespace TauCeti

open OperatorSpace

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **column Hilbert space** `C(H) = B(ℂ, H)` of a complex inner product space `H`. As a normed
space it is `H`, through `ColumnHilbertSpace.of`. -/
def ColumnHilbertSpace : Type _ := ℂ →L[ℂ] H

/-- The **row Hilbert space** `R(H) = B(H, ℂ)` of a complex inner product space `H`. As a normed
space it is the dual of `H`, through `RowHilbertSpace.toCLM`. -/
def RowHilbertSpace : Type _ := H →L[ℂ] ℂ

noncomputable instance ColumnHilbertSpace.instNormedAddCommGroup :
    NormedAddCommGroup (ColumnHilbertSpace H) :=
  inferInstanceAs (NormedAddCommGroup (ℂ →L[ℂ] H))

noncomputable instance ColumnHilbertSpace.instNormedSpace :
    NormedSpace ℂ (ColumnHilbertSpace H) :=
  inferInstanceAs (NormedSpace ℂ (ℂ →L[ℂ] H))

noncomputable instance RowHilbertSpace.instNormedAddCommGroup :
    NormedAddCommGroup (RowHilbertSpace H) :=
  inferInstanceAs (NormedAddCommGroup (H →L[ℂ] ℂ))

noncomputable instance RowHilbertSpace.instNormedSpace :
    NormedSpace ℂ (RowHilbertSpace H) :=
  inferInstanceAs (NormedSpace ℂ (H →L[ℂ] ℂ))

instance RowHilbertSpace.instCompleteSpace :
    CompleteSpace (RowHilbertSpace H) :=
  inferInstanceAs (CompleteSpace (H →L[ℂ] ℂ))

variable {H} {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l]

namespace ColumnHilbertSpace

/-- An element of the column space `C(H)`, as an operator `ℂ → H`. -/
noncomputable def toCLM : ColumnHilbertSpace H ≃ₗᵢ[ℂ] (ℂ →L[ℂ] H) :=
  .refl ℂ (ℂ →L[ℂ] H)

noncomputable instance instOperatorSpace : OperatorSpace (ColumnHilbertSpace H) :=
  letI := continuousLinearMap ℂ H
  induced toCLM.toLinearIsometry

/-- The matrix norms of `C(H)` are those of `B(ℂ, H)`. -/
theorem matrixNorm_def (x : Matrix m n (ColumnHilbertSpace H)) :
    matrixNorm x = (continuousLinearMap ℂ H).matrixNorm (x.map toCLM) :=
  letI := continuousLinearMap ℂ H
  matrixNorm_induced toCLM.toLinearIsometry x

variable (H) in
/-- The isometry of `H` onto the column space `C(H) = B(ℂ, H)`, `x ↦ (z ↦ z • x)`. -/
noncomputable def of : H ≃ₗᵢ[ℂ] ColumnHilbertSpace H :=
  (ContinuousLinearMap.toSpanSingletonLIE ℂ H).trans toCLM.symm

@[simp]
theorem toCLM_of (x : H) : toCLM (of H x) = toSpanSingleton ℂ x := by
  simp [of]

@[simp]
theorem of_symm_apply (x : ColumnHilbertSpace H) : (of H).symm x = toCLM x 1 := by
  simp [of]

/-- Two elements of `C(H)` are equal when the operators `ℂ → H` agree at `1`. -/
@[ext]
theorem ext {x y : ColumnHilbertSpace H} (h : toCLM x 1 = toCLM y 1) : x = y :=
  (of H).symm.injective (by simpa using h)

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (ColumnHilbertSpace H) :=
  (of H).toIsometryEquiv.symm.completeSpace

/-- A matrix `x` over `C(H)` has norm at most `c` exactly when it maps `ℂⁿ` to `Hᵐ` with norm at
most `c`. -/
theorem matrixNorm_map_of_le_iff {x : Matrix m n H} {c : ℝ} (hc : 0 ≤ c) :
    matrixNorm (x.map (of H)) ≤ c ↔
      ∀ v : n → ℂ, ∑ i, ‖∑ j, v j • x i j‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  simp [matrixNorm_def, matrixNorm_continuousLinearMap_le_iff hc]

/-- A matrix over `C(H)` acts on scalar vectors with norm at most its matrix norm. -/
theorem sum_norm_sum_smul_sq_le (x : Matrix m n H) (v : n → ℂ) :
    ∑ i, ‖∑ j, v j • x i j‖ ^ 2 ≤ matrixNorm (x.map (of H)) ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
  (matrixNorm_map_of_le_iff (matrixNorm_nonneg _)).1 le_rfl v

/-- The norm of a matrix `x` over `C(H)` is the square root of the norm of its Gram matrix
`x* x = [∑ i, ⟪x i j, x i k⟫]`. -/
theorem matrixNorm_map_of_sq (x : Matrix m n H) :
    matrixNorm (x.map (of H)) ^ 2 =
      ‖ofMatrix (Matrix.of fun j k ↦ ∑ i, ⟪x i j, x i k⟫_ℂ)‖ := by
  classical
  set G : Matrix n n ℂ := Matrix.of fun j k ↦ ∑ i, ⟪x i j, x i k⟫_ℂ
  rw [matrixNorm_def, matrixNorm_continuousLinearMap, norm_ofMatrix_eq_l2_opNorm,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  refine norm_sq_eq_of_inner_eq fun v w ↦ ?_
  simp only [PiLp.inner_apply, ofPiLpEntries_apply, Matrix.of_symm_apply, Matrix.map_apply,
    toCLM_of, toSpanSingleton_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, G, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, RCLike.inner_apply]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ by ring

/-- The finite formula for the column space `Cₙ = C(ℂⁿ)`: a matrix over `Cₙ` is a family of scalar
matrices `xₐ`, the coordinates of its entries, and its norm is `‖∑ₐ xₐ* xₐ‖^{1/2}`. -/
theorem matrixNorm_euclidean_sq {ι : Type*} [Fintype ι] (x : ι → Matrix m n ℂ) :
    matrixNorm (Matrix.of fun i j ↦ of (EuclideanSpace ℂ ι) (WithLp.toLp 2 fun a ↦ x a i j)) ^ 2 =
      ‖ofMatrix (∑ a, (x a)ᴴ * x a)‖ := by
  have hx : (Matrix.of fun i j ↦ of (EuclideanSpace ℂ ι) (WithLp.toLp 2 fun a ↦ x a i j)) =
      (Matrix.of fun i j ↦ (WithLp.toLp 2 fun a ↦ x a i j : EuclideanSpace ℂ ι)).map (of _) := by
    ext i j : 1
    simp only [Matrix.of_apply, Matrix.map_apply]
  rw [hx, matrixNorm_map_of_sq]
  congr 2
  ext j k
  simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

/-- A single column over `C(H)` has the Hilbert norm of its entries. -/
theorem matrixNorm_map_of_column_sq [Unique n] (x : Matrix m n H) :
    matrixNorm (x.map (of H)) ^ 2 = ∑ i, ‖x i default‖ ^ 2 := by
  rw [matrixNorm_map_of_sq, norm_ofMatrix_of_unique]
  simp only [Matrix.of_apply, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact Real.norm_of_nonneg (by positivity)

/-- A single row over `C(H)` whose entries are orthonormal has norm at most `1`: it is an isometry
`ℂⁿ → H`. -/
theorem matrixNorm_map_of_row_le_one [Unique m] {x : Matrix m n H}
    (hx : Orthonormal ℂ (x default)) : matrixNorm (x.map (of H)) ≤ 1 := by
  rw [matrixNorm_map_of_le_iff zero_le_one]
  intro v
  have h := hx.synthesisMapIsometry.norm_map (WithLp.toLp 2 v)
  rw [hx.synthesisMapIsometry_apply] at h
  simp [h, EuclideanSpace.norm_sq_eq]

end ColumnHilbertSpace

namespace RowHilbertSpace

/-- An element of the row space `R(H)`, as an operator `H → ℂ`. -/
noncomputable def toCLM : RowHilbertSpace H ≃ₗᵢ[ℂ] (H →L[ℂ] ℂ) :=
  .refl ℂ (H →L[ℂ] ℂ)

noncomputable instance instOperatorSpace : OperatorSpace (RowHilbertSpace H) :=
  letI := continuousLinearMap H ℂ
  induced toCLM.toLinearIsometry

/-- The matrix norms of `R(H)` are those of `B(H, ℂ)`. -/
theorem matrixNorm_def (x : Matrix m n (RowHilbertSpace H)) :
    matrixNorm x = (continuousLinearMap H ℂ).matrixNorm (x.map toCLM) :=
  letI := continuousLinearMap H ℂ
  matrixNorm_induced toCLM.toLinearIsometry x

/-- Two elements of `R(H)` are equal when the functionals on `H` agree at every vector. -/
@[ext]
theorem ext {f g : RowHilbertSpace H} (h : ∀ y, toCLM f y = toCLM g y) : f = g :=
  toCLM.injective (ContinuousLinearMap.ext h)

variable (H) in
/-- The conjugate-linear isometry `H → R(H)`, `x ↦ ⟪x, ·⟫`. It is surjective when `H` is a Hilbert
space (`RowHilbertSpace.bra_surjective`). -/
noncomputable def bra : H →ₗᵢ⋆[ℂ] RowHilbertSpace H :=
  toCLM.symm.toLinearIsometry.comp (InnerProductSpace.toDualMap ℂ H)

@[simp]
theorem toCLM_bra_apply (x y : H) : toCLM (bra H x) y = ⟪x, y⟫_ℂ := by
  simp [bra]

theorem bra_surjective [CompleteSpace H] : Function.Surjective (bra H) := fun f ↦ by
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (toCLM f), ?_⟩
  ext y
  simp

/-- A matrix `f` over `R(H)` has norm at most `c` exactly when it maps `Hⁿ` to `ℂᵐ` with norm at
most `c`. -/
theorem matrixNorm_le_iff {f : Matrix m n (RowHilbertSpace H)} {c : ℝ} (hc : 0 ≤ c) :
    matrixNorm f ≤ c ↔
      ∀ ξ : n → H, ∑ i, ‖∑ j, toCLM (f i j) (ξ j)‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖ξ j‖ ^ 2 := by
  simp [matrixNorm_def, matrixNorm_continuousLinearMap_le_iff hc]

/-- A matrix over `R(H)` acts on families of vectors of `H` with norm at most its matrix norm. -/
theorem sum_norm_sum_apply_sq_le (f : Matrix m n (RowHilbertSpace H)) (ξ : n → H) :
    ∑ i, ‖∑ j, toCLM (f i j) (ξ j)‖ ^ 2 ≤ matrixNorm f ^ 2 * ∑ j, ‖ξ j‖ ^ 2 :=
  (matrixNorm_le_iff (matrixNorm_nonneg _)).1 le_rfl ξ

/-- The conjugate transpose `[⟪x i j, ·⟫]ⱼᵢ ∈ M_{n,m}(R(H))` of a matrix `x ∈ M_{m,n}(C(H))` has the
same norm as `x`. So `RowHilbertSpace.bra` identifies the conjugate of the opposite of `C(H)` with a
subspace of `R(H)`, which is all of `R(H)` when `H` is a Hilbert space
(`RowHilbertSpace.bra_surjective`). -/
theorem matrixNorm_transpose_map_bra (x : Matrix m n H) :
    matrixNorm (xᵀ.map (bra H)) = matrixNorm (x.map (ColumnHilbertSpace.of H)) := by
  rw [matrixNorm_def, ColumnHilbertSpace.matrixNorm_def]
  refine matrixNorm_continuousLinearMap_eq_of_inner_eq fun i j ξ η ↦ ?_
  simp [inner_smul_right]

/-- The norm of a matrix `[⟪x i j, ·⟫]` over `R(H)` is the square root of the norm of its Gram
matrix `[∑ j, ⟪x i j, x k j⟫]`. For a Hilbert space `H` every matrix over `R(H)` is of this form
(`RowHilbertSpace.bra_surjective`). -/
theorem matrixNorm_map_bra_sq (x : Matrix m n H) :
    matrixNorm (x.map (bra H)) ^ 2 =
      ‖ofMatrix (Matrix.of fun i k ↦ ∑ j, ⟪x i j, x k j⟫_ℂ)‖ := by
  rw [← transpose_transpose x, matrixNorm_transpose_map_bra,
    ColumnHilbertSpace.matrixNorm_map_of_sq]
  simp

section Euclidean

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The isometry of `ℂⁿ` onto the row space `Rₙ = R(ℂⁿ)` that sends the standard basis to the dual
basis: `c ↦ (v ↦ ∑ a, c a v a)`. -/
noncomputable def ofEuclidean : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] RowHilbertSpace (EuclideanSpace ℂ ι) :=
  have h (c : EuclideanSpace ℂ ι) : toCLM.symm (∑ a, c a • EuclideanSpace.proj a) =
      bra (EuclideanSpace ℂ ι) (WithLp.toLp 2 fun a ↦ conj (c a)) := by
    ext v
    simp [PiLp.inner_apply, mul_comm]
  .ofSurjective
    { toFun c := toCLM.symm (∑ a, c a • EuclideanSpace.proj a)
      map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' z c := by simp [SemigroupAction.mul_smul, Finset.smul_sum]
      norm_map' c := by
        simp [h, EuclideanSpace.norm_eq] } fun f ↦ by
      obtain ⟨v, rfl⟩ := bra_surjective f
      refine ⟨WithLp.toLp 2 fun a ↦ conj (v a), (h _).trans ?_⟩
      simp

@[simp]
theorem toCLM_ofEuclidean_apply (c v : EuclideanSpace ℂ ι) :
    toCLM (ofEuclidean ι c) v = ∑ a, c a * v a := by
  simp [ofEuclidean]

@[simp]
theorem ofEuclidean_symm_apply [DecidableEq ι] (f : RowHilbertSpace (EuclideanSpace ℂ ι)) (a : ι) :
    (ofEuclidean ι).symm f a = toCLM f (EuclideanSpace.single a 1) := by
  obtain ⟨c, rfl⟩ := (ofEuclidean ι).surjective f
  simp

/-- The isometry `ℂⁿ → Rₙ` is the conjugate-linear isometry `RowHilbertSpace.bra` after complex
conjugation of the coordinates. -/
theorem ofEuclidean_eq_bra (c : EuclideanSpace ℂ ι) :
    ofEuclidean ι c = bra _ (WithLp.toLp 2 fun a ↦ conj (c a)) := by
  ext v
  simp [PiLp.inner_apply, mul_comm]

/-- The finite formula for the row space `Rₙ = R(ℂⁿ)`: a matrix over `Rₙ` is a family of scalar
matrices `xₐ`, the coordinates of its entries, and its norm is `‖∑ₐ xₐ xₐ*‖^{1/2}`. -/
theorem matrixNorm_euclidean_sq (x : ι → Matrix m n ℂ) :
    matrixNorm (Matrix.of fun i j ↦ ofEuclidean ι (WithLp.toLp 2 fun a ↦ x a i j)) ^ 2 =
      ‖ofMatrix (∑ a, x a * (x a)ᴴ)‖ := by
  have hx : (Matrix.of fun i j ↦ ofEuclidean ι (WithLp.toLp 2 fun a ↦ x a i j)) =
      (Matrix.of fun i j ↦ (WithLp.toLp 2 fun a ↦ conj (x a i j) : EuclideanSpace ℂ ι)).map
        (bra _) := by
    ext i j : 1
    simp only [Matrix.of_apply, Matrix.map_apply, ofEuclidean_eq_bra]
  rw [hx, matrixNorm_map_bra_sq]
  congr 2
  ext j k
  simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

variable (ι) in
/-- The identity map `Rₙ → Cₙ` between the row and column spaces of `ℂⁿ`, as an isometry: it sends
the dual basis to the standard basis. -/
noncomputable def toColumn :
    RowHilbertSpace (EuclideanSpace ℂ ι) ≃ₗᵢ[ℂ] ColumnHilbertSpace (EuclideanSpace ℂ ι) :=
  (ofEuclidean ι).symm.trans (ColumnHilbertSpace.of _)

@[simp]
theorem toColumn_ofEuclidean (c : EuclideanSpace ℂ ι) :
    toColumn ι (ofEuclidean ι c) = ColumnHilbertSpace.of _ c := by
  simp [toColumn]

@[simp]
theorem toColumn_symm_of (c : EuclideanSpace ℂ ι) :
    (toColumn ι).symm (ColumnHilbertSpace.of _ c) = ofEuclidean ι c := by
  simp [toColumn]

/-- The identity `Rₙ → Cₙ` sends a functional on `ℂⁿ` to the vector of its values at the standard
basis. -/
theorem toColumn_apply [DecidableEq ι] (f : RowHilbertSpace (EuclideanSpace ℂ ι)) :
    toColumn ι f = ColumnHilbertSpace.of _
      (WithLp.toLp 2 fun a ↦ toCLM f (EuclideanSpace.single a 1)) := by
  obtain ⟨c, rfl⟩ := (ofEuclidean ι).surjective f
  simp

/-- The identity `Rₙ → Cₙ` has completely bounded norm at most `√n`. -/
theorem matrixNorm_map_toColumn_le (f : Matrix m n (RowHilbertSpace (EuclideanSpace ℂ ι))) :
    matrixNorm (f.map (toColumn ι)) ≤ √(Fintype.card ι) * matrixNorm f := by
  classical
  -- `f` is given by the scalar matrices `xₐ`, and `‖∑ₐ xₐ* xₐ‖ ≤ ∑ₐ ‖xₐ xₐ*‖ ≤ n ‖∑ₐ xₐ xₐ*‖`.
  let x (a : ι) : Matrix m n ℂ := Matrix.of fun i j ↦ (ofEuclidean ι).symm (f i j) a
  have hf : f = Matrix.of fun i j ↦ ofEuclidean ι (WithLp.toLp 2 fun a ↦ x a i j) := by
    ext i j : 1
    simp [x, -ofEuclidean_symm_apply]
  have hfc : f.map (toColumn ι) = Matrix.of fun i j ↦
      ColumnHilbertSpace.of (EuclideanSpace ℂ ι) (WithLp.toLp 2 fun a ↦ x a i j) := by
    ext i j : 1
    simp [x, toColumn, -ofEuclidean_symm_apply]
  have hpos (a : ι) : 0 ≤ ofMatrix (x a * (x a)ᴴ) :=
    nonneg_iff_posSemidef.2 (posSemidef_self_mul_conjTranspose (x a))
  rw [← sq_le_sq₀ (matrixNorm_nonneg _) (by positivity [matrixNorm_nonneg f]), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), hfc, ColumnHilbertSpace.matrixNorm_euclidean_sq, hf,
    matrixNorm_euclidean_sq, ← ofMatrixₗ_apply (R := ℂ), ← ofMatrixₗ_apply (R := ℂ), map_sum,
    map_sum]
  simp only [ofMatrixₗ_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_
  rw [ofMatrix_mul, ofMatrix_conjTranspose, norm_conjTranspose_mul_self,
    ← norm_mul_conjTranspose_self, ← ofMatrix_conjTranspose, ← ofMatrix_mul]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (Finset.single_le_sum (fun b _ ↦ hpos b) (Finset.mem_univ a)) (hpos a)

/-- **The completely bounded norm of the identity `Rₙ → Cₙ` is `√n`**: `√n` is the least constant
`c ≥ 0` with `‖f‖_{M_{k,l}(Cₙ)} ≤ c ‖f‖_{M_{k,l}(Rₙ)}` for all matrices `f` over `ℂⁿ`. At level
one the map is isometric, `RowHilbertSpace.toColumn`. -/
theorem isLeast_matrixNorm_map_toColumn_le :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ (k l : ℕ)
      (f : Matrix (Fin k) (Fin l) (RowHilbertSpace (EuclideanSpace ℂ ι))),
        matrixNorm (f.map (toColumn ι)) ≤ c * matrixNorm f} √(Fintype.card ι) := by
  classical
  refine ⟨⟨Real.sqrt_nonneg _, fun _ _ f ↦ matrixNorm_map_toColumn_le f⟩, fun c ⟨hc, h⟩ ↦ ?_⟩
  let e := Fintype.equivFin ι
  -- The column of the basis vectors has norm `1` over `Rₙ` and `√n` over `Cₙ`.
  let f : Matrix ι Unit (RowHilbertSpace (EuclideanSpace ℂ ι)) :=
    Matrix.of fun a _ ↦ ofEuclidean ι (EuclideanSpace.single a 1)
  have hf : matrixNorm f ≤ 1 := by
    rw [matrixNorm_le_iff zero_le_one]
    intro ξ
    simp [f, EuclideanSpace.norm_sq_eq]
  have hfc : matrixNorm (f.map (toColumn ι)) ^ 2 = Fintype.card ι := by
    have : f.map (toColumn ι) = (Matrix.of fun a _ ↦ EuclideanSpace.single a 1 :
        Matrix ι Unit (EuclideanSpace ℂ ι)).map (ColumnHilbertSpace.of _) := by
      ext a u : 1
      simp [f]
    rw [this, ColumnHilbertSpace.matrixNorm_map_of_column_sq]
    simp
  have key := h _ _ (f.submatrix e.symm (Equiv.ofUnique (Fin 1) Unit))
  rw [← submatrix_map, matrixNorm_submatrix_equiv, matrixNorm_submatrix_equiv] at key
  rw [← hfc, Real.sqrt_sq (matrixNorm_nonneg _)]
  exact key.trans (mul_le_of_le_one_right hc hf)

end Euclidean

section Duality

/-- The pairing of a matrix `f` over `R(H)` with a matrix `x` over `C(H)`: the scalar matrix
`[f i j (x p q)]`, with rows `(i, p)` and columns `(j, q)`, has norm at most `‖f‖ ‖x‖`. -/
theorem norm_ofMatrix_apply_le (f : Matrix m n (RowHilbertSpace H)) (x : Matrix k l H) :
    ‖ofMatrix (Matrix.of fun (i : m × k) (j : n × l) ↦ toCLM (f i.1 j.1) (x i.2 j.2))‖ ≤
      matrixNorm f * matrixNorm (x.map (ColumnHilbertSpace.of H)) := by
  have hf := matrixNorm_nonneg f
  have hx := matrixNorm_nonneg (x.map (ColumnHilbertSpace.of H))
  refine (norm_ofMatrix_le_iff_forall_sum_norm_sq_le (by positivity)).2 fun v ↦ ?_
  have h (i : m) (p : k) : ∑ j : n × l, (Matrix.of fun (i : m × k) (j : n × l) ↦
      toCLM (f i.1 j.1) (x i.2 j.2)) (i, p) j * v j =
        ∑ j, toCLM (f i j) (∑ q, v (j, q) • x p q) := by
    simp [Fintype.sum_prod_type, mul_comm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h]
  calc _ ≤ ∑ p, matrixNorm f ^ 2 * ∑ j, ‖∑ q, v (j, q) • x p q‖ ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ sum_norm_sum_apply_sq_le f fun j ↦ ∑ q, v (j, q) • x p q
    _ = matrixNorm f ^ 2 * ∑ j, ∑ p, ‖∑ q, v (j, q) • x p q‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ matrixNorm f ^ 2 * ∑ j, matrixNorm (x.map (ColumnHilbertSpace.of H)) ^ 2 *
          ∑ q, ‖v (j, q)‖ ^ 2 := by
        gcongr with j
        exact ColumnHilbertSpace.sum_norm_sum_smul_sq_le x fun q ↦ v (j, q)
    _ = _ := by rw [← Finset.mul_sum, Fintype.sum_prod_type]; ring

/-- **The dual of the column space is the row space.** A matrix `f` over `R(H)` is a map
`x ↦ [f i j x]` from `C(H)` to the scalar matrices `M_{m,n}`, and its norm over `R(H)` is the
completely bounded norm of that map: it is at most `c` exactly when
`‖[f i j (x p q)]‖ ≤ c ‖x‖` for all matrices `x` over `C(H)`. -/
theorem matrixNorm_le_iff_forall_column {f : Matrix m n (RowHilbertSpace H)} {c : ℝ}
    (hc : 0 ≤ c) :
    matrixNorm f ≤ c ↔ ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) H),
      ‖ofMatrix (Matrix.of fun (i : m × Fin k) (j : n × Fin l) ↦
        toCLM (f i.1 j.1) (x i.2 j.2))‖ ≤ c * matrixNorm (x.map (ColumnHilbertSpace.of H)) := by
  refine ⟨fun h k l x ↦ (norm_ofMatrix_apply_le f x).trans
    (mul_le_mul_of_nonneg_right h (matrixNorm_nonneg _)), fun h ↦ ?_⟩
  refine (matrixNorm_le_iff hc).2 fun ξ ↦ ?_
  -- Test against the row of an orthonormal basis `b` of the span of the vectors `ξ j`.
  let V := Submodule.span ℂ (Set.range ξ)
  have : FiniteDimensional ℂ V := .span_of_finite ℂ (Set.finite_range ξ)
  let b := stdOrthonormalBasis ℂ V
  let η (j : n) : V := ⟨ξ j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hξ (j : n) : ξ j = ∑ a, ⟪b a, η j⟫_ℂ • (b a : H) := by
    simpa [η] using congr(($(b.sum_repr' (η j)) : H)).symm
  have hξn (j : n) : ‖ξ j‖ ^ 2 = ∑ a, ‖⟪b a, η j⟫_ℂ‖ ^ 2 :=
    (b.sum_sq_norm_inner_right (η j)).symm
  let x : Matrix (Fin 1) (Fin (Module.finrank ℂ V)) H := Matrix.of fun _ a ↦ (b a : H)
  have hx : matrixNorm (x.map (ColumnHilbertSpace.of H)) ≤ 1 :=
    ColumnHilbertSpace.matrixNorm_map_of_row_le_one
      (b.orthonormal.comp_linearIsometry V.subtypeₗᵢ)
  have key := (norm_ofMatrix_le_iff_forall_sum_norm_sq_le hc).1
    ((h _ _ x).trans (mul_le_of_le_one_right hc hx)) fun j ↦ ⟪b j.2, η j.1⟫_ℂ
  simp only [Fintype.sum_prod_type, ← hξn] at key
  convert key using 3 with i
  rw [Fin.sum_univ_one]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [hξ j]
  simp [x, mul_comm]

/-- When `H` is a Hilbert space, every bounded functional on the row space `R(H)` is the evaluation
`f ↦ f x` at a vector `x` of `H`. With `ColumnHilbertSpace.matrixNorm_le_iff_forall_row` this is the
duality `R(H)* = C(H)`. For incomplete `H` it fails, since `R(H)*` is complete. -/
theorem exists_forall_eq_toCLM_apply [CompleteSpace H] (φ : StrongDual ℂ (RowHilbertSpace H)) :
    ∃ x : H, ∀ f, φ f = toCLM f x := by
  -- `y ↦ conj (φ ⟪y, ·⟫)` is a bounded functional on `H`, so it is `⟪x, ·⟫` for some `x`.
  let ψ : StrongDual ℂ H :=
    ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp (φ.comp (bra H).toContinuousLinearMap)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm ψ, fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := bra_surjective f
  rw [toCLM_bra_apply, ← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  simp [ψ]

end Duality

end RowHilbertSpace

/-- **The column space embeds completely isometrically in the dual of the row space**, and is all of
it when `H` is a Hilbert space (`RowHilbertSpace.exists_forall_eq_toCLM_apply`). A matrix `x` over
`C(H)` is a map `f ↦ [f (x i j)]` from `R(H)` to the scalar matrices `M_{m,n}`, and its norm over
`C(H)` is the completely bounded norm of that map: it is at most `c` exactly when
`‖[f p q (x i j)]‖ ≤ c ‖f‖` for all matrices `f` over `R(H)`. -/
theorem ColumnHilbertSpace.matrixNorm_le_iff_forall_row {x : Matrix m n H} {c : ℝ} (hc : 0 ≤ c) :
    matrixNorm (x.map (of H)) ≤ c ↔
      ∀ (k l : ℕ) (f : Matrix (Fin k) (Fin l) (RowHilbertSpace H)),
        ‖ofMatrix (Matrix.of fun (i : m × Fin k) (j : n × Fin l) ↦
          RowHilbertSpace.toCLM (f i.2 j.2) (x i.1 j.1))‖ ≤ c * matrixNorm f := by
  refine ⟨fun h k l f ↦ ?_, fun h ↦ ?_⟩
  · have hx : (Matrix.of fun (i : m × Fin k) (j : n × Fin l) ↦
        RowHilbertSpace.toCLM (f i.2 j.2) (x i.1 j.1)).submatrix
          (Equiv.prodComm (Fin k) m) (Equiv.prodComm (Fin l) n) =
        Matrix.of fun (i : Fin k × m) (j : Fin l × n) ↦
          RowHilbertSpace.toCLM (f i.1 j.1) (x i.2 j.2) := by
      ext i j
      simp
    rw [← norm_ofMatrix_submatrix_equiv _ (Equiv.prodComm (Fin k) m) (Equiv.prodComm (Fin l) n), hx]
    refine (RowHilbertSpace.norm_ofMatrix_apply_le f x).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h (matrixNorm_nonneg _)
  · rw [← RowHilbertSpace.matrixNorm_transpose_map_bra,
      RowHilbertSpace.matrixNorm_le_iff_forall_column hc]
    intro k l y
    rw [← RowHilbertSpace.matrixNorm_transpose_map_bra, ← CStarMatrix.norm_conjTranspose]
    refine le_of_eq_of_le ?_ (h l k (yᵀ.map (RowHilbertSpace.bra H)))
    congr 1
    ext i j
    simp

end TauCeti
