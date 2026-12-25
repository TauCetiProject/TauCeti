/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Transfer functions and tangential interpolation by projection

For a descriptor system `E x' = A x + B u`, `y = C x` with matrices over a commutative ring, the
*transfer function* is `H(s) = C (s E − A)⁻¹ B`. A Petrov–Galerkin projection with a trial matrix
`V` and a test matrix `W` replaces the system by `(Wᵀ E V, Wᵀ A V, Wᵀ B, C V)`; its transfer
function `Hᵣ` is the *reduced transfer function*. The transpose `Wᵀ` is used, not the conjugate
transpose.

Assume that the full pencil `s E − A` is invertible. Then the reduced transfer function
interpolates the full one along tangent directions: if
`(s E − A)⁻¹ B b` lies in the range of `V`, then `H(s) b = Hᵣ(s) b`, for every `W` for which the
reduced pencil is invertible; and if `lᵀ C (s E − A)⁻¹` lies in the range of `W`, then
`lᵀ H(s) = lᵀ Hᵣ(s)`, for every such `V`.

## Main definitions

* `Matrix.transferFunction E A B C s`: the matrix `C * (s • E - A)⁻¹ * B`.
* `Matrix.reducedTransfer V W E A B C s`: the transfer function of
  `(Wᵀ * E * V, Wᵀ * A * V, Wᵀ * B, C * V)`.

## Main results

* `Matrix.continuousAt_transferFunction`: continuity at each regular point of the pencil.
* `Matrix.reducedTransfer_eq`: `Hᵣ(s) = C V (Wᵀ (s E − A) V)⁻¹ Wᵀ B`.
* `Matrix.transferFunction_mul_mul`: invariance under restricted system equivalence.
* `Matrix.transferFunction_mulVec_eq_of_mem_range`: right tangential interpolation.
* `Matrix.vecMul_transferFunction_eq_of_mem_range`: left tangential interpolation.
* `Matrix.transferFunction_sub_reducedTransfer_eq_dotProduct`: the output error as a dual row
  acting on the residual of any trial state.

## Implementation notes

`⁻¹` is Mathlib's `Matrix.inv`, which is `0` for a matrix whose determinant is not a unit; the
interpolation theorems assume that the determinants of both pencils `s E − A` and
`s Wᵀ E V − Wᵀ A V` are units. The interpolation statements work over a commutative ring.
Continuity uses a topological field, with `ℂ` as the main example.

The proof of right tangential interpolation is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file `NASC/ModelReduction/ReducedModels.lean`
(`projection_transfer_right_interpolation`).

## References

* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (2.6), p. 492, (2.19), p. 495,
  and Theorem 3.1, (3.2)–(3.3), p. 498.
-/

public section

noncomputable section

namespace Matrix

variable {R : Type*} [CommRing R] {n r m q : Type*}

/-- The transfer function `H(s) = C (s E − A)⁻¹ B` of the descriptor system
`E x' = A x + B u`, `y = C x`. -/
def transferFunction [Fintype n] [DecidableEq n] (E A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix q n R) (s : R) : Matrix q m R :=
  C * (s • E - A)⁻¹ * B

theorem transferFunction_def [Fintype n] [DecidableEq n] (E A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    transferFunction E A B C s = C * (s • E - A)⁻¹ * B := (rfl)

/-- The transfer function of a descriptor system over a topological field is continuous
at each point where its pencil is invertible. -/
theorem continuousAt_transferFunction {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [Fintype n] [DecidableEq n] {E A : Matrix n n K}
    (B : Matrix n m K) (C : Matrix q n K) {s : K} (hk : IsUnit (s • E - A).det) :
    ContinuousAt (transferFunction E A B C) s := by
  have hc : Continuous fun z : K => z • E - A := by fun_prop
  have hi := continuousAt_matrix_inv (s • E - A)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hk.ne_zero)
  have hm : Continuous fun D : Matrix n n K => C * D * B := by fun_prop
  have hinv : ContinuousAt (fun z : K => (z • E - A)⁻¹) s :=
    hi.comp (f := fun z : K => z • E - A) hc.continuousAt
  exact hm.continuousAt.comp hinv

/-- The transfer function of the Petrov–Galerkin projection `(Wᵀ E V, Wᵀ A V, Wᵀ B, C V)` of a
descriptor system, with trial matrix `V` and test matrix `W`. The transpose `Wᵀ` is used, not the
conjugate transpose. -/
def reducedTransfer [Fintype n] [Fintype r] [DecidableEq r] (V W : Matrix n r R)
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (s : R) : Matrix q m R :=
  transferFunction (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s

theorem reducedTransfer_def [Fintype n] [Fintype r] [DecidableEq r] (V W : Matrix n r R)
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    reducedTransfer V W E A B C s =
      transferFunction (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s := (rfl)

/-- The reduced transfer function is `Hᵣ(s) = C V (Wᵀ (s E − A) V)⁻¹ Wᵀ B`. -/
theorem reducedTransfer_eq [Fintype n] [Fintype r] [DecidableEq r] (V W : Matrix n r R)
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    reducedTransfer V W E A B C s = C * V * (Wᵀ * (s • E - A) * V)⁻¹ * (Wᵀ * B) := by
  rw [reducedTransfer_def, transferFunction_def, smul_sub_mul_mul]

/-- Projecting with `V = W = 1` does not change the transfer function. -/
@[simp]
theorem reducedTransfer_one_one [Fintype n] [DecidableEq n] (E A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    reducedTransfer (1 : Matrix n n R) 1 E A B C s = transferFunction E A B C s := by
  simp [reducedTransfer_def]

/-- **Restricted system equivalence.** Replacing `(E, A, B, C)` by
`(X E T, X A T, X B, C T)` with invertible `X` and `T` does not change the transfer function,
whether or not the pencil is invertible at `s`. -/
theorem transferFunction_mul_mul [Fintype n] [DecidableEq n] {X T : Matrix n n R}
    (hX : IsUnit X.det) (hT : IsUnit T.det) (E A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix q n R) (s : R) :
    transferFunction (X * E * T) (X * A * T) (X * B) (C * T) s = transferFunction E A B C s := by
  rw [transferFunction_def, transferFunction_def, smul_sub_mul_mul, mul_inv_rev, mul_inv_rev]
  calc
    _ = C * (T * T⁻¹) * (s • E - A)⁻¹ * (X⁻¹ * X) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv T hT, nonsing_inv_mul X hX, Matrix.mul_one, Matrix.mul_one]

variable [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- **Right tangential interpolation.** If both pencils `s E − A` and `s Wᵀ E V − Wᵀ A V` are
invertible and `(s E − A)⁻¹ B b` lies in the range of `V`, then `H(s) b = Hᵣ(s) b`. There is no
other condition on `W`. -/
theorem transferFunction_mulVec_eq_of_mem_range (V W : Matrix n r R) (E A : Matrix n n R)
    [Fintype m] (B : Matrix n m R) (C : Matrix q n R) {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (b : m → R)
    (hV : (s • E - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range V.mulVecLin) :
    transferFunction E A B C s *ᵥ b = reducedTransfer V W E A B C s *ᵥ b := by
  obtain ⟨x, hx⟩ := hV
  rw [mulVecLin_apply] at hx
  have hB : B *ᵥ b = (s • E - A) *ᵥ (V *ᵥ x) := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  -- The reduced pencil maps `x` to `Wᵀ B b`.
  have hx' : (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ b) = x := by
    have h : (Wᵀ * B) *ᵥ b = (s • (Wᵀ * E * V) - Wᵀ * A * V) *ᵥ x := by
      rw [smul_sub_mul_mul, ← mulVec_mulVec, hB]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [h, mulVec_mulVec, nonsing_inv_mul _ hKr, one_mulVec]
  calc transferFunction E A B C s *ᵥ b
      = C *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ b)) := by
        simp only [transferFunction_def, mulVec_mulVec, Matrix.mul_assoc]
    _ = C *ᵥ (V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ b))) := by rw [hx', hx]
    _ = reducedTransfer V W E A B C s *ᵥ b := by
      simp only [reducedTransfer_def, transferFunction_def, mulVec_mulVec,
        Matrix.mul_assoc]

/-- **Left tangential interpolation.** If both pencils `s E − A` and `s Wᵀ E V − Wᵀ A V` are
invertible and `lᵀ C (s E − A)⁻¹` lies in the range of `W`, then `lᵀ H(s) = lᵀ Hᵣ(s)`. There is
no other condition on `V`. -/
theorem vecMul_transferFunction_eq_of_mem_range (V W : Matrix n r R) (E A : Matrix n n R)
    [Fintype q] (B : Matrix n m R) (C : Matrix q n R) {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (l : q → R)
    (hW : l ᵥ* (C * (s • E - A)⁻¹) ∈ LinearMap.range W.mulVecLin) :
    l ᵥ* transferFunction E A B C s = l ᵥ* reducedTransfer V W E A B C s := by
  obtain ⟨y, hy⟩ := hW
  rw [mulVecLin_apply, ← vecMul_transpose] at hy
  have hC : l ᵥ* C = (y ᵥ* Wᵀ) ᵥ* (s • E - A) := by
    rw [hy, vecMul_vecMul, Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.mul_one]
  -- The reduced pencil maps `y` to `lᵀ C V`.
  have hy' : (l ᵥ* (C * V)) ᵥ* (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ = y := by
    have h : l ᵥ* (C * V) = y ᵥ* (s • (Wᵀ * E * V) - Wᵀ * A * V) := by
      rw [smul_sub_mul_mul, ← vecMul_vecMul, hC]
      simp only [vecMul_vecMul, Matrix.mul_assoc]
    rw [h, vecMul_vecMul, mul_nonsing_inv _ hKr, vecMul_one]
  calc l ᵥ* transferFunction E A B C s
      = (l ᵥ* (C * (s • E - A)⁻¹)) ᵥ* B := by rw [transferFunction_def, vecMul_vecMul]
    _ = ((l ᵥ* (C * V)) ᵥ* (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹) ᵥ* (Wᵀ * B) := by
      rw [hy', ← hy, vecMul_vecMul]
    _ = l ᵥ* reducedTransfer V W E A B C s := by
      simp only [reducedTransfer_def, transferFunction_def, vecMul_vecMul, Matrix.mul_assoc]

/-- Suppose the full and reduced pencils are invertible at `s`. For any directions `b` and `l`
and trial coordinates `v`, the output error `lᵀ (H(s) − Hᵣ(s)) b` is the dot product of the
residual `B b − (s E − A) V v` with the dual error row `lᵀ (H_I(s) − Hᵣ_I(s))`, where
`H_I` and `Hᵣ_I` are the full and reduced transfer functions with `B` replaced by `I`. -/
theorem transferFunction_sub_reducedTransfer_eq_dotProduct
    [Fintype m] [Fintype q] (V W : Matrix n r R) (E A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix q n R)
    {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (b : m → R) (l : q → R) (v : r → R) :
    l ⬝ᵥ (transferFunction E A B C s *ᵥ b) - l ⬝ᵥ (reducedTransfer V W E A B C s *ᵥ b) =
      (B *ᵥ b - (s • E - A) *ᵥ (V *ᵥ v)) ⬝ᵥ
        (l ᵥ* transferFunction E A 1 C s - l ᵥ* reducedTransfer V W E A 1 C s) := by
  let z := (s • E - A) *ᵥ (V *ᵥ v)
  have hz : (s • E - A)⁻¹ *ᵥ ((1 : Matrix n n R) *ᵥ z) ∈ LinearMap.range V.mulVecLin := by
    refine ⟨v, ?_⟩
    simp only [mulVecLin_apply, one_mulVec, z, nonsing_inv_mulVec_mulVec hK]
  have he := transferFunction_mulVec_eq_of_mem_range V W E A 1 C hK hKr z hz
  rw [dotProduct_comm (B *ᵥ b - z)]
  simp only [dotProduct_sub, sub_dotProduct, ← dotProduct_mulVec, he, sub_self, sub_zero]
  simp only [reducedTransfer_def, transferFunction_def, Matrix.mul_one, ← mulVec_mulVec]

end Matrix
