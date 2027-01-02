/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.NewtonSchulz
public import TauCeti.Analysis.Matrix.Polar.Rectangular
public import TauCeti.LinearAlgebra.Matrix.NewtonSchulz
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Odd polynomial iterations of Newton–Schulz type on matrices

For real coefficients `c₀, …, cₖ₋₁`, the **odd polynomial step** on a rectangular real or complex
matrix `X` is

`Matrix.oddStep c X = ∑ⱼ cⱼ X (Xᴴ X)ʲ = ∑ⱼ cⱼ (X Xᴴ)ʲ X`.

With three coefficients `(a, b, c)` it is `a X + b (X Xᴴ) X + c (X Xᴴ)² X`, the form in which the
Muon optimizer evaluates its quintic step. The cubic and quintic Newton–Schulz iterations for the
polar factor and Muon's step are the coefficients `TauCeti.cubicCoeffs`,
`TauCeti.quinticCoeffs` and `TauCeti.muonCoeffs`.

The matrix step is the odd polynomial step `TauCeti.oddStep` of the Euclidean linear map
`Matrix.toEuclideanLin X` (`Matrix.toEuclideanLin_oddStep`), so the spectral form of the
iteration transfers to matrices. Write `U` for the canonical polar factor `Matrix.polarFactor X`
and `p = TauCeti.oddScalar c` for the scalar polynomial `t ↦ ∑ⱼ cⱼ t^(2j+1)`. Then

`(oddStep c)^[i] X = U p^[i](√(Xᴴ X))`,

where the function `t ↦ p^[i](√t)` of the Gram matrix `Xᴴ X` is taken with Mathlib's continuous
functional calculus of Hermitian matrices. The Gram matrix of the `i`-th iterate is
`(p^[i](√t))²` of `Xᴴ X`, so its singular values are the values `|p^[i](σⱼ)|` at the singular
values `σⱼ` of `X`; and when `p^[i]` is positive at every nonzero singular value of `X`, the
iterate has the same polar factor as `X`. Thus convergence of the matrix iteration to the polar
factor is a question about the scalar orbits of the singular values, which
`TauCeti.Analysis.SpecialFunctions.NewtonSchulz` studies.

## Main definitions

* `Matrix.oddStep c X`: the odd polynomial step `∑ⱼ cⱼ X (Xᴴ X)ʲ` on matrices.
* `Matrix.muonDirection k A`: `k` Muon steps starting from the Frobenius normalization of `A`.

## Main statements

* `Matrix.toEuclideanLin_oddStep`, `Matrix.toEuclideanLin_oddStep_iterate`: the matrix step and
  its iterates are the odd polynomial step and iterates of the Euclidean linear map.
* `Matrix.oddStep_eq_sum_pow_mul`: `oddStep c X = ∑ⱼ cⱼ (X Xᴴ)ʲ X`.
* `Matrix.oddStep_fin_three`: the three-term form `a X + b (X Xᴴ) X + c (X Xᴴ)² X`.
* `Matrix.oddStep_cubicCoeffs`: over `ℝ`, the cubic step is `Matrix.newtonSchulz`.
* `Matrix.oddStep_iterate_eq_polarFactor_mul_cfc`: the spectral form `U p^[i](√(Xᴴ X))` of the
  iterates.
* `Matrix.conjTranspose_oddStep_iterate_mul_self`: the Gram matrix `(p^[i](√t))²` of `Xᴴ X` of
  the iterates.
* `Matrix.polarFactor_oddStep_iterate`: the iterates keep the polar factor when `p^[i]` is
  positive at the nonzero singular values.
* `Matrix.polarFactor_newtonSchulz_iterate`, `Matrix.opNorm_newtonSchulz_iterate_le_one`: over
  `ℝ`, the iterates of `Matrix.newtonSchulz` keep the polar factor if every singular value is
  below `√3`, and are contractions after the first step if the operator norm is at most `2`.
* `Matrix.newtonSchulz_iterate_mulVec_injective_iff`: if every singular value is below `√3`, the
  Newton–Schulz iterates keep full column rank.
* `Matrix.not_newtonSchulz_iterate_mulVec_injective_of_singularValues_eq_sqrt_three`: the bound
  `√3` is sharp, because a singular value `√3` makes every Newton–Schulz iterate after at least
  one step lose column rank.
* `Matrix.polarFactor_muonDirection`, `Matrix.opNorm_muonDirection_le`: every Muon direction
  keeps the polar factor and has spectral norm at most `5/4`.
* `Matrix.opNorm_muonDirection_five_sub_polarFactor_le`,
  `Matrix.mul_nuclear_le_re_trace_conjTranspose_mul_muonDirection_five`: if every nonzero
  singular value is at least `‖A‖_F / 270`, five steps give spectral error at most `8/25`
  and a real trace pairing of at least `(17/25) ‖A‖₁`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Appendix A, for the spectral form of the cubic iteration on invertible
  matrices.
* K. Jordan et al., *Muon: an optimizer for hidden layers in neural networks*, 2024,
  <https://kellerjordan.github.io/posts/muon/>, section *Proving that NS iteration
  orthogonalizes the update*, for the form `a X + b (X Xᴴ) X + c (X Xᴴ)² X` of the step.
* A prior formalization of the spectral form for invertible square real matrices, in singular
  value decomposition coordinates, is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/SpectralForm.lean`, BSD-3 licensed).
-/

public section

noncomputable section

namespace Matrix

open TauCeti (oddScalar)

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The **odd polynomial step** `X ↦ ∑ⱼ cⱼ X (Xᴴ X)ʲ` on matrices, with real coefficients
`c₀, …, cₖ₋₁`. It is the odd polynomial step `TauCeti.oddStep` of the Euclidean linear map of
`X` (`Matrix.toEuclideanLin_oddStep`). -/
def oddStep {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  ∑ j, (c j : 𝕜) • (X * (Xᴴ * X) ^ (j : ℕ))

/-- The defining formula of `Matrix.oddStep`. -/
theorem oddStep_def {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    oddStep c X = ∑ j, (c j : 𝕜) • (X * (Xᴴ * X) ^ (j : ℕ)) :=
  (rfl)

/-- The matrix odd polynomial step is the odd polynomial step of the Euclidean linear map. -/
@[simp]
theorem toEuclideanLin_oddStep {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    toEuclideanLin (oddStep c X) = TauCeti.oddStep c (toEuclideanLin X) := by
  simp only [oddStep_def, TauCeti.oddStep_def, map_sum, map_smul, toLpLin_mul_same, toLpLin_pow,
    toEuclideanLin_conjTranspose_mul]

/-- The iterates of the matrix odd polynomial step are the iterates of the odd polynomial step
of the Euclidean linear map. -/
theorem toEuclideanLin_oddStep_iterate {k : ℕ} (c : Fin k → ℝ) (i : ℕ) (X : Matrix m n 𝕜) :
    toEuclideanLin ((oddStep c)^[i] X) = (TauCeti.oddStep c)^[i] (toEuclideanLin X) :=
  Function.Semiconj.iterate_right (fun Y ↦ toEuclideanLin_oddStep c Y) i X

/-- The odd polynomial step fixes the zero matrix. -/
@[simp]
theorem oddStep_zero {k : ℕ} (c : Fin k → ℝ) : oddStep c (0 : Matrix m n 𝕜) = 0 :=
  toEuclideanLin.injective <| by simp

/-- The odd polynomial step is an odd function of the matrix. -/
@[simp]
theorem oddStep_neg {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    oddStep c (-X) = -oddStep c X :=
  toEuclideanLin.injective <| by simp

/-- The odd polynomial step in the form `∑ⱼ cⱼ (X Xᴴ)ʲ X`, with the powers of the row Gram
matrix `X Xᴴ` on the left. -/
theorem oddStep_eq_sum_pow_mul [DecidableEq m] {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    oddStep c X = ∑ j, (c j : 𝕜) • ((X * Xᴴ) ^ (j : ℕ) * X) :=
  toEuclideanLin.injective <| by
    simp only [toEuclideanLin_oddStep, TauCeti.oddStep_eq_sum_pow_comp, map_sum, map_smul,
      toLpLin_mul_same, toLpLin_pow, toEuclideanLin_conjTranspose_eq_adjoint]

/-- The three-term form `a X + b (X Xᴴ) X + c (X Xᴴ)² X` of an odd polynomial step with three
coefficients, such as the quintic Newton–Schulz step and Muon's step. -/
theorem oddStep_fin_three (c : Fin 3 → ℝ) (X : Matrix m n 𝕜) :
    oddStep c X = (c 0 : 𝕜) • X + (c 1 : 𝕜) • (X * Xᴴ * X) +
      (c 2 : 𝕜) • (X * Xᴴ * (X * Xᴴ) * X) := by
  classical
  simp [oddStep_eq_sum_pow_mul, Fin.sum_univ_three, pow_two, add_assoc]

/-! ### The spectral form -/

/-- **Spectral form of the odd polynomial iteration on matrices:**
`(oddStep c)^[i] X = U p^[i](√(Xᴴ X))`, where `U` is the canonical polar factor of `X`,
`p = oddScalar c`, and the function `t ↦ p^[i](√t)` of the Gram matrix `Xᴴ X` is taken with the
continuous functional calculus. -/
theorem oddStep_iterate_eq_polarFactor_mul_cfc {k : ℕ} (c : Fin k → ℝ) (i : ℕ)
    (X : Matrix m n 𝕜) :
    (oddStep c)^[i] X = X.polarFactor * cfc (fun t ↦ (oddScalar c)^[i] √t) (Xᴴ * X) := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_oddStep_iterate, TauCeti.oddStep_iterate_eq_polarFactor_comp_cfc,
    toLpLin_mul_same, toEuclideanLin_polarFactor,
    toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self]

/-- **The Gram matrix of the odd polynomial iterates.** The Gram matrix of the `i`-th iterate is
the function `t ↦ (p^[i](√t))²` of the Gram matrix `Xᴴ X`, for `p = oddScalar c`. So the
singular values of the iterate are the values `|p^[i](σⱼ)|` at the singular values `σⱼ`
of `X`. -/
theorem conjTranspose_oddStep_iterate_mul_self {k : ℕ} (c : Fin k → ℝ) (i : ℕ)
    (X : Matrix m n 𝕜) :
    ((oddStep c)^[i] X)ᴴ * (oddStep c)^[i] X =
      cfc (fun t ↦ ((oddScalar c)^[i] √t) ^ 2) (Xᴴ * X) := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_mul, toEuclideanLin_oddStep_iterate,
    TauCeti.oddStep_iterate_eq_polarFactor_comp_cfc,
    LinearMap.adjoint_comp_self_polarFactor_comp_cfc _
      (Function.iterate_fixed (TauCeti.oddScalar_zero c) i),
    ← toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self]
  simp only [Pi.pow_apply]

/-- If the scalar iterate `p^[i]` is positive at every nonzero singular value of `X`, for
`p = oddScalar c`, then the `i`-th odd polynomial iterate of `X` has the same polar factor
as `X`. -/
theorem polarFactor_oddStep_iterate {k : ℕ} (c : Fin k → ℝ) (i : ℕ) (X : Matrix m n 𝕜)
    (h : ∀ j, (toEuclideanLin X).singularValues j ≠ 0 →
      0 < (oddScalar c)^[i] ((toEuclideanLin X).singularValues j)) :
    ((oddStep c)^[i] X).polarFactor = X.polarFactor :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_polarFactor, toEuclideanLin_oddStep_iterate,
      TauCeti.polarFactor_oddStep_iterate c i _ h, toEuclideanLin_polarFactor]

/-- Over `ℝ`, the odd polynomial step with the cubic coefficients `(3/2, -1/2)` is the
Newton–Schulz step `A ↦ ½ A (3 - Aᵀ A)`. So the spectral form of the odd polynomial
iterates describes the iterates of `Matrix.newtonSchulz`. -/
theorem oddStep_cubicCoeffs :
    (oddStep TauCeti.cubicCoeffs : Matrix m n ℝ → Matrix m n ℝ) = newtonSchulz := by
  ext1 A
  rw [newtonSchulz_eq_add_half_defect, oddStep_def, Fin.sum_univ_two, TauCeti.cubicCoeffs_def]
  simp [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, smul_sub]
  module

/-- **The Newton–Schulz iterates keep the polar factor.** If every singular value of the real
matrix `A` is below `√3`, every Newton–Schulz iterate of `A` has the same polar factor as `A`. -/
theorem polarFactor_newtonSchulz_iterate (A : Matrix m n ℝ)
    (h : ∀ i, (toEuclideanLin A).singularValues i < √3) (k : ℕ) :
    (newtonSchulz^[k] A).polarFactor = A.polarFactor :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_polarFactor, ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
      LinearMap.polarFactor_oddStep_cubicCoeffs_iterate _ h, toEuclideanLin_polarFactor]

/-- If every singular value of the real matrix `A` is below `√3`, every Newton–Schulz iterate of
`A` has full column rank exactly when `A` has. -/
theorem newtonSchulz_iterate_mulVec_injective_iff (A : Matrix m n ℝ)
    (h : ∀ i, (toEuclideanLin A).singularValues i < √3) (k : ℕ) :
    Function.Injective (newtonSchulz^[k] A).mulVec ↔ Function.Injective A.mulVec := by
  rw [← injective_toEuclideanLin_iff, ← injective_toEuclideanLin_iff, ← LinearMap.ker_eq_bot,
    ← LinearMap.ker_eq_bot, ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
    LinearMap.ker_oddStep_cubicCoeffs_iterate _ h]

/-- If a real matrix `A` has the singular value `√3`, for instance if its operator norm is `√3`,
then no Newton–Schulz iterate of `A` after at least one step has full column rank. So the bound
`√3` of `Matrix.newtonSchulz_iterate_mulVec_injective_iff` is sharp. -/
theorem not_newtonSchulz_iterate_mulVec_injective_of_singularValues_eq_sqrt_three
    {A : Matrix m n ℝ} {i : ℕ} (hi : (toEuclideanLin A).singularValues i = √3) {k : ℕ}
    (hk : k ≠ 0) :
    ¬ Function.Injective (newtonSchulz^[k] A).mulVec := by
  rw [← injective_toEuclideanLin_iff, ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate]
  exact (toEuclideanLin A).not_injective_oddStep_cubicCoeffs_iterate_of_singularValues_eq_sqrt_three
    hi hk

/-- **The Newton–Schulz iterates are contractions.** If the real matrix `A` has Euclidean operator
norm at most `2`, then for `k ≥ 1` the `k`-th Newton–Schulz iterate of `A` has Euclidean operator
norm at most `1`. -/
theorem opNorm_newtonSchulz_iterate_le_one {A : Matrix m n ℝ}
    (hA : ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] A)).toContinuousLinearMap‖ ≤ 1 := by
  rw [← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] at hA ⊢
  rw [← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate]
  exact TauCeti.opNorm_oddStep_cubicCoeffs_iterate_le_one hA hk

/-! ### Muon directions -/

section Muon

open scoped Matrix.Norms.Frobenius

/-- The **Muon direction** after `k` quintic steps from the Frobenius normalization of `A`. -/
def muonDirection (k : ℕ) (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  (oddStep TauCeti.muonCoeffs)^[k] (((‖A‖⁻¹ : ℝ) : 𝕜) • A)

/-- The defining formula for the matrix Muon direction. -/
theorem muonDirection_def (k : ℕ) (A : Matrix m n 𝕜) :
    muonDirection k A = (oddStep TauCeti.muonCoeffs)^[k] (((‖A‖⁻¹ : ℝ) : 𝕜) • A) :=
  (rfl)

/-- The Euclidean linear map of the matrix Muon direction is the operator Muon direction. -/
@[simp]
theorem toEuclideanLin_muonDirection (k : ℕ) (A : Matrix m n 𝕜) :
    (muonDirection k A).toEuclideanLin = TauCeti.muonDirection k A.toEuclideanLin := by
  rw [muonDirection_def, toEuclideanLin_oddStep_iterate, map_smul, TauCeti.muonDirection_def,
    frobenius_toEuclideanLin]

end Muon

/-- The Muon direction of the zero matrix is zero. -/
@[simp]
theorem muonDirection_zero (k : ℕ) : muonDirection k (0 : Matrix m n 𝕜) = 0 :=
  toEuclideanLin.injective <| by simp

/-- Positive real scaling leaves the Muon direction unchanged. -/
theorem muonDirection_ofReal_smul (k : ℕ) {t : ℝ} (ht : 0 < t) (A : Matrix m n 𝕜) :
    muonDirection k ((t : 𝕜) • A) = muonDirection k A :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_muonDirection, map_smul, TauCeti.muonDirection_ofReal_smul k ht,
      toEuclideanLin_muonDirection]

/-- Every Muon direction has the same polar factor as its input. -/
theorem polarFactor_muonDirection (k : ℕ) (A : Matrix m n 𝕜) :
    (muonDirection k A).polarFactor = A.polarFactor :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_polarFactor, toEuclideanLin_muonDirection,
      TauCeti.polarFactor_muonDirection, toEuclideanLin_polarFactor]

open scoped Matrix.Norms.L2Operator

/-- The spectral norm of every Muon direction is at most `5/4`. -/
theorem opNorm_muonDirection_le (k : ℕ) (A : Matrix m n 𝕜) :
    ‖muonDirection k A‖ ≤ 5 / 4 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_muonDirection]
  exact TauCeti.opNorm_muonDirection_le k A.toEuclideanLin

/-- Five Muon steps approximate the polar factor to spectral error `8/25` if every nonzero
singular value is at least `‖A‖_F / 270`. -/
theorem opNorm_muonDirection_five_sub_polarFactor_le {A : Matrix m n 𝕜}
    (hA : ∀ i, A.toEuclideanLin.singularValues i ≠ 0 →
      (open scoped Matrix.Norms.Frobenius in ‖A‖) / 270 ≤ A.toEuclideanLin.singularValues i) :
    ‖muonDirection 5 A - A.polarFactor‖ ≤ 8 / 25 := by
  rw [← opNorm_toEuclideanLin, map_sub, toEuclideanLin_muonDirection, toEuclideanLin_polarFactor]
  exact TauCeti.opNorm_muonDirection_five_sub_polarFactor_le (by
    rwa [frobenius_toEuclideanLin])

/-- Five Muon steps capture at least `17/25` of the nuclear norm in the real trace pairing
if every nonzero singular value is at least `‖A‖_F / 270`. -/
theorem mul_nuclear_le_re_trace_conjTranspose_mul_muonDirection_five {A : Matrix m n 𝕜}
    (hA : ∀ i, A.toEuclideanLin.singularValues i ≠ 0 →
      (open scoped Matrix.Norms.Frobenius in ‖A‖) / 270 ≤ A.toEuclideanLin.singularValues i) :
    17 / 25 * TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜
      (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin ≤
        RCLike.re (Aᴴ * muonDirection 5 A).trace := by
  rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin_muonDirection]
  rw [← LinearMap.traceInner_def]
  apply TauCeti.mul_nuclear_le_traceInner_muonDirection_five
  rwa [frobenius_toEuclideanLin]

end Matrix
