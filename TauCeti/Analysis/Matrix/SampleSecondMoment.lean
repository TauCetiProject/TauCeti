/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# The empirical second-moment matrix

For a finite sample `v : ι → n → 𝕜` of vectors over `ℝ` or `ℂ`, the uncentered empirical
second-moment matrix is

`M̂ = r⁻¹ ∑ᵢ vᵢ vᵢᴴ`, with entries `M̂ₖₗ = r⁻¹ ∑ᵢ vᵢₖ conj (vᵢₗ)`,

where `r = card ι`. It is the mean (`TauCeti.finiteMean`) of the rank-one matrices `vᵢ vᵢᴴ`,
so it is Hermitian and positive semidefinite. Evaluated on random samples it is the natural
estimator of a population second-moment matrix `E[V Vᴴ]`; each of its entries is a sample mean of
products of coordinates, which is what makes the second-moment bounds for sample means apply to it
entry by entry.

## Main declarations

* `TauCeti.sampleSecondMoment`: the empirical second-moment matrix of a finite sample.
* `TauCeti.sampleSecondMoment_apply`: its entries are sample means of coordinate products.
* `TauCeti.isHermitian_sampleSecondMoment`, `TauCeti.posSemidef_sampleSecondMoment`: it is
  Hermitian, and positive semidefinite in finite dimension.
* `TauCeti.sampleSecondMoment_eq_inv_smul_transpose_mul`: it is the normalized Gram matrix
  `r⁻¹ Vᵀ conj V` of the matrix `V` whose rows are the samples.
* `Matrix.sampleCovariance`: the sample covariance matrix `X Xᴴ / n` of a `p × n` data matrix, whose
  columns are the samples; `Matrix.sampleCovariance_eq_sampleSecondMoment` identifies it with the
  empirical second-moment matrix of the columns, and `Matrix.isHermitian_sampleCovariance` and
  `Matrix.posSemidef_sampleCovariance` give Hermitian and positive semidefinite.
* `Matrix.re_trace_sampleCovariance`: its real trace is the column-normalized sum of squared
  entry norms.
* `Matrix.trace_sampleCovariance_mul`: the trace of `S M`, for the sample covariance `S` and any
  matrix `M`, is the average over the columns `xₖ` of the quadratic forms `xₖᴴ M xₖ`.
* `Matrix.exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul`: a unit eigenvector `e`
  of the sample covariance for an eigenvalue `μ > 0` gives a unit eigenvector `f` of the companion
  `Xᴴ X / n` with `X f = √(n μ) e`.
* `Matrix.sampleCovariance_updateCol_zero_add`: zeroing the `k`-th column removes exactly the
  rank-one term `n⁻¹ xₖ xₖᴴ`, so the leave-one-out matrix depends only on the other columns.
* `Matrix.trace_pow_sampleCovariance_eq_sum_prod`: the trace-word expansion of its moments, a sum
  over closed walks alternating between row and column indices.
* `Matrix.sampleCovariance_smul`: scaling the data scales the covariance quadratically.
* `Matrix.sampleCovariance_mul`: the sample covariance of `A X` is `A S Aᴴ`, where `S` is that
  of `X`.
* `Matrix.map_mul_conjTranspose_map` and `Matrix.sampleCovariance_map_mul_of`: applying a real
  star-algebra homomorphism entrywise commutes with `A Aᴴ` and with the sample covariance of `A X`.
* `Matrix.sampleCovariance_sub_colMean`: empirical centering subtracts the outer product of the
  empirical mean, including for an empty sample.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §4.7: the sample covariance matrix.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {𝕜 ι n : Type*} [RCLike 𝕜] [Fintype ι]

/-- The uncentered empirical second-moment matrix `r⁻¹ ∑ᵢ vᵢ vᵢᴴ` of a finite sample
`v : ι → n → 𝕜`, where `r = card ι`: the mean of the rank-one matrices `vᵢ vᵢᴴ`. The empty sample
has second-moment matrix `0`. -/
noncomputable def sampleSecondMoment (v : ι → n → 𝕜) : Matrix n n 𝕜 :=
  finiteMean 𝕜 fun i ↦ vecMulVec (v i) (star (v i))

theorem sampleSecondMoment_def (v : ι → n → 𝕜) :
    sampleSecondMoment v = finiteMean 𝕜 fun i ↦ vecMulVec (v i) (star (v i)) :=
  (rfl)

/-- The `(k, l)` entry of the empirical second-moment matrix is the sample mean of the products
`vᵢₖ conj (vᵢₗ)`. -/
@[simp]
theorem sampleSecondMoment_apply (v : ι → n → 𝕜) (k l : n) :
    sampleSecondMoment v k l = finiteMean 𝕜 fun i ↦ v i k * star (v i l) := by
  simp [sampleSecondMoment_def, finiteMean_eq_inv_smul_sum, Matrix.sum_apply, vecMulVec_apply]

/-- The empirical second-moment matrix is Hermitian. -/
theorem isHermitian_sampleSecondMoment (v : ι → n → 𝕜) : (sampleSecondMoment v).IsHermitian :=
  IsHermitian.ext fun k l ↦ by
    simp [finiteMean_eq_inv_smul_sum, star_sum, mul_comm]

/-- The empirical second-moment matrix is positive semidefinite. -/
theorem posSemidef_sampleSecondMoment [Finite n] (v : ι → n → 𝕜) :
    (sampleSecondMoment v).PosSemidef := by
  have := Fintype.ofFinite n
  rw [sampleSecondMoment_def, finiteMean_eq_inv_smul_sum]
  exact (posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self_star (v i)).smul (by positivity)

/-- The empirical second-moment matrix of the rows of `Matrix.of v` is its normalized Gram
matrix: `r⁻¹ ∑ᵢ vᵢ vᵢᴴ = r⁻¹ Vᵀ conj V` with `V = Matrix.of v` and `r = card ι`. Over `ℝ` the
right side is `r⁻¹ Vᵀ V`. -/
theorem sampleSecondMoment_eq_inv_smul_transpose_mul (v : ι → n → 𝕜) :
    sampleSecondMoment v =
      (Fintype.card ι : 𝕜)⁻¹ • ((Matrix.of v)ᵀ * (Matrix.of v).map star) := by
  ext k l
  simp [finiteMean_eq_inv_smul_sum, Matrix.mul_apply]

end TauCeti

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {p n : Type*} [Fintype n]

/-- The sample covariance matrix `X Xᴴ / n` of a `p × n` data matrix `X`, with the `n` columns
as samples. When `n` is empty it is `0`. -/
noncomputable def sampleCovariance (X : Matrix p n 𝕜) : Matrix p p 𝕜 :=
  (1 / (Fintype.card n : ℝ)) • (X * Xᴴ)

theorem sampleCovariance_def (X : Matrix p n 𝕜) :
    sampleCovariance X = (1 / (Fintype.card n : ℝ)) • (X * Xᴴ) :=
  (rfl)

/-- The `(i, j)` entry of the sample covariance matrix. -/
@[simp]
theorem sampleCovariance_apply (X : Matrix p n 𝕜) (i j : p) :
    sampleCovariance X i j = (1 / (Fintype.card n : ℝ)) • ∑ k, X i k * star (X j k) := by
  simp [sampleCovariance_def, Matrix.mul_apply]

/-- A real star-algebra homomorphism commutes with sample covariance. -/
@[simp]
theorem sampleCovariance_map {𝕜' : Type*} [RCLike 𝕜'] (X : Matrix p n 𝕜)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') :
    sampleCovariance (X.map f) = (sampleCovariance X).map f := by
  ext i j
  simp only [sampleCovariance_apply, Matrix.map_apply, RCLike.real_smul_eq_coe_mul,
    map_mul, map_sum, map_star]
  congr 1
  simpa only [RCLike.algebraMap_eq_ofReal, StarAlgHom.coe_toAlgHom] using
    (f.toAlgHom.commutes (1 / (Fintype.card n : ℝ))).symm

/-- A real star-algebra homomorphism commutes with `A ↦ A * Aᴴ`. -/
theorem map_mul_conjTranspose_map {𝕜' : Type*} [RCLike 𝕜'] (A : Matrix p n 𝕜) (f : 𝕜 →⋆ₐ[ℝ] 𝕜') :
    A.map f * (A.map f)ᴴ = (A * Aᴴ).map f := by
  rw [Matrix.map_mul, conjTranspose_map _ (map_star f)]

/-- A real star-algebra homomorphism commutes with the sample covariance of `A * X`, where `X` is
given by its entries. -/
theorem sampleCovariance_map_mul_of {𝕜' : Type*} [RCLike 𝕜'] {m : Type*} [Fintype m]
    (A : Matrix p m 𝕜) (x : m → n → 𝕜) (f : 𝕜 →⋆ₐ[ℝ] 𝕜') :
    sampleCovariance (A.map f * of fun i j ↦ f (x i j)) = (sampleCovariance (A * of x)).map f := by
  have h : (of fun i j ↦ f (x i j)) = (of x).map f := by
    ext i j
    rw [map_apply, of_apply, of_apply]
  rw [h, ← Matrix.map_mul, sampleCovariance_map]

/-- The real trace of a sample covariance matrix is the column-normalized sum of squared entry
norms. This holds for empty index types, with the usual zero conventions. -/
theorem re_trace_sampleCovariance [Fintype p] (X : Matrix p n 𝕜) :
    RCLike.re (sampleCovariance X).trace =
      (1 / (Fintype.card n : ℝ)) * ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [sampleCovariance_def, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul]
  congr 1
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, RCLike.mul_conj]

/-- **Trace-word expansion of sample covariance moments.** For `k ≠ 0`, the trace of the `k`th
power of the sample covariance matrix of a `p × n` matrix `X` is `(card n)⁻ᵏ` times the sum, over
all pairs of sequences `i : Fin k → p` and `j : Fin k → n`, of the products
`∏ₜ X (i t) (j t) * conj (X (i (t + 1)) (j t))`, the indices of `i` being read cyclically. -/
theorem trace_pow_sampleCovariance_eq_sum_prod [Fintype p] [DecidableEq p] (X : Matrix p n 𝕜)
    {k : ℕ} (hk : k ≠ 0) :
    (sampleCovariance X ^ k).trace = (Fintype.card n : 𝕜)⁻¹ ^ k *
      ∑ i : Fin k → p, ∑ j : Fin k → n,
        ∏ t, X (i t) (j t) * star (X (i (finRotate k t)) (j t)) := by
  rw [sampleCovariance_def, smul_pow, trace_smul, trace_mul_pow_eq_sum_prod _ _ hk,
    RCLike.real_smul_eq_coe_mul]
  simp

/-- The sample covariance matrix of `X` is the empirical second-moment matrix of its columns. -/
theorem sampleCovariance_eq_sampleSecondMoment (X : Matrix p n 𝕜) :
    sampleCovariance X = TauCeti.sampleSecondMoment (fun k i ↦ X i k) := by
  ext i j
  simp [TauCeti.finiteMean_eq_inv_smul_sum, RCLike.real_smul_eq_coe_mul]

/-- The trace of `S M`, where `S` is the sample covariance of `X`, is the average over the columns
`xₖ` of `X` of the quadratic forms `xₖᴴ M xₖ`. -/
theorem trace_sampleCovariance_mul [Fintype p] (X : Matrix p n 𝕜) (M : Matrix p p 𝕜) :
    (sampleCovariance X * M).trace =
      ∑ k, (Fintype.card n : 𝕜)⁻¹ * (star (X.col k) ⬝ᵥ (M *ᵥ X.col k)) := by
  rw [sampleCovariance_eq_sampleSecondMoment, TauCeti.sampleSecondMoment_def,
    TauCeti.finiteMean_eq_inv_smul_sum, smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum,
    smul_eq_mul, Finset.mul_sum]
  simp only [col_apply', vecMulVec_mul, trace_vecMulVec, dotProduct_comm (fun i ↦ X i _),
    ← dotProduct_mulVec]

/-- The sample covariance matrix is Hermitian. -/
theorem isHermitian_sampleCovariance (X : Matrix p n 𝕜) : (sampleCovariance X).IsHermitian := by
  rw [sampleCovariance_eq_sampleSecondMoment]
  exact TauCeti.isHermitian_sampleSecondMoment _

/-- The sample covariance matrix is positive semidefinite. -/
theorem posSemidef_sampleCovariance [Finite p] (X : Matrix p n 𝕜) :
    (sampleCovariance X).PosSemidef := by
  rw [sampleCovariance_eq_sampleSecondMoment]
  exact TauCeti.posSemidef_sampleSecondMoment _

/-- If `r² = N μ`, then `v / N = μ w` says `v = r (r w)`. -/
private lemma one_div_smul_eq_ofReal_smul_iff {ι : Type*} {v w : ι → 𝕜} {N μ r : ℝ} (hN : 0 < N)
    (hr : r * r = N * μ) : (1 / N) • v = (μ : 𝕜) • w ↔ v = (r : 𝕜) • (r : 𝕜) • w := by
  rw [one_div, inv_smul_eq_iff₀ hN.ne', RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
    smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, hr]

/-- **Companion eigenvectors.** If `e` is a unit eigenvector of the sample covariance `X Xᴴ / n` for
an eigenvalue `μ > 0`, then the companion `Xᴴ X / n` has a unit eigenvector `f` for `μ` with
`X f = √(n μ) e`, namely `f = Xᴴ e / √(n μ)`. -/
theorem exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul [Fintype p]
    (X : Matrix p n 𝕜) {e : p → 𝕜} {μ : ℝ} (hμ : 0 < μ)
    (he : sampleCovariance X *ᵥ e = (μ : 𝕜) • e) (he₁ : star e ⬝ᵥ e = 1) :
    ∃ f : n → 𝕜, ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)) *ᵥ f = (μ : 𝕜) • f ∧
      star f ⬝ᵥ f = 1 ∧ X *ᵥ f = ((√(Fintype.card n * μ) : ℝ) : 𝕜) • e := by
  -- The sample is nonempty, since otherwise the covariance vanishes.
  have hn : 0 < (Fintype.card n : ℝ) := by
    rcases isEmpty_or_nonempty n with hn | hn
    · have he0 : (μ : 𝕜) • e = 0 := by
        rw [← he, sampleCovariance_def]
        simp
      simp [(smul_eq_zero.1 he0).resolve_left (RCLike.ofReal_ne_zero.2 hμ.ne')] at he₁
    · exact_mod_cast Fintype.card_pos
  set r : ℝ := √(Fintype.card n * μ)
  have hr0 : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hr2 : r * r = Fintype.card n * μ := Real.mul_self_sqrt (by positivity)
  obtain ⟨f, hf⟩ : ∃ f : n → 𝕜, Xᴴ *ᵥ e = (r : 𝕜) • f := ⟨(r : 𝕜)⁻¹ • Xᴴ *ᵥ e, by simp [hr0]⟩
  have hXf : X *ᵥ f = (r : 𝕜) • e := by
    rw [sampleCovariance_def, smul_mulVec, one_div_smul_eq_ofReal_smul_iff hn hr2,
      ← mulVec_mulVec, hf, mulVec_smul] at he
    exact smul_right_injective _ hr0 he
  refine ⟨f, ?_, ?_, hXf⟩
  · rw [smul_mulVec, one_div_smul_eq_ofReal_smul_iff hn hr2, ← mulVec_mulVec, hXf, mulVec_smul, hf]
  · have h : (r : 𝕜) * (star f ⬝ᵥ f) = r * 1 := by
      calc (r : 𝕜) * (star f ⬝ᵥ f) = star (Xᴴ *ᵥ e) ⬝ᵥ f := by
            simp [hf, RCLike.real_smul_eq_coe_mul]
        _ = star e ⬝ᵥ X *ᵥ f := by simp [star_mulVec, dotProduct_mulVec]
        _ = r * 1 := by rw [hXf, dotProduct_smul, he₁, smul_eq_mul]
    exact mul_left_cancel₀ hr0 h

/-- Zeroing the `k`-th column of `X` removes exactly the rank-one term `n⁻¹ xₖ xₖᴴ` of the column
`xₖ = X.col k` from the sample covariance, keeping the normalization by `n = card n`. -/
theorem sampleCovariance_updateCol_zero_add [DecidableEq n] (X : Matrix p n 𝕜) (k : n) :
    sampleCovariance (X.updateCol k 0) +
        (1 / (Fintype.card n : ℝ)) • vecMulVec (X.col k) (star (X.col k)) =
      sampleCovariance X := by
  have h : X.updateCol k 0 * (X.updateCol k 0)ᴴ + vecMulVec (X.col k) (star (X.col k)) =
      X * Xᴴ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
      col_apply, Pi.star_apply]
    simp [updateCol_apply, apply_ite, Finset.sum_ite, Finset.filter_ne']
  rw [sampleCovariance_def, sampleCovariance_def, ← h, smul_add]

/-- Scaling the data scales its covariance by the scalar times its conjugate. -/
@[simp]
theorem sampleCovariance_smul (X : Matrix p n 𝕜) (c : 𝕜) :
    sampleCovariance (c • X) = (c * star c) • sampleCovariance X := by
  simp only [sampleCovariance_def, conjTranspose_smul, smul_mul, Matrix.mul_smul]
  rw [smul_smul (star c) c, mul_comm (star c) c,
    smul_comm (1 / (Fintype.card n : ℝ)) (c * star c)]

/-- Multiplying the data on the left by `A` sandwiches the sample covariance between `A` and
`Aᴴ`. -/
theorem sampleCovariance_mul {m : Type*} [Fintype m] (A : Matrix p m 𝕜) (X : Matrix m n 𝕜) :
    sampleCovariance (A * X) = A * sampleCovariance X * Aᴴ := by
  rw [sampleCovariance_def, sampleCovariance_def, conjTranspose_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Multiplying all data by a real scalar multiplies the sample covariance by its square.
This includes zero scalars and empty samples. -/
@[simp]
theorem sampleCovariance_real_smul (X : Matrix p n 𝕜) (c : ℝ) :
    sampleCovariance (c • X) = c ^ 2 • sampleCovariance X := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), sampleCovariance_smul]
  simp [sq, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Subtracting the empirical column mean removes its outer product from the uncentered
sample covariance. The identity also holds for an empty sample, whose mean is zero. -/
@[simp]
theorem sampleCovariance_sub_colMean (X : Matrix p n 𝕜) :
    sampleCovariance (of fun i j ↦ X i j - (TauCeti.finiteMean 𝕜 X.col) i) =
      sampleCovariance X - vecMulVec (TauCeti.finiteMean 𝕜 X.col)
        (star (TauCeti.finiteMean 𝕜 X.col)) := by
  ext i j
  simpa [sampleCovariance_apply, TauCeti.finiteMean_eq_inv_smul_sum,
    RCLike.real_smul_eq_coe_mul, star_sum, vecMulVec_apply, mul_assoc, mul_left_comm] using
    TauCeti.finiteMean_sub_mul_sub (fun k ↦ X i k) (fun k ↦ star (X j k))

end Matrix
