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
* `TauCeti.weightedCovariance`: the covariance matrix `∑ᵢ pᵢ xᵢ xᵢᵀ - μ μᵀ`, `μ = ∑ᵢ pᵢ xᵢ`, of
  real vectors under weights `p`, with its entries (`TauCeti.weightedCovariance_apply`), its
  centred form for weights summing to one
  (`TauCeti.weightedCovariance_eq_sum_smul_vecMulVec_sub`), positive semidefiniteness and the
  trace bound `tr Cov ≤ ∑ᵢ pᵢ ‖xᵢ - c‖²` for probability weights
  (`TauCeti.posSemidef_weightedCovariance`, `TauCeti.trace_weightedCovariance_le`), and
  `TauCeti.vecMul_weightedCovariance`: `uᵀ Cov = ∑ᵢ pᵢ (uᵀ xᵢ) (xᵢ - μ)ᵀ`.
* `Matrix.sampleCovariance`: the sample covariance matrix `X Xᴴ / n` of a `p × n` data matrix, whose
  columns are the samples; `Matrix.sampleCovariance_eq_sampleSecondMoment` identifies it with the
  empirical second-moment matrix of the columns, and `Matrix.isHermitian_sampleCovariance` and
  `Matrix.posSemidef_sampleCovariance` give Hermitian and positive semidefinite.
* `Matrix.re_trace_sampleCovariance`: its real trace is the column-normalized sum of squared
  entry norms.
* `Matrix.sampleCovariance_updateCol_zero_add`: zeroing the `k`-th column removes exactly the
  rank-one term `n⁻¹ xₖ xₖᴴ`, so the leave-one-out matrix depends only on the other columns.
* `Matrix.trace_pow_sampleCovariance_eq_sum_prod`: the trace-word expansion of its moments, a sum
  over closed walks alternating between row and column indices.
* `Matrix.sampleCovariance_smul`: scaling the data scales the covariance quadratically.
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

/-! ### Weighted covariance -/

section WeightedCovariance

variable (p : ι → ℝ) (X : ι → n → ℝ)

/-- The weighted covariance matrix `∑ᵢ pᵢ xᵢ xᵢᵀ - μ μᵀ` of real vectors `xᵢ` under weights
`p`, where `μ = ∑ᵢ pᵢ xᵢ`. For probability weights (nonnegative and summing to one) it is the
covariance matrix of the distribution placing mass `pᵢ` on `xᵢ`, and it then has the centred form
`∑ᵢ pᵢ (xᵢ - μ) (xᵢ - μ)ᵀ` (`TauCeti.weightedCovariance_eq_sum_smul_vecMulVec_sub`). The
definition and its other identities need no condition on the weights. -/
noncomputable def weightedCovariance : Matrix n n ℝ :=
  ∑ i, p i • vecMulVec (X i) (X i) - vecMulVec (∑ i, p i • X i) (∑ i, p i • X i)

/-- The weighted covariance matrix is `∑ᵢ pᵢ xᵢ xᵢᵀ - μ μᵀ` with `μ = ∑ᵢ pᵢ xᵢ`. -/
theorem weightedCovariance_def :
    weightedCovariance p X =
      ∑ i, p i • vecMulVec (X i) (X i) - vecMulVec (∑ i, p i • X i) (∑ i, p i • X i) := by
  rw [weightedCovariance.eq_def]

/-- The entries of the weighted covariance matrix: `Cov a b = ∑ᵢ pᵢ xᵢₐ xᵢ_b - μₐ μ_b`. -/
@[simp]
theorem weightedCovariance_apply (a b : n) :
    weightedCovariance p X a b =
      ∑ i, p i * X i a * X i b - (∑ i, p i • X i) a * (∑ i, p i • X i) b := by
  simp [weightedCovariance_def, Matrix.sum_apply, vecMulVec_apply, mul_assoc]

/-- For weights summing to one, the weighted covariance matrix is the weighted mean
`∑ᵢ pᵢ (xᵢ - μ) (xᵢ - μ)ᵀ` of the centred outer products, where `μ = ∑ᵢ pᵢ xᵢ`. -/
theorem weightedCovariance_eq_sum_smul_vecMulVec_sub (hp : ∑ i, p i = 1) :
    weightedCovariance p X =
      ∑ i, p i • vecMulVec (X i - ∑ l, p l • X l) (X i - ∑ l, p l • X l) := by
  ext a b
  simp only [weightedCovariance_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  set ma := ∑ i, p i * X i a
  set mb := ∑ i, p i * X i b
  -- Expand each centred product. Summed over `i`, the cross terms give `-mb ma` and `-ma mb`,
  -- and the last term gives `ma mb ∑ᵢ pᵢ = ma mb`.
  have h (i : ι) : p i * ((X i a - ma) * (X i b - mb)) =
      p i * X i a * X i b - mb * (p i * X i a) - ma * (p i * X i b) + ma * mb * p i := by
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  ring

/-- For nonnegative weights summing to one, the weighted covariance matrix is positive
semidefinite: it is a nonnegative combination of the outer products `(xᵢ - μ) (xᵢ - μ)ᵀ`. -/
theorem posSemidef_weightedCovariance (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    (weightedCovariance p X).PosSemidef := by
  rw [weightedCovariance_eq_sum_smul_vecMulVec_sub p X hp]
  refine posSemidef_sum _ fun i _ ↦ PosSemidef.smul ?_ (hp0 i)
  simpa using posSemidef_vecMulVec_self_star (X i - ∑ l, p l • X l)

/-- For weights summing to one, the trace of the weighted covariance matrix (the total variance)
is at most the weighted second moment `∑ᵢ pᵢ ‖xᵢ - c‖²` about any point `c`. The difference is
`‖μ - c‖²`, so no sign condition on the weights is needed. -/
theorem trace_weightedCovariance_le [Fintype n] (hp : ∑ i, p i = 1) (c : n → ℝ) :
    trace (weightedCovariance p X) ≤ ∑ i, p i * ((X i - c) ⬝ᵥ (X i - c)) := by
  simp only [trace, diag_apply, weightedCovariance_apply, dotProduct, Finset.mul_sum,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (f := fun i a ↦ p i * ((X i a - c a) * (X i a - c a)))]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set m := ∑ i, p i * X i a
  -- Expanding each square, the right side is `∑ᵢ pᵢ xᵢₐ² - 2 cₐ m + cₐ²`, which exceeds the
  -- left side `∑ᵢ pᵢ xᵢₐ² - m²` by `(m - cₐ)²`.
  have h (i : ι) : p i * ((X i a - c a) * (X i a - c a)) =
      p i * X i a * X i a - 2 * c a * (p i * X i a) + c a * c a * p i := by
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  nlinarith [sq_nonneg (m - c a)]

/-- The weighted covariance matrix applied to a row vector `u`:
`uᵀ Cov = ∑ᵢ pᵢ (uᵀ xᵢ) (xᵢ - μ)ᵀ`. -/
theorem vecMul_weightedCovariance [Fintype n] (u : n → ℝ) :
    u ᵥ* weightedCovariance p X = ∑ i, (p i * (u ⬝ᵥ X i)) • (X i - ∑ l, p l • X l) := by
  simp only [weightedCovariance_def, vecMul_sub, vecMul_sum, vecMul_smul, vecMul_vecMulVec,
    smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  congr 2
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]

end WeightedCovariance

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

/-- The sample covariance matrix is Hermitian. -/
theorem isHermitian_sampleCovariance (X : Matrix p n 𝕜) : (sampleCovariance X).IsHermitian := by
  rw [sampleCovariance_eq_sampleSecondMoment]
  exact TauCeti.isHermitian_sampleSecondMoment _

/-- The sample covariance matrix is positive semidefinite. -/
theorem posSemidef_sampleCovariance [Finite p] (X : Matrix p n 𝕜) :
    (sampleCovariance X).PosSemidef := by
  rw [sampleCovariance_eq_sampleSecondMoment]
  exact TauCeti.posSemidef_sampleSecondMoment _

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
