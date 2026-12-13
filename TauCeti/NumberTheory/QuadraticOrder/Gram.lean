/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
public import TauCeti.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Weighted
public import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound

/-!
# Euclidean realizations and integer Gram matrices for `ℤ[√d]`-families

A tuple `v : κ → QuadraticAlgebra ℤ d 0` maps `ℤ`-linearly into `EuclideanSpace ℝ (κ × Fin 2)`
via `QuadraticAlgebra.famToLp d κ`, defined as the composition of integer coordinate extraction
`QuadraticAlgebra.famCoords d 0 κ` with `TauCeti.weightedToLp (QuadraticAlgebra.famWeight d κ)`
(scaling the real part by `√2` and the imaginary part by `√(2 * |d|)`). This map is injective for
an arbitrary index type `κ` whenever `d ≠ 0` (`QuadraticAlgebra.famToLp_injective`). When `κ` is
finite (`[Fintype κ]`), its real inner product recovers the weighted Euclidean integer Gram pairing
`QuadraticAlgebra.intGram d v i j =`
`∑ k, 2 * ((v i k).re * (v j k).re + |d| * (v i k).im * (v j k).im)`, and its squared Euclidean
norm equals the sum over `k` of `‖σ₊ (v k)‖ ^ 2 + ‖σ₋ (v k)‖ ^ 2`, where
`σ₊ = QuadraticAlgebra.sqrtEmbedding (d : ℚ)` and `σ₋ = QuadraticAlgebra.negSqrtEmbedding (d : ℚ)`
evaluated via `algebraMap (QuadraticAlgebra ℤ d 0) (QuadraticAlgebra ℚ d ((0 : ℤ) : ℚ))`. For a
family `v : ι → κ → QuadraticAlgebra ℤ d 0` of finite `κ`-tuples, `QuadraticAlgebra.intGram d v` is
defined without requiring the matrix index type `ι` to be finite.

## Main results

* `QuadraticAlgebra.famWeight`: real coordinate weights `2` and `2 * |d|`.
* `QuadraticAlgebra.famWeight_pos`: positivity of `QuadraticAlgebra.famWeight` when `d ≠ 0`.
* `QuadraticAlgebra.famToLp`: bundled `ℤ`-linear Euclidean realization
  `(κ → QuadraticAlgebra ℤ d 0) →ₗ[ℤ] EuclideanSpace ℝ (κ × Fin 2)`.
* `QuadraticAlgebra.famToLp_injective`: injectivity of `QuadraticAlgebra.famToLp` when `d ≠ 0`
  (for arbitrary `κ`).
* `QuadraticAlgebra.famToLp_apply`: pointwise evaluation via `TauCeti.weightedToLp`.
* `QuadraticAlgebra.famToLp_ofLp_zero`, `QuadraticAlgebra.famToLp_ofLp_one`: coordinate
  evaluations.
* `QuadraticAlgebra.inner_famToLp`, `QuadraticAlgebra.norm_sq_famToLp`: inner product and
  squared norm formulas when `[Fintype κ]`.
* `QuadraticAlgebra.intGram`, `QuadraticAlgebra.mul_dvd_intGram`,
  `QuadraticAlgebra.map_intGram_eq_gram`: integer Gram matrix of a family
  `ι → κ → QuadraticAlgebra ℤ d 0` of finite `κ`-tuples (`[Fintype κ]`, arbitrary `ι`), entry
  divisibility from pointwise scalar divisors, and agreement with `Matrix.gram ℝ`.
* `QuadraticAlgebra.intGram_sum_smul`: the change-of-family law
  `intGram d (fun i ↦ ∑ j, U i j • v j) = U * intGram d v * Uᵀ`.
-/

public section

open scoped InnerProductSpace

namespace QuadraticAlgebra

/-- Real coordinate weights for `QuadraticAlgebra.famToLp`: `2` on real-part coordinates `(k, 0)`
and `2 * |d|` on imaginary-part coordinates `(k, 1)`. -/
def famWeight (d : ℤ) (κ : Type*) (p : κ × Fin 2) : ℝ :=
  if p.2 = 0 then 2 else 2 * d.natAbs

/-- Nonnegativity of `QuadraticAlgebra.famWeight`. -/
theorem famWeight_nonneg (d : ℤ) (κ : Type*) (p : κ × Fin 2) : 0 ≤ famWeight d κ p := by
  dsimp [famWeight]
  split_ifs <;> positivity

/-- Positivity of `QuadraticAlgebra.famWeight` whenever `d ≠ 0`. -/
theorem famWeight_pos {d : ℤ} (hd : d ≠ 0) (κ : Type*) (p : κ × Fin 2) :
    0 < famWeight d κ p := by
  dsimp [famWeight]
  split_ifs
  · positivity
  · have : (0 : ℝ) < d.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd)
    positivity

/-- Weight `2` on real-part coordinates `(k, 0)` in `QuadraticAlgebra.famWeight`. -/
@[simp]
theorem famWeight_zero (d : ℤ) {κ : Type*} (k : κ) : famWeight d κ (k, 0) = 2 := by
  simp [famWeight]

/-- Weight `2 * |d|` on imaginary-part coordinates `(k, 1)` in `QuadraticAlgebra.famWeight`. -/
@[simp]
theorem famWeight_one (d : ℤ) {κ : Type*} (k : κ) :
    famWeight d κ (k, 1) = 2 * d.natAbs := by
  simp [famWeight]

/-- Bundled `ℤ`-linear Euclidean realization of a tuple in `(QuadraticAlgebra ℤ d 0) ^ κ`. When
`κ` is finite (`[Fintype κ]`), its real inner product recovers the weighted Euclidean pairing
`∑ k, 2 * (re₁ * re₂ + |d| * im₁ * im₂)`. -/
noncomputable def famToLp (d : ℤ) (κ : Type*) :
    (κ → QuadraticAlgebra ℤ d 0) →ₗ[ℤ] EuclideanSpace ℝ (κ × Fin 2) :=
  ((TauCeti.weightedToLp (famWeight d κ)).restrictScalars ℤ).comp
    (((Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap.compLeft (κ × Fin 2)).comp
      (famCoords d 0 κ).toLinearMap)

/-- Applying `QuadraticAlgebra.famToLp` evaluates `TauCeti.weightedToLp` on
`QuadraticAlgebra.famCoords` cast to `ℝ`. -/
theorem famToLp_apply (d : ℤ) {κ : Type*} (v : κ → QuadraticAlgebra ℤ d 0) :
    famToLp d κ v = TauCeti.weightedToLp (famWeight d κ) (fun p ↦ (famCoords d 0 κ v p : ℝ)) := by
  rfl

/-- `QuadraticAlgebra.famToLp d κ` is injective whenever `d ≠ 0`. -/
theorem famToLp_injective {d : ℤ} (hd : d ≠ 0) (κ : Type*) :
    Function.Injective (famToLp d κ) := by
  intro v w h
  rw [famToLp_apply, famToLp_apply] at h
  exact (famCoords d 0 κ).injective <|
    Int.cast_injective.comp_left ((TauCeti.weightedToLp_injective (famWeight_pos hd κ)) h)

/-- Real-part coordinate evaluation of `QuadraticAlgebra.famToLp`. -/
@[simp]
theorem famToLp_ofLp_zero (d : ℤ) {κ : Type*} (v : κ → QuadraticAlgebra ℤ d 0) (k : κ) :
    (famToLp d κ v).ofLp (k, 0) = Real.sqrt 2 * (v k).re := by
  simp [famToLp_apply]

/-- Imaginary-part coordinate evaluation of `QuadraticAlgebra.famToLp`. -/
@[simp]
theorem famToLp_ofLp_one (d : ℤ) {κ : Type*} (v : κ → QuadraticAlgebra ℤ d 0) (k : κ) :
    (famToLp d κ v).ofLp (k, 1) = Real.sqrt (2 * d.natAbs) * (v k).im := by
  simp [famToLp_apply]

/-- Inner product of two `QuadraticAlgebra ℤ d 0`-tuple realizations over a finite coordinate type
`κ` in terms of coordinates. -/
theorem inner_famToLp (d : ℤ) {κ : Type*} [Fintype κ] (v w : κ → QuadraticAlgebra ℤ d 0) :
    ⟪famToLp d κ v, famToLp d κ w⟫_ℝ =
      ((∑ k : κ, 2 * ((v k).re * (w k).re + (d.natAbs : ℤ) * (v k).im * (w k).im) : ℤ) : ℝ) := by
  rw [famToLp_apply, famToLp_apply, TauCeti.inner_weightedToLp (famWeight_nonneg d κ),
    Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [famWeight_zero, famWeight_one, famCoords_zero, famCoords_one, Nat.cast_natAbs,
    Int.cast_abs, RCLike.ofReal_real_eq_id, id_eq, RCLike.inner_apply, conj_trivial]
  ring

/-- Squared norm of a `QuadraticAlgebra ℤ d 0`-tuple realization over a finite coordinate type
`κ` in terms of `QuadraticAlgebra.sqrtEmbedding` and `QuadraticAlgebra.negSqrtEmbedding`. -/
theorem norm_sq_famToLp (d : ℤ) {κ : Type*} [Fintype κ] (v : κ → QuadraticAlgebra ℤ d 0) :
    ‖famToLp d κ v‖ ^ 2 =
      ∑ k : κ,
        (‖sqrtEmbedding (d : ℚ)
            (algebraMap (QuadraticAlgebra ℤ d 0) (QuadraticAlgebra ℚ d ((0 : ℤ) : ℚ))
              (v k))‖ ^ 2 +
          ‖negSqrtEmbedding (d : ℚ)
            (algebraMap (QuadraticAlgebra ℤ d 0) (QuadraticAlgebra ℚ d ((0 : ℤ) : ℚ))
              (v k))‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_famToLp, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpar := parallelogram_law_with_norm ℂ ((v k).re : ℂ) (((v k).im : ℂ) * sqrtRadicand d)
  have hsq : ‖sqrtRadicand (d : ℚ)‖ ^ 2 = (d.natAbs : ℝ) := by
    rw [norm_sqrtRadicand, Real.sq_sqrt (abs_nonneg _), Rat.cast_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  rw [sqrtEmbedding_algebraMap_eq, negSqrtEmbedding_algebraMap_eq, hpar]
  simp only [Complex.norm_mul, Complex.norm_intCast, mul_pow, sq_abs, hsq, Nat.cast_natAbs,
    Int.cast_abs]
  push_cast
  ring

/-- Integer Gram matrix of a family `v : ι → κ → QuadraticAlgebra ℤ d 0` of finite `κ`-tuples
(`[Fintype κ]`, with arbitrary index type `ι`) with respect to the weighted Euclidean pairing
`∑ k, 2 * (re₁ * re₂ + |d| * im₁ * im₂)`. -/
def intGram (d : ℤ) {κ ι : Type*} [Fintype κ] (v : ι → κ → QuadraticAlgebra ℤ d 0) :
    Matrix ι ι ℤ :=
  Matrix.of fun i j ↦
    ∑ k : κ, 2 * ((v i k).re * (v j k).re + (d.natAbs : ℤ) * (v i k).im * (v j k).im)

/-- Entry evaluation of `QuadraticAlgebra.intGram`. -/
@[simp]
theorem intGram_apply (d : ℤ) {κ ι : Type*} [Fintype κ] (v : ι → κ → QuadraticAlgebra ℤ d 0)
    (i j : ι) :
    intGram d v i j =
      ∑ k : κ, 2 * ((v i k).re * (v j k).re + (d.natAbs : ℤ) * (v i k).im * (v j k).im) := by
  rfl

/-- If integers `m` and `n` divide every entry of `v i` and `v j` in `QuadraticAlgebra ℤ d 0`,
respectively, then `m * n` divides the `(i, j)` entry of `QuadraticAlgebra.intGram d v`. -/
theorem mul_dvd_intGram (d : ℤ) {κ ι : Type*} [Fintype κ]
    {v : ι → κ → QuadraticAlgebra ℤ d 0} {i j : ι} {m n : ℤ}
    (hm : ∀ k, (m : QuadraticAlgebra ℤ d 0) ∣ v i k)
    (hn : ∀ k, (n : QuadraticAlgebra ℤ d 0) ∣ v j k) :
    m * n ∣ intGram d v i j := by
  rw [intGram_apply]
  refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right ?_ 2
  have hm' : algebraMap ℤ (QuadraticAlgebra ℤ d 0) m ∣ v i k := by
    rw [eq_intCast]
    exact hm k
  have hn' : algebraMap ℤ (QuadraticAlgebra ℤ d 0) n ∣ v j k := by
    rw [eq_intCast]
    exact hn k
  obtain ⟨hm_re, hm_im⟩ := algebraMap_dvd_iff.mp hm'
  obtain ⟨hn_re, hn_im⟩ := algebraMap_dvd_iff.mp hn'
  exact dvd_add (mul_dvd_mul hm_re hn_re)
    (mul_dvd_mul (dvd_mul_of_dvd_right hm_im _) hn_im)

/-- Coercing `QuadraticAlgebra.intGram d v` to `ℝ` produces the Euclidean Gram matrix of
`famToLp d κ ∘ v`. -/
theorem map_intGram_eq_gram (d : ℤ) {κ ι : Type*} [Fintype κ]
    (v : ι → κ → QuadraticAlgebra ℤ d 0) :
    (intGram d v).map (Int.castRingHom ℝ) = Matrix.gram ℝ (fun i ↦ famToLp d κ (v i)) := by
  ext i j
  simp [Matrix.gram_apply, inner_famToLp]

/-- **The integer Gram matrix under an integral change of family.** For
`w i = ∑ j, U i j • v j`, `intGram d w = U * intGram d v * Uᵀ`. -/
theorem intGram_sum_smul (d : ℤ) {κ ι μ : Type*} [Fintype κ] [Fintype ι] (U : Matrix μ ι ℤ)
    (v : ι → κ → QuadraticAlgebra ℤ d 0) :
    intGram d (fun i ↦ ∑ j, U i j • v j) = U * intGram d v * U.transpose := by
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  dsimp only
  have hvec : (fun i ↦ famToLp d κ (∑ j, U i j • v j)) =
      fun i ↦ ∑ j, U.map (Int.castRingHom ℝ) i j • famToLp d κ (v j) := by
    simp only [map_sum, map_zsmul, Matrix.map_apply, eq_intCast, Int.cast_smul_eq_zsmul]
  rw [map_intGram_eq_gram, hvec, Matrix.gram_sum_smul, Matrix.map_mul, Matrix.map_mul,
    map_intGram_eq_gram, Matrix.transpose_map, Matrix.map_map]
  simp only [Function.comp_def, conj_trivial]

end QuadraticAlgebra
