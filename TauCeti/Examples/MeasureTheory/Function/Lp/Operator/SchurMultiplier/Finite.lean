/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Finite

/-!
# Example: the triangular truncation of `2 × 2` matrices

The Schur multiplier of `M = [[1, 1], [0, 1]]` on `2 × 2` matrices erases the lower left entry. Its
norm for the operator norm is `2 / √3`
(`TauCeti.Examples.FiniteSchurMultiplier.schurMultiplierNorm_top_triangle`), attained at the unitary
`[[√2, 1], [-1, √2]] / √3`, while `‖M‖_∞ = 1`
(`TauCeti.Examples.FiniteSchurMultiplier.eNorm_schurSymbol_triangle`). So the norm of a Schur
multiplier on `S_∞` is not the essential supremum of its symbol, which is its norm on `S₂`
(`TauCeti.Examples.FiniteSchurMultiplier.schurMultiplierNorm_two_lt_top_triangle`).
-/

public section

noncomputable section

open MeasureTheory Matrix TauCeti.UnitarilyInvariantSeminorm
open scoped ENNReal

namespace TauCeti.Examples.FiniteSchurMultiplier

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The symbol `[[1, 1], [0, 1]]` of the triangular truncation. -/
def triangle : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 1; 0, 1]

/-- The unitary `[[√2, 1], [-1, √2]] / √3`. -/
def extremal : Matrix (Fin 2) (Fin 2) 𝕜 :=
  ((√3)⁻¹ : ℝ) • !![((√2 : ℝ) : 𝕜), 1; -1, ((√2 : ℝ) : 𝕜)]

variable {𝕜}

/-- Hadamard multiplication by `triangle 𝕜` erases the lower left entry. -/
private theorem triangle_hadamard (A : Matrix (Fin 2) (Fin 2) 𝕜) :
    triangle 𝕜 ⊙ A = !![A 0 0, A 0 1; 0, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangle]

/-- The entries of `extremal 𝕜`, as real numbers. -/
private theorem extremal_eq : extremal 𝕜 =
    !![((√2 / √3 : ℝ) : 𝕜), ((1 / √3 : ℝ) : 𝕜); ((-(1 / √3) : ℝ) : 𝕜), ((√2 / √3 : ℝ) : 𝕜)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extremal, RCLike.real_smul_eq_coe_mul, div_eq_inv_mul]

/-- The squared norm of a real linear combination, in real and imaginary parts. -/
private theorem norm_sq_ofReal_mul_add (a b : ℝ) (x y : 𝕜) : ‖(a : 𝕜) * x + (b : 𝕜) * y‖ ^ 2 =
    (a * RCLike.re x + b * RCLike.re y) ^ 2 + (a * RCLike.im x + b * RCLike.im y) ^ 2 := by
  rw [RCLike.norm_sq_eq_def]
  simp [sq]

/-- A bound for a `2 × 2` matrix as an operator, from its values. -/
private theorem schatten_top_le {A : Matrix (Fin 2) (Fin 2) 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : 𝕜, ‖A 0 0 * x + A 0 1 * y‖ ^ 2 + ‖A 1 0 * x + A 1 1 * y‖ ^ 2 ≤
      C ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    schatten 𝕜 _ _ ∞ (toEuclideanLin A) ≤ C := by
  rw [schatten_top, opNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Fin.sum_univ_two, mulVec, dotProduct] using h (v 0) (v 1)

/-- The value of a `2 × 2` matrix at a vector is bounded by its operator norm. -/
private theorem le_schatten_top (A : Matrix (Fin 2) (Fin 2) 𝕜) (x y : 𝕜) :
    ‖A 0 0 * x + A 0 1 * y‖ ^ 2 + ‖A 1 0 * x + A 1 1 * y‖ ^ 2 ≤
      schatten 𝕜 _ _ ∞ (toEuclideanLin A) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [schatten_top, opNorm_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    ((LinearMap.toContinuousLinearMap (toEuclideanLin A)).le_opNorm !₂[x, y]) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa [Fin.sum_univ_two, mulVec, dotProduct] using h

/-- The real quadratic inequality behind the bound `2 / √3`: only the norms of the first row and of
the second column of the matrix enter. -/
private theorem quadratic_le {a b d s t : ℝ} (h₁ : a ^ 2 + b ^ 2 ≤ 1) (h₂ : b ^ 2 + d ^ 2 ≤ 1) :
    (a * s + b * t) ^ 2 + (d * t) ^ 2 ≤ 4 / 3 * (s ^ 2 + t ^ 2) := by
  -- the discriminant of the difference is nonpositive
  have hdisc : a ^ 2 * b ^ 2 ≤ (4 / 3 - a ^ 2) * (4 / 3 - b ^ 2 - d ^ 2) := by
    rcases le_total (a ^ 2) (d ^ 2) with h | h
    · nlinarith [sq_nonneg (2 / 3 - a ^ 2), mul_nonneg (sub_nonneg.2 h) (sq_nonneg a),
        sq_nonneg a, sq_nonneg d]
    · nlinarith [sq_nonneg (2 / 3 - d ^ 2), mul_nonneg (sub_nonneg.2 h) (sq_nonneg d),
        sq_nonneg a, sq_nonneg d]
  have ha : 0 < 4 / 3 - a ^ 2 := by nlinarith [sq_nonneg b]
  refine le_of_sub_nonneg (nonneg_of_mul_nonneg_right (a := 4 / 3 - a ^ 2) ?_ ha)
  nlinarith [sq_nonneg ((4 / 3 - a ^ 2) * s - a * b * t),
    mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg t)]

/-- **The upper bound**: `‖M ⊙ A‖ ≤ 2 / √3` when `‖A‖ ≤ 1`. -/
theorem schatten_top_triangle_hadamard_le {A : Matrix (Fin 2) (Fin 2) 𝕜}
    (hA : schatten 𝕜 _ _ ∞ (toEuclideanLin A) ≤ 1) :
    schatten 𝕜 _ _ ∞ (toEuclideanLin (triangle 𝕜 ⊙ A)) ≤ 2 / √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : schatten 𝕜 _ _ ∞ (toEuclideanLin A) ^ 2 ≤ 1 := pow_le_one₀ (apply_nonneg _ _) hA
  -- the second column has norm at most `1`
  have hcol : ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 ≤ 1 := by
    simpa using (le_schatten_top A 0 1).trans (mul_le_of_le_one_left (by positivity) hsq)
  -- the first row has norm at most `1`: evaluate at its conjugate
  have hrow : ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 ≤ 1 := by
    set r := ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 with hr
    have h := (le_schatten_top A (star (A 0 0)) (star (A 0 1))).trans
      (mul_le_of_le_one_left (by positivity) hsq)
    have hval : ‖A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)‖ = r := by
      rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj]
      norm_cast
      exact abs_of_nonneg (by positivity)
    rw [hval, norm_star, norm_star, ← hr] at h
    nlinarith [sq_nonneg ‖A 1 0 * star (A 0 0) + A 1 1 * star (A 0 1)‖]
  refine schatten_top_le (by positivity) fun x y ↦ ?_
  calc _ = ‖A 0 0 * x + A 0 1 * y‖ ^ 2 + (‖A 1 1‖ * ‖y‖) ^ 2 := by
        rw [triangle_hadamard]
        simp
    _ ≤ (‖A 0 0‖ * ‖x‖ + ‖A 0 1‖ * ‖y‖) ^ 2 + (‖A 1 1‖ * ‖y‖) ^ 2 := by
        gcongr
        simpa only [norm_mul] using norm_add_le (A 0 0 * x) (A 0 1 * y)
    _ ≤ _ := (quadratic_le hrow hcol).trans_eq (by rw [div_pow, h3]; norm_num)

/-- The extremal matrix is a contraction; it is unitary. -/
theorem schatten_top_extremal_le : schatten 𝕜 _ _ ∞ (toEuclideanLin (extremal 𝕜)) ≤ 1 := by
  have hab : (√2 / √3) ^ 2 + (1 / √3) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  refine schatten_top_le zero_le_one fun x y ↦ le_of_eq ?_
  simp only [extremal_eq, of_apply, cons_val, norm_sq_ofReal_mul_add]
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
  linear_combination (RCLike.re x ^ 2 + RCLike.im x ^ 2 + RCLike.re y ^ 2 + RCLike.im y ^ 2) * hab

/-- **The lower bound**: the truncation of the extremal matrix has norm at least `2 / √3`, by its
value at `(1, √2)`. -/
theorem le_schatten_top_triangle_hadamard_extremal :
    2 / √3 ≤ schatten 𝕜 _ _ ∞ (toEuclideanLin (triangle 𝕜 ⊙ extremal 𝕜)) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := le_schatten_top (triangle 𝕜 ⊙ extremal 𝕜) 1 ((√2 : ℝ) : 𝕜)
  -- the value at `(1, √2)` is `(2√2, 2) / √3`
  have h₀ : (triangle 𝕜 ⊙ extremal 𝕜) 0 0 * 1 + (triangle 𝕜 ⊙ extremal 𝕜) 0 1 * ((√2 : ℝ) : 𝕜) =
      ((√2 / √3 + 1 / √3 * √2 : ℝ) : 𝕜) := by
    rw [triangle_hadamard]
    simp [extremal_eq]
  have h₁ : (triangle 𝕜 ⊙ extremal 𝕜) 1 0 * 1 + (triangle 𝕜 ⊙ extremal 𝕜) 1 1 * ((√2 : ℝ) : 𝕜) =
      ((√2 / √3 * √2 : ℝ) : 𝕜) := by
    rw [triangle_hadamard]
    simp [extremal_eq]
  rw [h₀, h₁, norm_one, RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs,
    sq_abs, h2] at h
  refine le_of_sq_le_sq ?_ (apply_nonneg _ _)
  have h₂ : (√2 / √3 + 1 / √3 * √2) ^ 2 + (√2 / √3 * √2) ^ 2 = 4 := by
    rw [show (√2 / √3 + 1 / √3 * √2) ^ 2 + (√2 / √3 * √2) ^ 2 =
      (4 * √2 ^ 2 + (√2 ^ 2) ^ 2) / √3 ^ 2 by ring, h2, h3]
    norm_num
  rw [div_pow, h3]
  linarith

/-- **Check: the triangular truncation of `2 × 2` matrices has norm `2 / √3` for the operator
norm.** -/
theorem schurMultiplierNorm_top_triangle :
    schurMultiplierNorm ∞ ((triangle 𝕜).schurSymbol) = ENNReal.ofReal (2 / √3) := by
  rw [schurMultiplierNorm_schurSymbol_eq_iSup]
  exact le_antisymm
    (iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal (schatten_top_triangle_hadamard_le hA))
    (le_iSup₂_of_le (extremal 𝕜) schatten_top_extremal_le
      (ENNReal.ofReal_le_ofReal le_schatten_top_triangle_hadamard_extremal))

/-- **Check: the symbol of the triangular truncation has essential supremum `1`.** -/
theorem eNorm_schurSymbol_triangle : ‖(triangle 𝕜).schurSymbol‖ₑ = 1 := by
  rw [eNorm_schurSymbol]
  refine le_antisymm (iSup₂_le fun i j ↦ ?_) (le_iSup₂_of_le 0 0 (by simp [triangle]))
  fin_cases i <;> fin_cases j <;> simp [triangle]

/-- **Check: the norm on `S_∞` is larger than the essential supremum of the symbol**, which is the
norm on `S₂`. -/
theorem schurMultiplierNorm_two_lt_top_triangle :
    schurMultiplierNorm 2 ((triangle 𝕜).schurSymbol) <
      schurMultiplierNorm ∞ ((triangle 𝕜).schurSymbol) := by
  rw [schurMultiplierNorm_two, eNorm_schurSymbol_triangle, schurMultiplierNorm_top_triangle,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity),
    lt_div_iff₀ (by positivity), one_mul, Real.sqrt_lt' two_pos]
  norm_num

end TauCeti.Examples.FiniteSchurMultiplier
