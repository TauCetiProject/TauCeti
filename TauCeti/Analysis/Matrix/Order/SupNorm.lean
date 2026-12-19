/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Continuity
public import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Matrix.DotProduct

/-!
# Matrix quadratic-form and coordinate sup-norm comparisons

For a square matrix `H` over an `RCLike` field, indexed by a finite type, this file compares the
real part `reDotProductMulVec H v` of the quadratic expression `star v ⬝ᵥ H *ᵥ v` with the
coordinate supremum norm of `v`, under explicit lower and upper scalar Loewner bounds. The
comparisons hold for every finite index type, including the empty one. They transfer bounds and
convergence statements for matrix-weighted norms to coordinatewise statements; applications
include vector-valued modular functions.
-/

namespace Matrix

open Filter
open scoped ComplexOrder MatrixOrder Topology

public noncomputable section

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The real part of the star-dot-product of `v` with `H *ᵥ v`. -/
def reDotProductMulVec (H : Matrix n n 𝕜) (v : n → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ (H *ᵥ v))

/-- Unfold `reDotProductMulVec` to its defining star-dot-product expression. -/
theorem reDotProductMulVec_def (H : Matrix n n 𝕜) (v : n → 𝕜) :
    reDotProductMulVec H v = RCLike.re (star v ⬝ᵥ (H *ᵥ v)) := (rfl)

@[simp]
theorem reDotProductMulVec_zero_left (v : n → 𝕜) :
    reDotProductMulVec (0 : Matrix n n 𝕜) v = 0 := by
  simp [reDotProductMulVec_def]

@[simp]
theorem reDotProductMulVec_zero_right (H : Matrix n n 𝕜) :
    reDotProductMulVec H 0 = 0 := by
  simp [reDotProductMulVec_def]

/-- Over an empty index type the quadratic value vanishes. -/
@[simp]
theorem reDotProductMulVec_of_isEmpty [IsEmpty n] (H : Matrix n n 𝕜) (v : n → 𝕜) :
    reDotProductMulVec H v = 0 := by
  rw [Subsingleton.elim v 0, reDotProductMulVec_zero_right]

theorem PosSemidef.reDotProductMulVec_nonneg {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (v : n → 𝕜) : 0 ≤ reDotProductMulVec H v :=
  hH.re_dotProduct_nonneg v

theorem reDotProductMulVec_smul_one [DecidableEq n] (c : ℝ) (v : n → 𝕜) :
    reDotProductMulVec ((c : 𝕜) • (1 : Matrix n n 𝕜)) v = c * ∑ i, ‖v i‖ ^ 2 := by
  rw [reDotProductMulVec_def, smul_one_eq_diagonal, star_dotProduct_diagonal_mulVec]
  simp_rw [← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re, Finset.mul_sum]

theorem reDotProductMulVec_sub (A B : Matrix n n 𝕜) (v : n → 𝕜) :
    reDotProductMulVec (A - B) v = reDotProductMulVec A v - reDotProductMulVec B v := by
  simp only [reDotProductMulVec_def, sub_mulVec, dotProduct_sub, map_sub]

theorem reDotProductMulVec_mono {A B : Matrix n n 𝕜} (h : A ≤ B) (v : n → 𝕜) :
    reDotProductMulVec A v ≤ reDotProductMulVec B v := by
  rw [← sub_nonneg, ← reDotProductMulVec_sub]
  exact (Matrix.le_iff.mp h).re_dotProduct_nonneg v

variable [DecidableEq n]

/-- A lower scalar Loewner bound gives a lower bound for `reDotProductMulVec`. -/
theorem mul_sum_norm_sq_le_reDotProductMulVec {H : Matrix n n 𝕜} {m : ℝ}
    (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (v : n → 𝕜) :
    m * (∑ i, ‖v i‖ ^ 2) ≤ reDotProductMulVec H v := by
  rw [← reDotProductMulVec_smul_one]
  exact reDotProductMulVec_mono hm v

/-- An upper scalar Loewner bound gives an upper bound for `reDotProductMulVec`. -/
theorem reDotProductMulVec_le_mul_sum_norm_sq {H : Matrix n n 𝕜} {M : ℝ}
    (hM : H ≤ (M : 𝕜) • (1 : Matrix n n 𝕜)) (v : n → 𝕜) :
    reDotProductMulVec H v ≤ M * (∑ i, ‖v i‖ ^ 2) := by
  rw [← reDotProductMulVec_smul_one]
  exact reDotProductMulVec_mono hM v

/-- A lower Loewner bound controls the coordinate norm by the square root of
`reDotProductMulVec`. -/
theorem sqrt_mul_norm_le_sqrt_reDotProductMulVec {H : Matrix n n 𝕜} {m : ℝ}
    (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (v : n → 𝕜) :
    Real.sqrt m * ‖v‖ ≤ Real.sqrt (reDotProductMulVec H v) := by
  by_cases hm0 : 0 ≤ m
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hm0]
    exact Real.sqrt_le_sqrt <|
      (mul_le_mul_of_nonneg_left (Pi.norm_pow_le_sum_norm_pow v two_ne_zero) hm0).trans
        (mul_sum_norm_sq_le_reDotProductMulVec hm v)
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm0)]

/-- An upper Loewner bound controls the square root of `reDotProductMulVec` by the
coordinate sup norm. -/
theorem sqrt_reDotProductMulVec_le_sqrt_mul_card_mul_norm {H : Matrix n n 𝕜} {M : ℝ}
    (hM : H ≤ (M : 𝕜) • (1 : Matrix n n 𝕜)) (v : n → 𝕜) :
    Real.sqrt (reDotProductMulVec H v) ≤ Real.sqrt (M * Fintype.card n) * ‖v‖ := by
  by_cases hM0 : 0 ≤ M
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (mul_nonneg hM0 (Nat.cast_nonneg _))]
    exact Real.sqrt_le_sqrt <|
      (reDotProductMulVec_le_mul_sum_norm_sq hM v).trans <|
        by simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left (Pi.sum_norm_sq_le_card_mul_norm_sq v) hM0
  · have hq : reDotProductMulVec H v ≤ 0 :=
      (reDotProductMulVec_le_mul_sum_norm_sq hM v).trans <|
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hMn : M * (Fintype.card n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) (Nat.cast_nonneg _)
    simp [Real.sqrt_eq_zero_of_nonpos hq, Real.sqrt_eq_zero_of_nonpos hMn]

omit [Fintype n] in
/-- A lower scalar Loewner bound bounds every diagonal entry from below. -/
theorem le_re_diag_of_smul_one_le {H : Matrix n n 𝕜} {m : ℝ}
    (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (i : n) : m ≤ RCLike.re (H i i) := by
  have h := (Matrix.le_iff.mp hm).diag_nonneg (i := i)
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  simpa using (RCLike.nonneg_iff.mp h).1

omit [Fintype n] in
/-- An upper scalar Loewner bound bounds every diagonal entry from above. -/
theorem re_diag_le_of_le_smul_one {H : Matrix n n 𝕜} {M : ℝ}
    (hM : H ≤ (M : 𝕜) • (1 : Matrix n n 𝕜)) (i : n) : RCLike.re (H i i) ≤ M := by
  have h := (Matrix.le_iff.mp hM).diag_nonneg (i := i)
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  simpa using (RCLike.nonneg_iff.mp h).1

/-- A pointwise bound on `√(reDotProductMulVec H v)` gives a coordinate sup-norm bound. -/
theorem norm_le_div_sqrt_of_sqrt_reDotProductMulVec_le {H : Matrix n n 𝕜} {m B : ℝ}
    (hm0 : 0 < m) (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (v : n → 𝕜)
    (hv : Real.sqrt (reDotProductMulVec H v) ≤ B) :
    ‖v‖ ≤ B / Real.sqrt m := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hm0)]
  simpa [mul_comm] using (sqrt_mul_norm_le_sqrt_reDotProductMulVec hm v).trans hv

/-- If `H ≥ m • 1` with `0 < m` and `√(reDotProductMulVec H (f x)) → 0` along
`l`, then `f → 0` along `l`. -/
theorem tendsto_zero_of_tendsto_sqrt_reDotProductMulVec {α : Type*} {l : Filter α}
    {H : Matrix n n 𝕜} {m : ℝ} (hm0 : 0 < m) (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H)
    {f : α → n → 𝕜}
    (hf : Tendsto (fun x ↦ Real.sqrt (reDotProductMulVec H (f x))) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x ↦ (Real.sqrt m)⁻¹ *
    Real.sqrt (reDotProductMulVec H (f x))) (fun x ↦ norm_nonneg (f x)) (fun x ↦ ?_) ?_
  · simpa [div_eq_inv_mul] using
      norm_le_div_sqrt_of_sqrt_reDotProductMulVec_le hm0 hm (f x) le_rfl
  · simpa using tendsto_const_nhds.mul hf

end

end Matrix
