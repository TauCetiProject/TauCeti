/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Continuity
public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Matrix.DotProduct

/-!
# Matrix quadratic-form and coordinate sup-norm comparisons

For a square matrix `H` over an `RCLike` field, indexed by a finite type, this file compares the
real part of the quadratic expression `star v ⬝ᵥ H *ᵥ v`, and the energy norm
`Matrix.energyNorm H v` (its square root), with the coordinate supremum norm of `v`, under explicit
lower and upper scalar Loewner bounds. The comparisons hold for every finite index type, including
the empty one. They transfer bounds and convergence statements for matrix-weighted norms to
coordinatewise statements; applications include vector-valued modular functions.
-/

namespace Matrix

open Filter RCLike
open scoped ComplexOrder MatrixOrder Topology

public noncomputable section

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The quadratic form of a scalar matrix `c • 1` is `c` times the squared Euclidean norm. -/
theorem re_star_dotProduct_smul_one_mulVec [DecidableEq n] (c : ℝ) (v : n → 𝕜) :
    re (star v ⬝ᵥ (((c : 𝕜) • (1 : Matrix n n 𝕜)) *ᵥ v)) = c * ∑ i, ‖v i‖ ^ 2 := by
  rw [smul_one_eq_diagonal, star_dotProduct_diagonal_mulVec]
  simp_rw [← ofReal_mul, ← ofReal_sum, ofReal_re, Finset.mul_sum]

/-- The real quadratic form `v ↦ re (star v ⬝ᵥ H *ᵥ v)` is monotone in `H` for the Loewner
order. -/
theorem re_star_dotProduct_mulVec_mono {A B : Matrix n n 𝕜} (h : A ≤ B) (v : n → 𝕜) :
    re (star v ⬝ᵥ (A *ᵥ v)) ≤ re (star v ⬝ᵥ (B *ᵥ v)) := by
  simpa [sub_mulVec] using (Matrix.le_iff.mp h).re_dotProduct_nonneg v

variable [DecidableEq n]

/-- A lower scalar Loewner bound gives a lower bound for the real quadratic form. -/
theorem mul_sum_norm_sq_le_re_star_dotProduct_mulVec {H : Matrix n n 𝕜} {m : ℝ}
    (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (v : n → 𝕜) :
    m * (∑ i, ‖v i‖ ^ 2) ≤ re (star v ⬝ᵥ (H *ᵥ v)) := by
  rw [← re_star_dotProduct_smul_one_mulVec]
  exact re_star_dotProduct_mulVec_mono hm v

/-- An upper scalar Loewner bound gives an upper bound for the real quadratic form. -/
theorem re_star_dotProduct_mulVec_le_mul_sum_norm_sq {H : Matrix n n 𝕜} {M : ℝ}
    (hM : H ≤ (M : 𝕜) • (1 : Matrix n n 𝕜)) (v : n → 𝕜) :
    re (star v ⬝ᵥ (H *ᵥ v)) ≤ M * (∑ i, ‖v i‖ ^ 2) := by
  rw [← re_star_dotProduct_smul_one_mulVec]
  exact re_star_dotProduct_mulVec_mono hM v

/-- A lower Loewner bound controls the coordinate sup norm by the energy norm. -/
theorem sqrt_mul_norm_le_energyNorm {H : Matrix n n 𝕜} {m : ℝ}
    (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (v : n → 𝕜) :
    Real.sqrt m * ‖v‖ ≤ energyNorm H v := by
  by_cases hm0 : 0 ≤ m
  · rw [energyNorm_def, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hm0]
    exact Real.sqrt_le_sqrt <|
      (mul_le_mul_of_nonneg_left (Pi.norm_pow_le_sum_norm_pow v two_ne_zero) hm0).trans
        (mul_sum_norm_sq_le_re_star_dotProduct_mulVec hm v)
  · simpa [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm0)] using energyNorm_nonneg H v

/-- An upper Loewner bound controls the energy norm by the coordinate sup norm. -/
theorem energyNorm_le_sqrt_mul_card_mul_norm {H : Matrix n n 𝕜} {M : ℝ}
    (hM : H ≤ (M : 𝕜) • (1 : Matrix n n 𝕜)) (v : n → 𝕜) :
    energyNorm H v ≤ Real.sqrt (M * Fintype.card n) * ‖v‖ := by
  rw [energyNorm_def]
  by_cases hM0 : 0 ≤ M
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (mul_nonneg hM0 (Nat.cast_nonneg _))]
    exact Real.sqrt_le_sqrt <|
      (re_star_dotProduct_mulVec_le_mul_sum_norm_sq hM v).trans <|
        by simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left (Pi.sum_norm_pow_le_card_mul_norm_pow v 2) hM0
  · have hq : re (star v ⬝ᵥ (H *ᵥ v)) ≤ 0 :=
      (re_star_dotProduct_mulVec_le_mul_sum_norm_sq hM v).trans <|
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hMn : M * (Fintype.card n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) (Nat.cast_nonneg _)
    simp [Real.sqrt_eq_zero_of_nonpos hq, Real.sqrt_eq_zero_of_nonpos hMn]

omit [Fintype n] in
/-- A lower scalar Loewner bound bounds every diagonal entry from below. -/
theorem le_re_diag_of_smul_one_le {H : Matrix n n 𝕜} {m : ℝ}
    (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (i : n) : m ≤ re (H i i) := by
  have h : 0 ≤ H i i - m := by
    simpa [real_smul_eq_coe_mul] using (Matrix.le_iff.mp hm).diag_nonneg (i := i)
  simpa using (nonneg_iff.mp h).1

omit [Fintype n] in
/-- An upper scalar Loewner bound bounds every diagonal entry from above. -/
theorem re_diag_le_of_le_smul_one {H : Matrix n n 𝕜} {M : ℝ}
    (hM : H ≤ (M : 𝕜) • (1 : Matrix n n 𝕜)) (i : n) : re (H i i) ≤ M := by
  have h : 0 ≤ (M : 𝕜) - H i i := by
    simpa [real_smul_eq_coe_mul] using (Matrix.le_iff.mp hM).diag_nonneg (i := i)
  simpa using (nonneg_iff.mp h).1

/-- A bound on the energy norm gives a coordinate sup-norm bound. -/
theorem norm_le_div_sqrt_of_energyNorm_le {H : Matrix n n 𝕜} {m B : ℝ}
    (hm0 : 0 < m) (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H) (v : n → 𝕜)
    (hv : energyNorm H v ≤ B) :
    ‖v‖ ≤ B / Real.sqrt m := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hm0)]
  simpa [mul_comm] using (sqrt_mul_norm_le_energyNorm hm v).trans hv

/-- If `H ≥ m • 1` with `0 < m` and `energyNorm H (f x) → 0` along `l`, then `f → 0`
along `l`. -/
theorem tendsto_zero_of_tendsto_energyNorm {α : Type*} {l : Filter α}
    {H : Matrix n n 𝕜} {m : ℝ} (hm0 : 0 < m) (hm : (m : 𝕜) • (1 : Matrix n n 𝕜) ≤ H)
    {f : α → n → 𝕜} (hf : Tendsto (fun x ↦ energyNorm H (f x)) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x ↦ (Real.sqrt m)⁻¹ * energyNorm H (f x))
    (fun x ↦ norm_nonneg (f x)) (fun x ↦ ?_) ?_
  · simpa [div_eq_inv_mul] using norm_le_div_sqrt_of_energyNorm_le hm0 hm (f x) le_rfl
  · simpa using tendsto_const_nhds.mul hf

end

end Matrix
