/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Norm bounds for powers of positive elements

For positive exponents, the norm controls the comparison between two powers of a
nonnegative element of a C⋆-algebra. The square root of a positive contraction is a contraction
(`CFC.norm_sqrt_le_one`). In a normed real `⋆`-algebra with an isometric real continuous
functional calculus, nonpositive real powers of an element above `1` are contractions
(`CFC.norm_rpow_le_one_of_one_le_of_nonpos`).
-/

public section

open scoped NNReal

namespace CFC

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {p q : ℝ≥0}

/-- The square root of a positive contraction is a contraction. -/
theorem norm_sqrt_le_one {a : B} (ha : 0 ≤ a) (h : ‖a‖ ≤ 1) : ‖sqrt a‖ ≤ 1 := by
  rw [norm_sqrt a ha]
  exact Real.sqrt_le_one.mpr h

/-- Higher powers of a positive element are bounded by lower powers scaled by
`‖x‖₊ ^ ((q : ℝ) - p)`. -/
theorem nnrpow_le_nnNorm_rpow_smul {x : B} (hx : 0 ≤ x)
    (hp : 0 < p) (hpq : p ≤ q) :
    x ^ q ≤ (‖x‖₊ ^ ((q : ℝ) - p)) • x ^ p := by
  rcases hpq.eq_or_lt with rfl | h
  · simp
  have hd := tsub_pos_of_lt h
  have hh := half_pos hp
  have hq : x ^ (p / 2) * x ^ (q - p) * x ^ (p / 2) = x ^ q := by
    rw [← CFC.nnrpow_add hh hd, ← CFC.nnrpow_add (add_pos hh hd) hh,
      add_right_comm, add_halves, add_tsub_cancel_of_le hpq]
  have hsq : x ^ (p / 2) * x ^ (p / 2) = x ^ p := by
    rw [← CFC.nnrpow_add hh hh, add_halves]
  have hn : ‖x ^ (q - p)‖ = (↑(‖x‖₊ ^ ((q : ℝ) - p)) : ℝ) := by
    rw [← coe_nnNorm, CFC.nnNorm_nnrPow x hd hx, NNReal.coe_sub hpq]
  have hs := (CFC.nnrpow_nonneg (a := x) (x := p / 2)).isSelfAdjoint.star_eq
  simpa only [hs, hq, hsq, hn, NNReal.smul_def] using
    CStarAlgebra.star_left_conjugate_le_norm_smul (x ^ (p / 2)) (x ^ (q - p))

section Isometric

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [PartialOrder A]
  [StarOrderedRing A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Nonpositive real powers of an element above `1` are contractions, when the real continuous
functional calculus is isometric: the spectrum lies in `[1, ∞)`, where `r ^ s ≤ 1`. -/
theorem norm_rpow_le_one_of_one_le_of_nonpos {P : A} (hP : 1 ≤ P) {s : ℝ} (hs : s ≤ 0) :
    ‖P ^ s‖ ≤ 1 := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  rw [rpow_eq_cfc_real hP₀]
  refine norm_cfc_le zero_le_one fun r hr ↦ ?_
  have hr₁ : 1 ≤ r := (one_le_iff (R := ℝ) P).mp hP r hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) s)] using
    Real.rpow_le_one_of_one_le_of_nonpos hr₁ hs

end Isometric

end CFC
