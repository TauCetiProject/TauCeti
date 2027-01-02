/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Logarithmic singular-value gaps of invertible matrices

For an invertible real or complex matrix with singular values `σ₁ ≥ σ₂ ≥ ⋯`, the gap at
`0 < k ∧ k < Fintype.card n` is `log (σₖ / σₖ₊₁)`. A lower bound on this gap measures how much
one singular value dominates the next. Invertibility ensures both are positive.

The gap is always nonnegative. At zero both indices refer to the first singular value,
since natural subtraction gives `0 - 1 = 0`. At and beyond the matrix size the denominator
vanishes. In both cases the gap is zero.

## References

* K. Tsouvalas, *Robust quasi-isometric embeddings inapproximable by Anosov representations*,
  arXiv:2402.09339, §2.1.
* J. Bochi, R. Potrie and A. Sambarino, *Anosov representations and dominated splittings*,
  J. Eur. Math. Soc. 21 (2019), arXiv:1605.01742, §3.1.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The logarithmic gap between consecutive singular values for `0 < k ∧ k < Fintype.card n`.
Mathlib numbers singular values from zero, so their indices are `k - 1` and `k`.
At zero both indices are zero. The gap also vanishes at and beyond the matrix size. -/
noncomputable def singularValueGap (k : ℕ) (g : GL n 𝕜) : ℝ :=
  Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) /
    (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k)

/-- The gap in terms of Mathlib's singular values, which are numbered from zero. -/
theorem singularValueGap_def (k : ℕ) (g : GL n 𝕜) :
    singularValueGap k g =
      Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) /
        (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k) :=
  (rfl)

/-- The gap is the difference of the logarithms at indices `k - 1` and `k`.
These indices are consecutive for positive `k` and coincide at zero. -/
theorem singularValueGap_eq_log_sub_log {k : ℕ} (hk : k < Fintype.card n) (g : GL n 𝕜) :
    singularValueGap k g =
      Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1)) -
        Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues k) := by
  rw [singularValueGap_def,
    Real.log_div
      (singularValues_toEuclideanLin_pos g.det_ne_zero ((Nat.sub_le k 1).trans_lt hk)).ne'
      (singularValues_toEuclideanLin_pos g.det_ne_zero hk).ne']

/-- For positive `k` below the matrix size, a lower bound for the gap compares consecutive
singular values by an exponential factor. At zero it compares the first value with itself. -/
theorem le_singularValueGap_iff {k : ℕ} (hk : k < Fintype.card n) (g : GL n 𝕜) (t : ℝ) :
    t ≤ singularValueGap k g ↔
      Real.exp t * (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k ≤
        (toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) := by
  have hpos := singularValues_toEuclideanLin_pos g.det_ne_zero hk
  rw [singularValueGap_def, Real.le_log_iff_exp_le
    (div_pos (singularValues_toEuclideanLin_pos g.det_ne_zero ((Nat.sub_le k 1).trans_lt hk)) hpos),
    le_div_iff₀ hpos]

/-- Singular-value gaps are nonnegative. -/
theorem singularValueGap_nonneg (k : ℕ) (g : GL n 𝕜) : 0 ≤ singularValueGap k g := by
  rw [singularValueGap_def]
  set T := toEuclideanLin (g : Matrix n n 𝕜)
  rcases (T.singularValues_nonneg k).eq_or_lt with h | h
  · simp [← h]
  · exact Real.log_nonneg ((one_le_div h).2 (T.singularValues_antitone (Nat.sub_le k 1)))

/-- The gap with index zero is zero. -/
@[simp]
theorem singularValueGap_zero (g : GL n 𝕜) : singularValueGap 0 g = 0 := by
  simp [singularValueGap_def]

/-- The gap is zero when its index is at least the size of the matrix. -/
@[simp]
theorem singularValueGap_of_card_le {k : ℕ} (hk : Fintype.card n ≤ k) (g : GL n 𝕜) :
    singularValueGap k g = 0 := by
  rw [singularValueGap_def, LinearMap.singularValues_of_finrank_le (i := k) _ (by simpa using hk),
    div_zero, Real.log_zero]

end Matrix.GeneralLinearGroup
