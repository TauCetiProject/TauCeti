/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Logarithmic singular-value gaps of invertible matrices

For an invertible real or complex matrix `g` with singular values `σ₁ ≥ σ₂ ≥ ⋯`, the `k`-th gap
is `log (σₖ / σₖ₊₁)`. It is nonnegative, and it is zero for `k = 0` and for `k` at least the size
of the matrix.

## References

* K. Tsouvalas, *Robust quasi-isometric embeddings inapproximable by Anosov representations*,
  arXiv:2402.09339, §2.1.
* J. Bochi, R. Potrie and A. Sambarino, *Anosov representations and dominated splittings*,
  J. Eur. Math. Soc. 21 (2019), arXiv:1605.01742, §3.1.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The logarithm of the ratio of the `k`-th to the `(k + 1)`-st singular value, numbered from one.
Mathlib numbers singular values from zero, so these are its values at `k - 1` and `k`.
The gap is zero for `k = 0` and for `k` at least the size of the matrix. -/
noncomputable def singularValueGap (k : ℕ) (g : GL n 𝕜) : ℝ :=
  Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) /
    (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k)

/-- The gap in terms of Mathlib's singular values, which are numbered from zero. -/
theorem singularValueGap_def (k : ℕ) (g : GL n 𝕜) :
    singularValueGap k g =
      Real.log ((toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) /
        (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k) :=
  (rfl)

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
