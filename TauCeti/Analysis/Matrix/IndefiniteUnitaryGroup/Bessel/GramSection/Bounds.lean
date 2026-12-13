/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Norm bounds for the Bessel Gram frame

Let `J = TauCeti.splitGram r (TauCeti.middleGram 1)` be the split form on the basis
`e₀, …, e_{r-1}, x_i (i ∈ κ), z, e*₀, …, e*_{r-1}`. The normalized frame
`N = TauCeti.besselNormalizedFrame k a t` is the sum of `t` at `(x_k, r)`, the matrix sending the
basis vector of index `j < r` to `e*_j` and the last one to `-z`, and the rank-one part
`-ā_j a_l w_l` in the rows `e_j`, with `w_l = 1/2` for `l < r` and `w_r = 1`. Each piece has
operator norm at most `1` or `‖a‖₂²`, so `‖N‖ ≤ 2 + ‖a‖₂²` when `|t| ≤ 1`. The Bessel Gram frame
`TauCeti.besselGramFrame k Z` is `N Z` for `a` the last row of `Z⁻¹` and
`t = (1 - |a_r|²) ^ (1/2)`, so `‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖²) ‖Z‖`.

Norms of matrices are `ℓ²` operator norms: the results are stated in the scope
`Matrix.Norms.L2Operator`, which users must open.

## Main results

* `TauCeti.norm_besselNormalizedFrame_le`: `‖besselNormalizedFrame k a t‖ ≤ 2 + ‖a‖₂²` if
  `‖t‖ ≤ 1`.
* `TauCeti.norm_besselGramFrame_le`: `‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖²) ‖Z‖`, for every `Z`.

## References

Adapted from `grh/src/New/Spanning/Bessel/GramSection.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `New.RealPlace.norm_sectionCoeff_le` and
`New.RealPlace.norm_diagLast_le`.
-/

public section

open Matrix Fin
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {r : ℕ} {κ : Type*} [DecidableEq κ]

/-- **The normalized Bessel frame is bounded**: if `‖t‖ ≤ 1`, then
`‖besselNormalizedFrame k a t‖ ≤ 2 + ‖a‖₂²` in the `ℓ²` operator norm, for every `a`. -/
theorem norm_besselNormalizedFrame_le [Fintype κ] (k : κ) (a : Fin (r + 1) → ℂ) {t : ℂ}
    (ht : ‖t‖ ≤ 1) : ‖besselNormalizedFrame k a t‖ ≤ 2 + ‖WithLp.toLp 2 a‖ ^ 2 := by
  have hsel {f : Fin (r + 1) → BesselIndex r κ} (hf : Function.Injective f) :
      ‖(1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix (Equiv.refl _) f‖ ≤ 1 :=
    (l2_opNorm_submatrix_le _ (Equiv.refl _).injective hf).trans l2_opNorm_one_le
  have hdiag {v : Fin (r + 1) → ℂ} (hv : ∀ l, ‖v l‖ ≤ 1) : ‖diagonal v‖ ≤ 1 :=
    l2_opNorm_diagonal_le zero_le_one hv
  have hg : Function.Injective (snoc (α := fun _ ↦ BesselIndex r κ) (fun j ↦ .inr (.inr j))
      (BesselIndex.z r κ)) := by
    intro a b h
    induction a using lastCases <;> induction b using lastCases <;> simp_all
  have h₁ := hdiag (v := snoc (1 : Fin r → ℂ) (-1)) fun l ↦ by induction l using lastCases <;> simp
  have h₂ := hdiag (v := snoc (1 : Fin r → ℂ) 0) fun l ↦ by induction l using lastCases <;> simp
  have h₃ := hdiag (v := snoc (fun _ : Fin r ↦ (2⁻¹ : ℂ)) 1) fun l ↦ by
    induction l using lastCases <;> norm_num
  have hstar : ‖WithLp.toLp 2 (star a)‖ = ‖WithLp.toLp 2 a‖ := by
    simp [EuclideanSpace.norm_eq]
  rw [besselNormalizedFrame_eq]
  grw [norm_sub_le, norm_add_le, l2_opNorm_single, ht, l2_opNorm_mul, hsel hg, h₁, l2_opNorm_mul,
    l2_opNorm_mul, l2_opNorm_mul, h₃, hsel besselFrame_injective, h₂, l2_opNorm_vecMulVec, hstar]
  linarith

/-- **The Bessel Gram frame is bounded**: `‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖²) ‖Z‖` in the
`ℓ²` operator norm, for every square matrix `Z`. -/
theorem norm_besselGramFrame_le [Fintype κ] (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    ‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖ ^ 2) * ‖Z‖ := by
  have ht : ‖((Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (by linarith [sq_nonneg ‖Z⁻¹ (last r) (last r)‖])
  have hrow : ‖WithLp.toLp 2 (Z⁻¹ (last r))‖ ≤ ‖Z⁻¹‖ := by
    have hrep : replicateRow Unit (Z⁻¹ (last r)) = Z⁻¹.submatrix (fun _ ↦ last r) id := by
      ext; rfl
    rw [← l2_opNorm_replicateRow (ι := Unit), hrep]
    exact l2_opNorm_submatrix_le Z⁻¹ (Function.injective_of_subsingleton _)
      Function.injective_id
  rw [besselGramFrame_def]
  grw [l2_opNorm_mul, norm_besselNormalizedFrame_le k _ ht,
    pow_le_pow_left₀ (norm_nonneg _) hrow 2]

end TauCeti
