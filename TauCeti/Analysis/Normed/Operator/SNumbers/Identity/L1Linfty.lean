/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Duality
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.InnerProductSpace.PiL2.PeakedVector

/-!
# Widths of the identity from `ℓ₁^N` to `ℓ∞^N`

For a finite index type `ι` with `N` elements and `n < N`, the Gelfand, Kolmogorov and
approximation numbers of the coordinate identity from `ℓ₁^N` to `ℓ∞^N`, over `ℝ` or `ℂ`, are at
least `1 / (1 + √((N - 1) n / (N - n)))`:

* `TauCeti.le_gelfandNumber_id_one_top`,
* `TauCeti.le_kolmogorovNumber_id_one_top` (Pinkus),
* `TauCeti.le_singularValue_id_one_top`.

So for `n` up to a fixed proportion of `N` these numbers are at least of the order `n ^ (-1/2)`.
For `n = 0` the bound is the norm `1` of the identity.

The identity is its own transpose, so its Kolmogorov and Gelfand numbers agree by the transpose
duality, and it is enough to bound the norm of the identity from below on a subspace `M` of
codimension at most `n`. By `Submodule.exists_mem_ne_zero_finrank_mul_norm_sq_le`, `M` contains
`x ≠ 0` and a coordinate `k` with `(N - n) ‖x‖₂² ≤ N ‖x k‖²`. The other `N - 1` coordinates then
have a sum of squares at most `n / (N - n) ‖x k‖²`, and by the Cauchy–Schwarz inequality
`‖x‖₁ ≤ (1 + √((N - 1) n / (N - n))) ‖x k‖`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Springer, 1985, Chapter VI, Theorem 2.13.
-/

public section

open Finset Module
open scoped ENNReal NNReal

namespace TauCeti

/-- A vector `x` with `(N - n) ∑ᵢ ‖x i‖² ≤ N ‖x k‖²` for a coordinate `k` satisfies
`∑ᵢ ‖x i‖ ≤ (1 + √((N - 1) n / (N - n))) ‖x k‖`. -/
private theorem sum_norm_le_of_mul_sum_sq_le {E : Type*} [SeminormedAddGroup E]
    {ι : Type*} [Fintype ι] {n : ℕ} (hn : n < Fintype.card ι) {x : ι → E} {k : ι}
    (hx : ((Fintype.card ι : ℝ) - n) * ∑ i, ‖x i‖ ^ 2 ≤ Fintype.card ι * ‖x k‖ ^ 2) :
    ∑ i, ‖x i‖ ≤
      (1 + √(((Fintype.card ι : ℝ) - 1) * n / ((Fintype.card ι : ℝ) - n))) * ‖x k‖ := by
  classical
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) - n := sub_pos.mpr (by exact_mod_cast hn)
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  have hcard : (#(univ.erase k) : ℝ) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Nat.cast_pred (by exact_mod_cast h1)]
  rw [← add_sum_erase _ _ (mem_univ k)] at hx ⊢
  have hrest : ∑ i ∈ univ.erase k, ‖x i‖ ^ 2 ≤ n / ((Fintype.card ι : ℝ) - n) * ‖x k‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    linarith
  rw [add_mul, one_mul]
  gcongr
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) n.cast_nonneg) hN.le)]
  calc (∑ i ∈ univ.erase k, ‖x i‖) ^ 2 ≤ #(univ.erase k) * ∑ i ∈ univ.erase k, ‖x i‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ ((Fintype.card ι : ℝ) - 1) * (n / ((Fintype.card ι : ℝ) - n) * ‖x k‖ ^ 2) := by
        rw [hcard]
        exact mul_le_mul_of_nonneg_left hrest (by linarith)
    _ = ((Fintype.card ι : ℝ) - 1) * n / ((Fintype.card ι : ℝ) - n) * ‖x k‖ ^ 2 := by ring

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The `n`-th Gelfand number of the identity from `ℓ₁^N` to `ℓ∞^N` is at least
`1 / (1 + √((N - 1) n / (N - n)))`, for `n < N`. -/
theorem le_gelfandNumber_id_one_top {n : ℕ} (hn : n < Fintype.card ι) :
    1 / (1 + √(((Fintype.card ι : ℝ) - 1) * n / ((Fintype.card ι : ℝ) - n))) ≤
      ((matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)).gelfandNumber n : ℝ) := by
  set c : ℝ := 1 + √(((Fintype.card ι : ℝ) - 1) * n / ((Fintype.card ι : ℝ) - n))
  have hc0 : 0 < c := by positivity
  suffices h : (1 / c).toNNReal ≤ (matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)).gelfandNumber n from
    Real.toNNReal_le_iff_le_coe.mp h
  refine ContinuousLinearMap.le_gelfandNumber_iff.mpr fun M _ hM ↦
    Real.toNNReal_le_iff_le_coe.mpr ?_
  -- Move `M` to `ℓ₂^N`, and take a vector with a large coordinate there.
  let e : PiLp 1 (fun _ : ι ↦ 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι :=
    (WithLp.linearEquiv 1 𝕜 (ι → 𝕜)).trans (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
  have hdim : Fintype.card ι ≤ n + finrank 𝕜 (M.map e.toLinearMap) := by
    have h1 : finrank 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜) ⧸ M) ≤ n := finrank_le_of_rank_le hM
    have h2 := M.finrank_quotient_add_finrank
    rw [e.finrank_eq, finrank_euclideanSpace] at h2
    rw [LinearEquiv.finrank_map_eq]
    omega
  have hbot : M.map e.toLinearMap ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨y, hy, hy0, k, hk⟩ := Submodule.exists_mem_ne_zero_finrank_mul_norm_sq_le hbot
  obtain ⟨x, hxM, rfl⟩ := Submodule.mem_map.mp hy
  have hek (i : ι) : e x i = x i := by simp [e]
  have hx0 : x ≠ 0 := fun h ↦ hy0 (by simp [h])
  have hsum : ‖x‖ ≤ c * ‖x k‖ := by
    rw [PiLp.norm_eq_of_L1]
    refine sum_norm_le_of_mul_sum_sq_le hn (le_trans ?_ (by simpa [hek] using hk))
    have : (Fintype.card ι : ℝ) - n ≤ finrank 𝕜 (M.map e.toLinearMap) :=
      sub_le_iff_le_add'.mpr (by exact_mod_cast hdim)
    have hx : ∑ i, ‖x i‖ ^ 2 = ‖e x‖ ^ 2 := by simp only [EuclideanSpace.norm_sq_eq, hek]
    rw [hx]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hT : ‖x k‖ ≤ ‖matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜) x‖ := by
    simpa using PiLp.norm_apply_le (matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜) x) k
  have hop := ((matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)) ∘L M.subtypeL).le_opNorm ⟨x, hxM⟩
  rw [coe_nnNorm, div_le_iff₀ hc0]
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hx0)
  calc 1 * ‖x‖ ≤ c * ‖matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜) x‖ := by
        rw [one_mul]
        exact hsum.trans (by gcongr)
    _ ≤ c * (‖(matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)) ∘L M.subtypeL‖ * ‖x‖) := by
        gcongr
        exact hop
    _ = _ := by ring

/-- **Pinkus's lower bound.** The `n`-th Kolmogorov number of the identity from `ℓ₁^N` to `ℓ∞^N`
is at least `1 / (1 + √((N - 1) n / (N - n)))`, for `n < N`. -/
theorem le_kolmogorovNumber_id_one_top {n : ℕ} (hn : n < Fintype.card ι) :
    1 / (1 + √(((Fintype.card ι : ℝ) - 1) * n / ((Fintype.card ι : ℝ) - n))) ≤
      ((matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)).kolmogorovNumber n : ℝ) := by
  rw [kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose (p' := ∞) (q' := 1),
    Matrix.transpose_one]
  exact le_gelfandNumber_id_one_top hn

/-- The `n`-th approximation number of the identity from `ℓ₁^N` to `ℓ∞^N` is at least
`1 / (1 + √((N - 1) n / (N - n)))`, for `n < N`. -/
theorem le_singularValue_id_one_top {n : ℕ} (hn : n < Fintype.card ι) :
    1 / (1 + √(((Fintype.card ι : ℝ) - 1) * n / ((Fintype.card ι : ℝ) - n))) ≤
      ((matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)).singularValue n : ℝ) :=
  (le_gelfandNumber_id_one_top hn).trans
    (by exact_mod_cast ContinuousLinearMap.gelfandNumber_le_singularValue _ n)

end TauCeti
