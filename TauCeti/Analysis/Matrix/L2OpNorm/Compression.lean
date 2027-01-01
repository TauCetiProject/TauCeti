/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Operator norms of compressions

Euclidean operator norm bounds for products of rectangular matrices of bounded norm, and for the
compressions `Vᴴ X W` of a matrix `X` by matrices `V` and `W` of bounded norm. Gram matrices `Vᴴ V`
control the norms of their factors, `‖V‖ ^ 2 = ‖Vᴴ V‖`.

## Main results

* `Matrix.l2_opNorm_mul_le_of_le`: `‖X Y‖ ≤ c d` from bounds for the factors.
* `Matrix.l2_opNorm_conjTranspose_mul_mul_le`: `‖Vᴴ X W‖ ≤ d c d'` from bounds for the factors.
* `Matrix.l2_opNorm_conjTranspose_mul_of_isStarNormal`: `‖Nᴴ U‖ = ‖N U‖` for a normal matrix `N`.
* `Matrix.conjTranspose_replicateCol_mul_replicateCol_self`: the Gram matrix of a single column `u`
  is the scalar `∑ i, ‖u i‖ ^ 2`.
* `Filter.Tendsto.exists_eventually_l2_opNorm_le_of_conjTranspose_mul_self`: matrices with
  convergent Gram matrices are eventually bounded in norm.
* `Filter.Eventually.tendsto_conjTranspose_mul_zero`: products `Vᴴ Y` of bounded matrices `V` and
  matrices `Y` of norm tending to `0` tend to `0`.
* `Filter.Eventually.tendsto_conjTranspose_mul_mul_zero`: compressions of matrices of norm tending
  to `0` by bounded matrices tend to `0`.
* `Matrix.tendsto_conjTranspose_sub_mul_sub`: limits of Gram matrices do not change when matrices of
  norm tending to `0` are added.
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The norm of a product of rectangular matrices is at most the product of bounds for the norms of
the factors. -/
theorem l2_opNorm_mul_le_of_le {p : Type*} [Fintype p] [DecidableEq n] {X : Matrix p n 𝕜}
    {Y : Matrix n m 𝕜} {c d : ℝ} (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ d) : ‖X * Y‖ ≤ c * d :=
  (l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg hX hY (norm_nonneg _) ((norm_nonneg _).trans hY))

/-- The norm of `Vᴴ X W` is at most the product of bounds for the norms of the factors. -/
theorem l2_opNorm_conjTranspose_mul_mul_le {n' m' : Type*} [Fintype n'] [DecidableEq n']
    [Fintype m'] [DecidableEq m'] {V : Matrix n m 𝕜} {X : Matrix n n' 𝕜} {W : Matrix n' m' 𝕜}
    {d c d' : ℝ} (hV : ‖V‖ ≤ d) (hX : ‖X‖ ≤ c) (hW : ‖W‖ ≤ d') : ‖Vᴴ * X * W‖ ≤ d * c * d' := by
  classical
  exact l2_opNorm_mul_le_of_le
    (l2_opNorm_mul_le_of_le ((l2_opNorm_conjTranspose V).trans_le hV) hX) hW

/-- For a normal matrix `N`, the products `Nᴴ U` and `N U` have the same norm. -/
theorem l2_opNorm_conjTranspose_mul_of_isStarNormal {N : Matrix n n 𝕜} (hN : IsStarNormal N)
    (U : Matrix n m 𝕜) : ‖Nᴴ * U‖ = ‖N * U‖ := by
  -- The two products have the same Gram matrix.
  have hgram : (Nᴴ * U)ᴴ * (Nᴴ * U) = (N * U)ᴴ * (N * U) := by
    have h : N * Nᴴ = Nᴴ * N := (star_comm_self' N).symm
    calc (Nᴴ * U)ᴴ * (Nᴴ * U) = Uᴴ * (N * Nᴴ) * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (N * U)ᴴ * (N * U) := by simp only [h, conjTranspose_mul, Matrix.mul_assoc]
  refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self, hgram]

omit [DecidableEq m] in
/-- The Gram matrix of the single column `u` is the scalar `∑ i, ‖u i‖ ^ 2`. In particular it is `1`
for a unit vector `u`. -/
theorem conjTranspose_replicateCol_mul_replicateCol_self {ι : Type*} [Unique ι] [DecidableEq ι]
    (u : n → 𝕜) : (replicateCol ι u)ᴴ * replicateCol ι u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : 𝕜) • 1 := by
  rw [conjTranspose_replicateCol_mul_replicateCol, ofReal_sum_norm_sq_eq_dotProduct_star_self]

/-- If the Gram matrices `(V k)ᴴ * V k` of matrices with a fixed column type converge, then the
matrices `V k` are eventually bounded in norm. -/
theorem _root_.Filter.Tendsto.exists_eventually_l2_opNorm_le_of_conjTranspose_mul_self {κ : Type*}
    {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] {V : ∀ k, Matrix (ι k) m 𝕜}
    {C : Matrix m m 𝕜} (h : Tendsto (fun k ↦ (V k)ᴴ * V k) l (𝓝 C)) :
    ∃ c, ∀ᶠ k in l, ‖V k‖ ≤ c := by
  refine ⟨√(‖C‖ + 1), (h.norm.eventually_le_const (lt_add_one _)).mono fun k hk ↦ ?_⟩
  exact Real.le_sqrt_of_sq_le (by rwa [sq, ← l2_opNorm_conjTranspose_mul_self])

/-- Let matrices `V k` with a fixed column type be bounded in norm. If the norms of the matrices
`Y k`, also with a fixed column type, tend to `0`, then `(V k)ᴴ * Y k` tends to `0`. -/
theorem _root_.Filter.Eventually.tendsto_conjTranspose_mul_zero {κ m' : Type*} [Fintype m']
    [DecidableEq m'] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)]
    {V : ∀ k, Matrix (ι k) m 𝕜} {d : ℝ} (hV : ∀ᶠ k in l, ‖V k‖ ≤ d) {Y : ∀ k, Matrix (ι k) m' 𝕜}
    (hY : Tendsto (fun k ↦ ‖Y k‖) l (𝓝 0)) : Tendsto (fun k ↦ (V k)ᴴ * Y k) l (𝓝 0) := by
  classical
  exact squeeze_zero_norm' (hV.mono fun k hk ↦
    l2_opNorm_mul_le_of_le ((l2_opNorm_conjTranspose _).trans_le hk) le_rfl)
    (mul_zero d ▸ hY.const_mul d)

/-- Let matrices `V k` and `W k` with fixed column types be bounded in norm. If the norms of the
matrices `X k` tend to `0`, then the compressions `(V k)ᴴ (X k) (W k)` tend to `0`. -/
theorem _root_.Filter.Eventually.tendsto_conjTranspose_mul_mul_zero {κ m' : Type*} [Fintype m']
    [DecidableEq m'] {l : Filter κ} {ι ι' : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
    [∀ k, DecidableEq (ι' k)] {V : ∀ k, Matrix (ι k) m 𝕜} {W : ∀ k, Matrix (ι' k) m' 𝕜} {d d' : ℝ}
    (hV : ∀ᶠ k in l, ‖V k‖ ≤ d) (hW : ∀ᶠ k in l, ‖W k‖ ≤ d') {X : ∀ k, Matrix (ι k) (ι' k) 𝕜}
    (hX : Tendsto (fun k ↦ ‖X k‖) l (𝓝 0)) : Tendsto (fun k ↦ (V k)ᴴ * X k * W k) l (𝓝 0) := by
  exact squeeze_zero_norm' (hV.mp (hW.mono fun k hk' hk ↦
    l2_opNorm_conjTranspose_mul_mul_le hk le_rfl hk'))
    (by simpa using (hX.const_mul d).mul_const d')

/-- If the Gram matrices of `X k` tend to `C` and the norms of `Y k` tend to `0`, then the Gram
matrices of `Y k - X k` tend to `C` as well. -/
theorem tendsto_conjTranspose_sub_mul_sub {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ k, Fintype (ι k)] {X Y : ∀ k, Matrix (ι k) m 𝕜} {C : Matrix m m 𝕜}
    (hC : Tendsto (fun k ↦ (X k)ᴴ * X k) l (𝓝 C)) (hY : Tendsto (fun k ↦ ‖Y k‖) l (𝓝 0)) :
    Tendsto (fun k ↦ (Y k - X k)ᴴ * (Y k - X k)) l (𝓝 C) := by
  obtain ⟨c, hc⟩ := hC.exists_eventually_l2_opNorm_le_of_conjTranspose_mul_self
  have h₁ := hc.tendsto_conjTranspose_mul_zero hY
  have h₂ := (hY.eventually_le_const one_pos).tendsto_conjTranspose_mul_zero hY
  have h₃ := (continuous_id.matrix_conjTranspose.tendsto 0).comp h₁
  have h := ((h₂.sub h₁).sub h₃).add hC
  rw [sub_zero, id, conjTranspose_zero, sub_zero, zero_add] at h
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_apply, id, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
  abel

end Matrix
