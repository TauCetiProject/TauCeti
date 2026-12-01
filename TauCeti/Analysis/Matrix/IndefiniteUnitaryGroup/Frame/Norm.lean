/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# Operator norm control by a split frame and its dual

For the split Hermitian form with middle block `diag(1, …, 1, −1)`, the lengths of
`g⁻¹ eᵢ`, `g⁻¹ eᵢ*`, and `g⁻¹ z` control `‖g‖` without a factor from the positive middle
block. The key is that the difference between the identity and the Gram matrix is supported
on the negative directions. Transporting this difference by the inverse isometry controls
the Euclidean norm of the whole matrix.

The frame estimate is the one in `New.norm_add_one_le_of_mem_frameBox` of lsernau/grh-lean
(`grh/src/New/Spanning/Bessel/Basic.lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TauCeti

variable {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] {r : ℕ}

local notation "J" => splitGram r (middleGram (κ := κ) (1 : 𝕜))

/-- Bound the squared column lengths after applying a matrix to the split-frame defect. -/
private theorem sum_norm_sq_mul_splitFrameDefect_le
    (A : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜) {L : ℝ}
    (hframe : ∀ a : Fin (r + 1), ‖WithLp.toLp 2 (A.col (besselFrame a))‖ ≤ L)
    (hdual : ∀ i : Fin r, ‖WithLp.toLp 2 (A.col (Sum.inr (Sum.inr i)))‖ ≤ L) :
    ∑ j, ‖WithLp.toLp 2 ((A * splitFrameDefect r).col j)‖ ^ 2 ≤
      (r : ℝ) * (2 * L) ^ 2 + 2 * L ^ 2 := by
  have hbound₁ (i : Fin r) :
      ‖WithLp.toLp 2 ((A * splitFrameDefect r).col (Sum.inl i))‖ ≤ 2 * L := by
    rw [col_mul_splitFrameDefect_inl, WithLp.toLp_sub]
    have hi : ‖WithLp.toLp 2 (A.col (Sum.inl i))‖ ≤ L := by
      simpa only [besselFrame_castSucc] using hframe i.castSucc
    exact (norm_sub_le _ _).trans (by linarith [hdual i])
  have hbound₂ (u : Unit ⊕ Unit) :
      ‖WithLp.toLp 2 ((A * splitFrameDefect r).col (Sum.inr u))‖ ≤ L := by
    rw [col_mul_splitFrameDefect_inr]
    simpa only [besselFrame_last] using hframe (Fin.last r)
  rw [Fintype.sum_sum_type]
  have h₁ := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    pow_le_pow_left₀ (norm_nonneg _) (hbound₁ i) 2)
  have h₂ := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) ↦
    pow_le_pow_left₀ (norm_nonneg _) (hbound₂ u) 2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_unit, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h₁ h₂
  simpa only [one_add_one_eq_two] using add_le_add h₁ h₂

/-- If the inverse of a split isometry sends all Bessel frame vectors and all dual
hyperbolic vectors into the Euclidean ball of radius `L`, its operator norm plus one is
at most `8 (r + 1) L`, independently of the dimension of the positive middle block. -/
theorem _root_.Matrix.unitaryGroupOf.norm_add_one_le_of_besselFrame
    (g : unitaryGroupOf (J : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)) {L : ℝ}
    (hframe : ∀ a : Fin (r + 1),
      ‖WithLp.toLp 2 (((g⁻¹).val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜).col
        (besselFrame a))‖ ≤ L)
    (hdual : ∀ i : Fin r,
      ‖WithLp.toLp 2 (((g⁻¹).val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜).col
        (Sum.inr (Sum.inr i)))‖ ≤ L) :
    ‖(g.val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)‖ + 1 ≤ 8 * ((r : ℝ) + 1) * L := by
  let A : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜 := (g⁻¹).val
  have hunit : (J : Matrix _ _ 𝕜) ∈ unitary (Matrix _ _ 𝕜) :=
    splitGram_middleGram_one_mem_unitary r
  have hsq := Matrix.unitaryGroupOf.l2_opNorm_sq_le_one_add_sum_norm_sq_of_defect g⁻¹ hunit
    (one_sub_splitGram_eq_defect (R := 𝕜) (κ := κ) r)
  have hsum : ‖A‖ ^ 2 ≤ 1 + (r : ℝ) * (2 * L) ^ 2 + 2 * L ^ 2 := by
    rw [add_assoc]
    exact hsq.trans (add_le_add (le_refl 1) (sum_norm_sq_mul_splitFrameDefect_le A hframe hdual))
  -- The distinguished frame vector has self-pairing `-1`, forcing `L ≥ 1`.
  have hL : 1 ≤ L := by
    let z := BesselIndex.z r κ
    let v : EuclideanSpace 𝕜 (BesselIndex r κ) := WithLp.toLp 2 (A.col z)
    let w := (EuclideanSpace.equiv (BesselIndex r κ) 𝕜).symm (J *ᵥ WithLp.ofLp v)
    have hzw : ⟪v, w⟫_𝕜 = -1 := by
      have hzJ := (mem_unitaryGroupOf_iff_forall_dotProduct.mp (g⁻¹).property)
        (Pi.single z 1) (Pi.single z 1)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa [v, w, A, mulVec_single_one, Pi.star_single, z, BesselIndex.z] using hzJ
    have hnorm : ‖(J : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)‖ = 1 :=
      CStarRing.norm_coe_unitary ⟨_, hunit⟩
    have hw : ‖w‖ ≤ ‖v‖ := by
      simpa only [w, hnorm, one_mul] using Matrix.l2_opNorm_mulVec J v
    have hv := norm_inner_le_norm (𝕜 := 𝕜) v w
    rw [hzw, norm_neg, norm_one] at hv
    have hz : 1 ≤ ‖v‖ := (sq_le_sq₀ zero_le_one (norm_nonneg v)).mp (by
      simpa only [sq, one_mul] using hv.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg v)))
    exact hz.trans (by simpa only [besselFrame_last] using hframe (Fin.last r))
  have hL₂ : 1 ≤ L ^ 2 := by nlinarith
  have hr : 0 ≤ (r : ℝ) := by positivity
  have hAL : ‖A‖ ≤ 4 * ((r : ℝ) + 1) * L := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [mul_nonneg hr (sq_nonneg L), mul_nonneg (sq_nonneg (r : ℝ)) (sq_nonneg L)]
  rw [← norm_val_inv_of_mem_unitaryGroupOf hunit g.property]
  have hscale : 1 ≤ ((r : ℝ) + 1) * L := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hL)]
  exact (add_le_add hAL hscale).trans (by linarith)

end TauCeti
