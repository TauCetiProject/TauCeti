/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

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
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

namespace Matrix.unitaryGroupOf

/-- For a Hermitian involution `J` with `1 - J = D Dᴴ`, the squared operator norm of a
`J`-isometry is bounded by one plus the squared Euclidean lengths of the columns of `g D`. -/
theorem l2_opNorm_sq_le_one_add_sum_norm_sq_of_defect {𝕜 n m : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n 𝕜} (g : unitaryGroupOf J) {D : Matrix n m 𝕜}
    (hunit : J ∈ unitary (Matrix n n 𝕜)) (hD : 1 - J = D * Dᴴ) :
    ‖(g.val : Matrix n n 𝕜)‖ ^ 2 ≤
      1 + ∑ j, ‖WithLp.toLp 2 (((g.val : Matrix n n 𝕜) * D).col j)‖ ^ 2 := by
  let A : Matrix n n 𝕜 := g.val
  have hJ : Jᴴ = J := by
    have heq : 1 - Jᴴ = 1 - J := calc
      _ = (D * Dᴴ)ᴴ := by rw [← hD, conjTranspose_sub, conjTranspose_one]
      _ = _ := by rw [conjTranspose_mul, conjTranspose_conjTranspose, ← hD]
    exact sub_right_inj.mp heq
  have hJ₂ : J * J = 1 := by
    simpa only [star_eq_conjTranspose, hJ] using (Unitary.mem_iff.mp hunit).1
  have hconj : A * J * Aᴴ = J := by
    have h := mem_unitaryGroupOf_iff.mp
      ((star_mem_unitaryGroupOf_iff_of_mul_self_eq_one hJ₂).mpr g.property)
    simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h
  have hJn : ‖J‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [Subsingleton.elim J (0 : Matrix n n 𝕜)]
    · exact (CStarRing.norm_coe_unitary ⟨J, hunit⟩).le
  have hsplit : A * Aᴴ = J + (A * D) * (A * D)ᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc (A * D), Matrix.mul_assoc A D, ← hD,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hconj, add_sub_cancel]
  have htrace (B : Matrix n m 𝕜) : RCLike.re (trace (B * Bᴴ)) =
      ∑ j, ‖WithLp.toLp 2 (B.col j)‖ ^ 2 := by
    rw [re_trace_mul_conjTranspose_self, Finset.sum_comm]
    simp only [EuclideanSpace.norm_sq_eq, col_apply]
  have hnorm := (posSemidef_self_mul_conjTranspose (A * D)).l2_opNorm_pow_le_re_trace_pow
    1 (by simp)
  rw [pow_one, pow_one, htrace] at hnorm
  calc
    ‖A‖ ^ 2 = ‖A * Aᴴ‖ := by rw [l2_opNorm_mul_conjTranspose_self, sq]
    _ = ‖J + (A * D) * (A * D)ᴴ‖ := by rw [hsplit]
    _ ≤ 1 + ∑ j, ‖WithLp.toLp 2 ((A * D).col j)‖ ^ 2 :=
      (norm_add_le _ _).trans (add_le_add hJn hnorm)

end Matrix.unitaryGroupOf

namespace TauCeti

variable {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] {r : ℕ}

local notation "J" => splitGram r (middleGram (κ := κ) (1 : 𝕜))

/-- Columns of a factor for `1 - J`: the differences `eᵢ - eᵢ*` and two copies of `z`. -/
private def splitFrameDefect (r : ℕ) : Matrix (BesselIndex r κ) (Fin r ⊕ (Unit ⊕ Unit)) 𝕜 :=
  Matrix.of fun a j ↦ j.elim
    (fun i ↦ Pi.single (M := fun _ : BesselIndex r κ ↦ 𝕜) (Sum.inl i) 1 a -
      Pi.single (M := fun _ : BesselIndex r κ ↦ 𝕜) (Sum.inr (Sum.inr i)) 1 a)
    (fun _ ↦ (Pi.single (BesselIndex.z r κ) (1 : 𝕜) : BesselIndex r κ → 𝕜) a)

omit [Fintype κ] in
private theorem one_sub_splitGram_eq_defect (r : ℕ) :
    1 - splitGram r (middleGram (κ := κ) (1 : 𝕜)) =
      splitFrameDefect (𝕜 := 𝕜) (κ := κ) r * (splitFrameDefect r)ᴴ := by
  ext (i | (i | ⟨⟩) | i) (j | (j | ⟨⟩) | j) <;>
    simp [splitFrameDefect, Matrix.mul_apply, Fintype.sum_sum_type, Pi.single_apply,
      Matrix.one_apply, BesselIndex.z, one_add_one_eq_two]

/-- The length of the image of the distinguished negative unit vector is at least one. -/
private theorem one_le_norm_col_z
    (g : unitaryGroupOf (J : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)) :
    1 ≤ ‖WithLp.toLp 2 ((g.val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜).col
      (BesselIndex.z r κ))‖ := by
  let A : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜 := g.val
  let z := BesselIndex.z r κ
  let v : EuclideanSpace 𝕜 (BesselIndex r κ) := WithLp.toLp 2 (A.col z)
  let w := (EuclideanSpace.equiv (BesselIndex r κ) 𝕜).symm (J *ᵥ WithLp.ofLp v)
  have hzw : ⟪v, w⟫_𝕜 = -1 := by
    have hzJ := (mem_unitaryGroupOf_iff_forall_dotProduct.mp g.property)
      (Pi.single z 1) (Pi.single z 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [v, w, A, mulVec_single_one, Pi.star_single, z, BesselIndex.z] using hzJ
  have hnorm : ‖(J : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)‖ = 1 :=
    CStarRing.norm_coe_unitary ⟨_, splitGram_middleGram_one_mem_unitary r⟩
  have hw : ‖w‖ ≤ ‖v‖ := by
    simpa only [w, hnorm, one_mul] using Matrix.l2_opNorm_mulVec J v
  have hv := norm_inner_le_norm (𝕜 := 𝕜) v w
  rw [hzw, norm_neg, norm_one] at hv
  exact (sq_le_sq₀ zero_le_one (norm_nonneg v)).mp (by
    simpa only [sq, one_mul] using hv.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg v)))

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
  let D := splitFrameDefect (κ := κ) (𝕜 := 𝕜) r
  have hunit : (J : Matrix _ _ 𝕜) ∈ unitary (Matrix _ _ 𝕜) :=
    splitGram_middleGram_one_mem_unitary r
  have hsq := Matrix.unitaryGroupOf.l2_opNorm_sq_le_one_add_sum_norm_sq_of_defect g⁻¹ hunit
    (one_sub_splitGram_eq_defect (𝕜 := 𝕜) (κ := κ) r)
  have hcol₁ (i : Fin r) : (A * D).col (Sum.inl i) =
      A.col (Sum.inl i) - A.col (Sum.inr (Sum.inr i)) := by
    ext a
    simp [D, splitFrameDefect, col_apply, Matrix.mul_apply, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib]
  have hcol₂ (u : Unit ⊕ Unit) : (A * D).col (Sum.inr u) = A.col (BesselIndex.z r κ) := by
    ext a
    simp [D, splitFrameDefect, col_apply, Matrix.mul_apply, Pi.single_apply]
  have hbound₁ (i : Fin r) : ‖WithLp.toLp 2 ((A * D).col (Sum.inl i))‖ ≤ 2 * L := by
    rw [hcol₁, WithLp.toLp_sub]
    have hi : ‖WithLp.toLp 2 (A.col (Sum.inl i))‖ ≤ L := by
      simpa only [besselFrame_castSucc] using hframe i.castSucc
    exact (norm_sub_le _ _).trans (by linarith [hdual i])
  have hbound₂ (u : Unit ⊕ Unit) : ‖WithLp.toLp 2 ((A * D).col (Sum.inr u))‖ ≤ L := by
    rw [hcol₂]
    simpa only [besselFrame_last] using hframe (Fin.last r)
  have hsum : ‖A‖ ^ 2 ≤ 1 + (r : ℝ) * (2 * L) ^ 2 + 2 * L ^ 2 := by
    refine hsq.trans ?_
    rw [Fintype.sum_sum_type]
    have h₁ := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound₁ i) 2)
    have h₂ := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound₂ u) 2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_unit, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h₁ h₂
    linarith
  have hz : ‖WithLp.toLp 2 (A.col (BesselIndex.z r κ))‖ ≤ L := by
    simpa only [besselFrame_last] using hframe (Fin.last r)
  have hL : 1 ≤ L := (one_le_norm_col_z g⁻¹).trans hz
  have hL₂ : 1 ≤ L ^ 2 := by nlinarith
  have hr : 0 ≤ (r : ℝ) := by positivity
  have hAL : ‖A‖ ≤ 4 * ((r : ℝ) + 1) * L := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [mul_nonneg hr (sq_nonneg L), mul_nonneg (sq_nonneg (r : ℝ)) (sq_nonneg L)]
  rw [← norm_val_inv_of_mem_unitaryGroupOf hunit g.property]
  have hscale : 1 ≤ ((r : ℝ) + 1) * L := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hL)]
  exact (add_le_add hAL hscale).trans (by linarith)

end TauCeti
