/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Spreading

/-!
# Spanning by translates restricted to a large subspace

Select the restricted images directly. For `b² ≥ 4`, a spreading error of `3/(16 b²)`
and a missing source share of at most `1/(16 b²)` leave a missing target share at
most `1/b²` at cost `2 log(2 b²) dim W`. Here each map costs the dimension of the
**full** source. In particular this applies to the ramified source forms.

The all-scale statement with cost `5 log(1 + 2 b²) dim W` and missing share `4/b²`
is the estimate of `New.Data.enough_forms` in `New/Reduction/ShortAndEnough.lean` of
<https://github.com/lsernau/grh-lean> at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

open Module Finset

namespace TauCeti

private theorem two_le_log_two_mul_sq {b : ℝ} (hb : 4 ≤ b ^ 2) :
    2 ≤ Real.log (2 * b ^ 2) := by
  have h := Real.le_log_one_add_of_nonneg (x := 1) zero_le_one
  norm_num at h
  calc
    _ ≤ Real.log ((2 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num; linarith
    _ ≤ _ := Real.log_le_log (by norm_num) (by linarith)

public section

/-- **Few translates on a large source subspace.** For `b² ≥ 4`, the images of a subspace
of codimension at most `dim V / (16 b²)` can span all but `dim W / b²` dimensions at a
total cost of at most `2 log(2 b²) dim W`, counting each map at full source dimension. -/
theorem IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_map_of_four_le_sq
    {K V W Θ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {B : Θ → V →ₗ[K] W} {b : ℝ}
    (hB : IsSpread B (3 / (16 * b ^ 2))) (hb : 4 ≤ b ^ 2) (hV : 0 < finrank K V)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤
      (16 * b ^ 2)⁻¹ * finrank K V) :
    ∃ t : Finset Θ, #t * finrank K V ≤ 2 * Real.log (2 * b ^ 2) * finrank K W ∧
      (1 - 1 / b ^ 2) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, U.map (B s)) := by
  rcases (finrank K W).eq_zero_or_pos with hw | hw
  · exact ⟨∅, by simp [hw], by simp [hw]⟩
  have hb₂ : 0 < b ^ 2 := by linarith
  have hL := two_le_log_two_mul_sq hb
  have hη : 3 / (16 * b ^ 2) ≤ 1 / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hcost : (finrank K V : ℝ) ≤ 2 * Real.log (2 * b ^ 2) * finrank K W := by
    have hdim := hB.mul_finrank_le hw
    have hv := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (finrank K V))
    have hl := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (finrank K W))
    linarith only [hdim, hv, hl]
  obtain ⟨t, ht, hr⟩ :=
    hB.exists_card_mul_finrank_le_and_codim_biSup_map_le hV U hU hL hcost
  refine ⟨t, ht, ?_⟩
  have he : 2 * (3 / (16 * b ^ 2) + (16 * b ^ 2)⁻¹) +
      Real.exp (-Real.log (2 * b ^ 2)) = 1 / b ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (mul_pos (by norm_num) hb₂)]
    field_simp
    ring
  rw [he] at hr
  linarith only [hr]

/-- Select a finite set of maps from a spreading family so that their images of `U` span at least
`1 - 4/b²` of the target dimensions. The cost counts each selected map with weight `dim U`.
This applies to the ramified subspace when its codimension is at most `b⁻⁸ · dim V`. -/
theorem IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_map
    {K V W Θ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {B : Θ → V →ₗ[K] W} {b : ℝ}
    (hB : IsSpread B (3 / (16 * b ^ 2))) (hb : b ≠ 0) (hV : 0 < finrank K V)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤ (b ^ 8)⁻¹ * finrank K V) :
    ∃ t : Finset Θ, #t * finrank K U ≤ 5 * Real.log (1 + 2 * b ^ 2) * finrank K W ∧
      (1 - 4 / b ^ 2) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, U.map (B s)) := by
  have hb₂ : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  by_cases hb₄ : 4 < b ^ 2
  · have := Module.finite_of_finrank_pos hV
    have hU' : (finrank K V : ℝ) - finrank K U ≤ (16 * b ^ 2)⁻¹ * finrank K V := by
      refine hU.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have hp : 16 ≤ (b ^ 2) ^ 3 := by
        exact le_trans (by norm_num : (16 : ℝ) ≤ 4 ^ 3) (by gcongr)
      convert mul_le_mul_of_nonneg_right hp hb₂.le using 1
      ring
    obtain ⟨t, ht, h⟩ :=
      hB.exists_card_mul_finrank_le_and_le_finrank_biSup_map_of_four_le_sq hb₄.le hV U hU'
    refine ⟨t, ?_, le_trans ?_ h⟩
    · have hu : (finrank K U : ℝ) ≤ finrank K V := by exact_mod_cast U.finrank_le
      refine le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) (ht.trans ?_)
      have hl := two_le_log_two_mul_sq hb₄.le
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [Real.log_le_log (by positivity : 0 < 2 * b ^ 2)
        (by linarith : 2 * b ^ 2 ≤ 1 + 2 * b ^ 2)]
    · gcongr
      norm_num
  · have hshare : 1 - 4 / b ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hb₂, one_mul]
      exact le_of_not_gt hb₄
    refine ⟨∅, ?_, (mul_nonpos_of_nonpos_of_nonneg hshare (by positivity)).trans (by positivity)⟩
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5)
      (Real.log_nonneg (by linarith : 1 ≤ 1 + 2 * b ^ 2))) (Nat.cast_nonneg (finrank K W))

end

end TauCeti
