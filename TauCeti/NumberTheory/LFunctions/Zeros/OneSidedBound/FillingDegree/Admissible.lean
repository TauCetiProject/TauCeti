/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetParameter.Weight
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FillingDegree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds

/-!
# Weyl degree bound at the admissible cutoffs

The product of the Weyl degrees of the target rows enters the comparison of the two
Poincaré second moments. The separated cutoffs ensure that even the smaller weight absorbs
the logarithmic error from the shifts; this allows the degree bound with correction `1/x`
to be applied uniformly over all cyclotomic place labels.

The estimate follows `New.Data.log_filling_besselDegree_mem_Icc` in
`New/Spanning/Unfolding/FillingAdmissible.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset Real Set

namespace TauCeti.OneSidedBound.AdmissibleData

/-- The sum of the logarithmic target Weyl degrees, corrected by the factorials of the tail
positions, is bounded in terms of the two base weights of the admissible data. Here `m` is the
chain length, `r` the target rank, and `r - m` the stem length. -/
theorem log_fillingBesselDegree_mem_Icc {P : Parameters} {vacuumBound : NNReal} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    let m : ℕ := 2 ^ D.e
    let r : ℕ := 3 ^ D.e'
    let κ : (ZMod (P.q₁ (22 * D.e)))ˣ → ℕ := fun v ↦ if v ∈ D.bPlaces then D.b else x * D.b / D.x₁
    log (∏ v, (weylDimension (targetWeight (r - m) m (κ v)) : ℝ)) +
        Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
          (∑ j : Fin m, log ((r - m + j.val).factorial : ℝ)) ∈
      Icc (∑ v, (m : ℝ) * ((r - m : ℕ) * log (κ v)))
        (∑ v, (m : ℝ) * (r * (log (κ v) + 1 / x))) := by
  intro m r κ
  have hL : 64 ≤ log (D.b : ℝ) :=
    ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans
      (P.constantBound_le_log vacuumBound D.constant_le)
  have hx : 3 ^ 8 ≤ x := by
    exact_mod_cast (calc
      (3 : ℝ) ^ 8 ≤ 64 ^ (100 : ℕ) := by norm_num
      _ ≤ log (D.b : ℝ) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) hL _
      _ ≤ (x : ℝ) := D.log_b_pow_le)
  have hm : m ^ 2 ≤ 4 * x := by
    have h : (m : ℝ) ≤ 2 * √(x : ℝ) := by simpa [m] using D.length_mem.2
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg m) h 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at hs
    norm_num at hs
    have hreal : (m : ℝ) ^ 2 ≤ 4 * x := hs
    exact_mod_cast hreal
  have hr₁ : x ^ 5 ≤ r := D.rank_mem.1
  have hr₂ : r ≤ 3 * x ^ 5 := D.rank_mem.2
  have hk := hundred_mul_chainLength_le_sourceRank (show 4 ≤ x by omega) hm hr₁
  have hmr : m ≤ r := by
    have hm₀ : 0 < m := pow_pos (by decide) _
    omega
  have hx₄₄ : x ^ 44 ≤ D.x₁ :=
    (pow_le_pow_right₀ (by omega : 1 ≤ x) (by norm_num : 44 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
  have h₁₄₄ : D.x₁ ^ 44 ≤ D.b :=
    (pow_le_pow_right₀ D.x₁_pos (by norm_num : 44 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
  have hsmall := (cutoffWeight_mem_Icc (k := 43) D.x_pos hx₄₄ h₁₄₄).1
  have hlarge : x ^ 43 ≤ D.b := calc
    x ^ 43 ≤ x ^ 44 := pow_le_pow_right₀ D.x_pos (by decide)
    _ ≤ D.x₁ := hx₄₄
    _ ≤ D.x₁ ^ 44 := Nat.le_self_pow (by decide) _
    _ ≤ D.b := h₁₄₄
  have hκ (v : (ZMod (P.q₁ (22 * D.e)))ˣ) : x ^ 43 ≤ κ v := by
    dsimp only [κ]
    split <;> assumption
  have hdegree := log_prod_weylDimension_targetParameter_mem_Icc univ κ
    (fun v ↦ targetWeight (r - m) m (κ v))
    (fun v _ i ↦ congrFun (rhoShift_targetWeight (r - m) m (κ v)) i)
    hx hm ((Nat.sub_add_cancel hmr).trans_le hr₂) (fun v _ ↦ hκ v)
  simpa only [card_univ, Nat.sub_add_cancel hmr] using hdegree

end TauCeti.OneSidedBound.AdmissibleData
