/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Grid variation

`TauCeti.gridTV v` is the sum of the extended norms of consecutive jumps of a grid function.
It is defined even when the total variation is infinite, and constant grid functions have
zero variation.

## Main results

* `TauCeti.gridTV_neg`: `-v` has the variation of `v`.
* `TauCeti.gridTV_comp_sub_left`: the reflection `j ↦ v (n - j)` has the variation of `v`.
* `TauCeti.exists_tendsto_of_gridTV_ne_top`: a grid function of finite variation with values in
  a complete space converges at `±∞`.
* `TauCeti.gridTV_eq_of_monotone`: a monotone real grid function with limits `A` at `-∞` and
  `B` at `+∞` has variation `B - A`.
* `TauCeti.monotone_of_gridTV_le`: conversely, a real grid function with limits `A` at `-∞` and
  `B` at `+∞` whose variation is at most `B - A` is monotone.
-/

public section

open Filter
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The total variation `∑ⱼ ‖v (j + 1) - v j‖` of a grid function, in `ℝ≥0∞`. -/
noncomputable def gridTV (v : ℤ → E) : ℝ≥0∞ := ∑' j, ‖v (j + 1) - v j‖ₑ

/-- The defining formula of `gridTV`. -/
theorem gridTV_def (v : ℤ → E) : gridTV v = ∑' j, ‖v (j + 1) - v j‖ₑ :=
  (rfl)

/-- A constant grid function has no variation. -/
@[simp]
theorem gridTV_const (c : E) : gridTV (fun _ : ℤ ↦ c) = 0 := by
  simp [gridTV_def]

/-- The variation of `-v` is the variation of `v`. -/
@[simp]
theorem gridTV_neg (v : ℤ → E) : gridTV (-v) = gridTV v := by
  simp only [gridTV_def, Pi.neg_apply, ← neg_sub', eNorm_neg]

/-- Reflecting the grid does not change the variation. -/
@[simp]
theorem gridTV_comp_sub_left (v : ℤ → E) (n : ℤ) : gridTV (fun j ↦ v (n - j)) = gridTV v := by
  rw [gridTV_def, gridTV_def, ← (Equiv.subLeft (n - 1)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [Equiv.subLeft_apply, eNorm_sub_rev]
  congr 3 <;> ring

/-- A grid function of finite variation with values in a complete space converges at `±∞`. -/
theorem exists_tendsto_of_gridTV_ne_top [CompleteSpace E] {v : ℤ → E} (hv : gridTV v ≠ ⊤) :
    ∃ A B, Tendsto v atBot (𝓝 A) ∧ Tendsto v atTop (𝓝 B) := by
  rw [gridTV_def, tsum_eNorm_ne_top_iff_summable_norm] at hv
  obtain ⟨B, hB⟩ := exists_tendsto_atTop_of_summable_add_one_sub hv.of_norm
  -- the reflected grid function `j ↦ v (-j)` has the reflected jumps
  have hv' : Summable fun j ↦ v (-(j + 1)) - v (-j) := by
    refine (hv.of_norm.comp_injective (i := fun j : ℤ ↦ -j - 1) fun a b h ↦ by
      simpa using h).neg.congr fun j ↦ ?_
    simp only [Function.comp_apply, sub_add_cancel, neg_sub]
    ring_nf
  obtain ⟨A, hA⟩ := exists_tendsto_atTop_of_summable_add_one_sub (v := fun j ↦ v (-j)) hv'
  exact ⟨A, B, (hA.comp tendsto_neg_atBot_atTop).congr fun j ↦ by simp, hB⟩

section Real

/-- The variation of a monotone real grid function with limits `A` at `-∞` and `B` at `+∞` is
`B - A`. -/
theorem gridTV_eq_of_monotone {v : ℤ → ℝ} (hmono : Monotone v) {A B : ℝ}
    (hA : Tendsto v atBot (𝓝 A)) (hB : Tendsto v atTop (𝓝 B)) :
    gridTV v = ENNReal.ofReal (B - A) := by
  have hnn (j : ℤ) : 0 ≤ v (j + 1) - v j := sub_nonneg.2 (hmono (Int.le_add_one le_rfl))
  -- the nonnegative jumps are summable: their sum over `[-N, N)` is `v N - v (-N) ≤ B - A`
  have hs : Summable fun j ↦ v (j + 1) - v j := by
    refine summable_of_sum_le (c := B - A) (fun j ↦ hnn j) fun u ↦ ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, u ⊆ Finset.Ico (-(N : ℤ)) N :=
      ⟨u.sup Int.natAbs + 1, fun j hj ↦ by
        have := Finset.le_sup (f := Int.natAbs) hj
        rw [Finset.mem_Ico]
        omega⟩
    have htel := Finset.sum_Ico_int_sub N fun j ↦ -v j
    simp only [neg_sub_neg] at htel
    calc ∑ j ∈ u, (v (j + 1) - v j) ≤ ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (v (j + 1) - v j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun j _ _ ↦ hnn j
      _ ≤ B - A := by
        rw [htel]
        linarith [hmono.ge_of_tendsto hB (N : ℤ), hmono.le_of_tendsto hA (-(N : ℤ))]
  rw [gridTV_def, ← (hs.hasSum_int_add_one_sub hB hA).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hnn hs]
  simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _)]

/-- A real grid function with limits `A` at `-∞` and `B` at `+∞` whose variation is at most
`B - A` is monotone. -/
theorem monotone_of_gridTV_le {w : ℤ → ℝ} {A B : ℝ} (hA : Tendsto w atBot (𝓝 A))
    (hB : Tendsto w atTop (𝓝 B)) (hT : gridTV w ≤ ENNReal.ofReal (B - A)) : Monotone w := by
  have he : Summable fun j ↦ |w (j + 1) - w j| := by
    have h0 : gridTV w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    rw [gridTV_def, tsum_eNorm_ne_top_iff_summable_norm] at h0
    simpa only [Real.norm_eq_abs] using h0
  have hsum := he.of_abs.hasSum_int_add_one_sub hB hA
  rw [gridTV_def] at hT
  simp only [Real.eNorm_eq_ofReal_abs] at hT
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) he, ← hsum.tsum_eq,
    ENNReal.ofReal_le_ofReal_iff'] at hT
  have hle : ∑' j, |w (j + 1) - w j| ≤ ∑' j, (w (j + 1) - w j) := by
    rcases hT with hT | hT
    · exact hT
    · have : 0 ≤ ∑' j, |w (j + 1) - w j| := tsum_nonneg fun _ ↦ abs_nonneg _
      have h₂ : ∑' j, -|w (j + 1) - w j| ≤ ∑' j, (w (j + 1) - w j) :=
        Summable.tsum_le_tsum (fun _ ↦ neg_abs_le _) he.neg he.of_abs
      rw [tsum_neg] at h₂
      linarith
  refine monotone_int_of_le_succ fun j ↦ ?_
  have hj := (he.sub he.of_abs).le_tsum j fun _ _ ↦ sub_nonneg.2 (le_abs_self _)
  rw [Summable.tsum_sub he he.of_abs] at hj
  linarith [abs_nonneg (w (j + 1) - w j)]

end Real

end TauCeti
