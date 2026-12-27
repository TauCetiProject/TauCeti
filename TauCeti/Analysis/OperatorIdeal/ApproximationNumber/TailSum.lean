/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.InfiniteSum.Order

/-!
# Tail sums of powers of approximation numbers

For a bounded linear map `T : E →L[𝕜] F` between seminormed spaces, a real exponent `r` and an
index `m`, this file bounds the tail sums `∑_{j ≥ m} aⱼ(T)^r` in `ℝ≥0∞` from below by counting
large approximation numbers: since `n ↦ aₙ(T)` is antitone, `ε ≤ a_{m+k}(T)` forces the `k + 1`
numbers `aₘ(T), …, a_{m+k}(T)` to be at least `ε`.

## Main results

* `ContinuousLinearMap.add_one_mul_rpow_le_tsum_of_le_singularValue`: if `ε ≤ a_{m+k}(T)`, then
  `(k + 1) ε^r ≤ ∑_{j ≥ m} aⱼ(T)^r`.
-/

public section

open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Counting large approximation numbers.** If `ε ≤ a_{m+k}(T)`, then the `k + 1` approximation
numbers `aₘ(T), …, a_{m+k}(T)` are at least `ε`, so `(k + 1) ε^r ≤ ∑_{j ≥ m} aⱼ(T)^r`. For
`r < 0` the sum is `⊤`. -/
theorem add_one_mul_rpow_le_tsum_of_le_singularValue (T : E →L[𝕜] F) (r : ℝ)
    (m k : ℕ) {ε : ℝ≥0∞} (h : ε ≤ T.singularValue (m + k)) :
    (k + 1 : ℝ≥0∞) * ε ^ r ≤ ∑' j, if m ≤ j then (T.singularValue j : ℝ≥0∞) ^ r else 0 := by
  set f : ℕ → ℝ≥0∞ := fun j ↦ if m ≤ j then (T.singularValue j : ℝ≥0∞) ^ r else 0
  have hshift : ∑' i, f (m + i) ≤ ∑' j, f j :=
    tsum_comp_le_tsum_of_injective (add_right_injective m) f
  have hf (i : ℕ) : f (m + i) = (T.singularValue (m + i) : ℝ≥0∞) ^ r := by
    simp [f]
  rcases lt_or_ge r 0 with hr | hr
  · -- for `r < 0` every term is at least `‖T‖ ^ r ≠ 0`, so the sum is `⊤`
    refine le_top.trans ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (c := (‖T‖₊ : ℝ≥0∞) ^ r) ?_).symm.le.trans ((tsum_le_tsum fun i ↦ ?_).trans hshift))
    · simp [ENNReal.rpow_eq_zero_iff, hr.not_gt]
    · rw [hf]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.coe_le_coe.2
        (T.singularValue_le_nnnorm _)) hr.le
  have hcount := (CompleteLattice.summable (f := f)).card_add_one_nsmul_le_tsum
    (s := Finset.Ico m (m + k)) (j := m + k) (by simp) (by
      intro i hi
      obtain ⟨hmi, hik⟩ := Finset.mem_Ico.1 hi
      rw [hf, show f i = _ from ite_eq_left hmi]
      exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (T.antitone_singularValue hik.le)) hr)
    (fun _ _ _ ↦ zero_le)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_add_one, hf] at hcount
  exact (mul_le_mul_right (ENNReal.rpow_le_rpow h hr) _).trans hcount

end ContinuousLinearMap
