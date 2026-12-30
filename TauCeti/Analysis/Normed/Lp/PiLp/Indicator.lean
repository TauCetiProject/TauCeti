/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Finite-product norms of truncated families

Truncating a finite family `f` to a set `t` of indices, that is, replacing it by `t.indicator f`,
gives for `0 < r < ∞` the `ℓʳ` norm `(∑ i ∈ t, ‖f i‖ ^ r) ^ (1 / r)`
(`PiLp.norm_toLp_indicator_eq_sum`). For a constant family `c`, a nonempty `t` and `0 < r ≤ ∞` this
norm is `#t ^ (1 / r) * ‖c‖` (`PiLp.norm_toLp_indicator_const`).

For a tuple `f₀, …, f_{m-1}` with decreasing lengths, deleting the first `n` entries leaves the
smallest `ℓʳ` norm among all ways of deleting at most `n` entries
(`PiLp.norm_toLp_indicator_le_of_antitone`).
-/

public section

open Finset
open scoped ENNReal
open WithLp (toLp)

namespace PiLp

/-- For `0 < r < ∞`, the `ℓʳ` norm of a family truncated to a set `t` of indices is the `ℓʳ` sum
of its lengths over `t`. -/
theorem norm_toLp_indicator_eq_sum {ι E : Type*} [Fintype ι] [SeminormedAddGroup E]
    {r : ℝ≥0∞} (hr : 0 < r.toReal) (t : Set ι) [DecidablePred (· ∈ t)] (f : ι → E) :
    ‖toLp r (t.indicator f)‖ = (∑ i with i ∈ t, ‖f i‖ ^ r.toReal) ^ (1 / r.toReal) := by
  rw [PiLp.norm_eq_sum hr, sum_filter]
  congr! 2 with i
  by_cases hi : i ∈ t <;> simp [hi, hr.ne']

/-- The `ℓʳ` norm of a family that is constant on a nonempty set `t` of indices and zero elsewhere.
The exponent `1 / r.toReal` is zero for `r = ∞`. -/
theorem norm_toLp_indicator_const {ι E : Type*} [Fintype ι] [SeminormedAddGroup E]
    {r : ℝ≥0∞} (hr : r ≠ 0) {t : Finset ι} (ht : t.Nonempty) (c : E) :
    ‖toLp r ((t : Set ι).indicator fun _ ↦ c)‖ = (#t : ℝ) ^ (1 / r.toReal) * ‖c‖ := by
  classical
  rcases eq_or_ne r ∞ with rfl | hr'
  · obtain ⟨i, hi⟩ := ht
    rw [PiLp.norm_eq_ciSup, ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul]
    refine le_antisymm (Real.iSup_le (fun j ↦ ?_) (norm_nonneg c)) ?_
    · by_cases hj : j ∈ t <;> simp [hj]
    · simpa only [Set.indicator_of_mem (show i ∈ (t : Set ι) from hi), toLp_apply] using
        (le_ciSup (f := fun j ↦ ‖(t : Set ι).indicator (fun _ ↦ c) j‖)
          (Set.finite_range _).bddAbove i)
  · have hR := ENNReal.toReal_pos hr hr'
    rw [norm_toLp_indicator_eq_sum hR]
    simp only [mem_coe, filter_univ_mem, sum_const, nsmul_eq_mul]
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv (norm_nonneg c) hR.ne']

/-- Among the truncations of a tuple with decreasing lengths that delete at most `n` entries, the
one deleting the first `n` entries has the smallest `ℓʳ` norm. -/
theorem norm_toLp_indicator_le_of_antitone {E : Type*} [SeminormedAddGroup E] (r : ℝ≥0∞)
    {m n : ℕ} {f : Fin m → E} (hf : Antitone fun k ↦ ‖f k‖) {s : Finset (Fin m)} (hs : #s ≤ n) :
    ‖toLp r ({k : Fin m | n ≤ k}.indicator f)‖ ≤ ‖toLp r ((s : Set (Fin m))ᶜ.indicator f)‖ := by
  classical
  have hcompl : ({k | k ∈ (s : Set (Fin m))ᶜ} : Finset (Fin m)) = sᶜ := by ext; simp
  -- At most `n` terms of a nonnegative antitone tuple have at most the sum of the first `n`.
  have hsum {g : Fin m → ℝ} (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) :
      ∑ k with n ≤ k.val, g k ≤ ∑ k ∈ sᶜ, g k := by
    have h₁ : ∑ k ∈ s, g k ≤ ∑ k with k.val < n, g k := (hg.sum_le_prefixSum s).trans
      ((TauCeti.monotone_prefixSum (Pi.le_def.2 hg0) hs).trans_eq (TauCeti.prefixSum_def n g))
    have h₂ : (∑ k with k.val < n, g k) + (∑ k with n ≤ k.val, g k) = ∑ k, g k := by
      simpa only [not_lt] using
        sum_filter_add_sum_filter_not univ (fun k : Fin m ↦ k.val < n) g
    linarith [sum_add_sum_compl s g]
  rcases r.trichotomy with rfl | rfl | hR
  · -- For `r = 0` the norm counts the entries of nonzero length.
    have hcard (t : Set (Fin m)) [DecidablePred (· ∈ t)] : ‖toLp 0 (t.indicator f)‖ =
        ∑ k with k ∈ t, if ‖f k‖ = 0 then (0 : ℝ) else 1 := by
      rw [PiLp.norm_eq_card, Set.Finite.card_toFinset, Fintype.card_subtype, card_eq_sum_ones,
        sum_filter, sum_filter, Nat.cast_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ t <;> by_cases h : ‖f k‖ = 0 <;> simp [hk, h]
    rw [hcard, hcard, hcompl]
    refine hsum (fun i j hij ↦ ?_) (fun k ↦ by positivity)
    have h0 : ‖f i‖ = 0 → ‖f j‖ = 0 := fun h ↦ le_antisymm ((hf hij).trans_eq h) (norm_nonneg _)
    by_cases h : ‖f i‖ = 0
    · simp [h, h0 h]
    · simp only [h, ite_false]
      split_ifs <;> norm_num
  · -- Some index `j ≤ n` lies outside `s`, and its length bounds the lengths from `n` on.
    rw [PiLp.norm_eq_ciSup]
    have hnonneg := PiLp.norm_nonneg' (toLp ∞ ((s : Set (Fin m))ᶜ.indicator f))
    refine Real.iSup_le (fun k ↦ ?_) hnonneg
    rw [WithLp.ofLp_toLp]
    by_cases hk : n ≤ k
    · obtain ⟨j, hj, hjs⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := Iic k)
        (by rw [Fin.card_Iic]; omega)
      rw [Set.indicator_of_mem (show k ∈ {k : Fin m | n ≤ k} from hk)]
      refine (hf (mem_Iic.1 hj)).trans ?_
      rw [PiLp.norm_eq_ciSup]
      simpa [hjs] using
        (le_ciSup (f := fun i ↦ ‖((s : Set (Fin m))ᶜ.indicator f) i‖)
          (Set.finite_range _).bddAbove j)
    · simpa [hk] using hnonneg
  · rw [norm_toLp_indicator_eq_sum hR, norm_toLp_indicator_eq_sum hR, hcompl]
    exact Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity)
      (hsum (fun i j hij ↦ Real.rpow_le_rpow (norm_nonneg _) (hf hij) hR.le)
        (fun k ↦ Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

end PiLp
