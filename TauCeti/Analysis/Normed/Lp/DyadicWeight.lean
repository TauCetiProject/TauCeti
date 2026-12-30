/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadically weighted `ℓ^q` sequences

This file records monotonicity of `Memℓp` for real sequences weighted by powers `2 ^ (s * j)` of
dyadic scales, and a discrete Hardy inequality for the partial sums of such sequences.

## Main declarations

* `Memℓp.two_rpow_mul_mono` and `Memℓp.two_rpow_mul_of_lt`: for a real sequence `a`,
  `(2^{js} aⱼ)ⱼ ∈ ℓ^q` implies `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` when `s' ≤ s` and `q ≤ q'`, or when
  `s' < s` and `q' ≠ 0`; the monotonicity of the Besov scale, both on Euclidean space and on the
  torus, is this statement for `aⱼ = ‖Δⱼ u‖_p`.
* `lp.exists_two_rpow_mul_norm_sum_range_sub_le`: for `s < 0`, if the weighted norms
  `2^{sk} ‖xₖ‖` are bounded by `w ∈ ℓ^q`, then so are the weighted norms `2^{sj} ‖∑_{k < j - N} xₖ‖`
  of the partial sums, by a sequence of norm at most `(2^{-s} - 1)⁻¹ ‖w‖`. For `xₖ = Δₖ u` these are
  the low-frequency cut-offs of an element of a Besov space of negative regularity.
-/

public section

open scoped ENNReal

/-- **Monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real sequence
`a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' ≤ s` and `q ≤ q'`. -/
theorem Memℓp.two_rpow_mul_mono {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' ≤ s) (hq : q ≤ q') :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  refine (h.of_exponent_ge hq).mono' fun j ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)]
  gcongr
  exact one_le_two

/-- **Strict monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real
sequence `a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' < s`, every `q` and every `q' ≠ 0`: the
weighted sequence for `s'` decays geometrically. -/
theorem Memℓp.two_rpow_mul_of_lt {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' < s) (hq' : q' ≠ 0) :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (h.of_exponent_ge le_top)
  refine Memℓp.of_norm_le_geometric (C := C)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)) (fun j ↦ ?_) hq'
  have hj : ‖(2 : ℝ) ^ (s * j) * a j‖ ≤ C := hC ⟨j, rfl⟩
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)] at hj
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    ← Real.rpow_sub_pow_mul_rpow_mul_natCast two_pos s' s j, mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- **Partial sums at negative regularity.** Let `s < 0` and `w ∈ ℓ^q`. There is `a ∈ ℓ^q` with
`‖a‖ ≤ (2^{-s} - 1)⁻¹ ‖w‖` such that, for every sequence `x` with `2^{sk} ‖xₖ‖ ≤ wₖ`, the partial
sums of `x`, delayed by any `N`, satisfy `2^{sj} ‖∑_{k < j - N} xₖ‖ ≤ aⱼ`. -/
theorem lp.exists_two_rpow_mul_norm_sum_range_sub_le {s : ℝ} (hs : s < 0) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (w : lp (fun _ : ℕ ↦ ℝ) q) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) q, ‖a‖ ≤ (2 ^ (-s) - 1)⁻¹ * ‖w‖ ∧
      ∀ {V : Type*} [SeminormedAddCommGroup V] {x : ℕ → V},
        (∀ k : ℕ, 2 ^ (s * k) * ‖x k‖ ≤ w k) →
        ∀ N j : ℕ, 2 ^ (s * j) * ‖∑ k ∈ Finset.range (j - N), x k‖ ≤ a j := by
  have hr1 : (2 : ℝ) ^ s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs
  obtain ⟨a, ha, han⟩ := lp.exists_forall_eq_sum_pow_smul_and_norm_le w (by positivity) hr1
  have hratio : (2 : ℝ) ^ s * (1 - 2 ^ s)⁻¹ = (2 ^ (-s) - 1)⁻¹ := by
    rw [Real.rpow_neg zero_le_two]
    have h1 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h2 := (sub_pos.2 hr1).ne'
    field_simp
  refine ⟨a, hratio ▸ han, fun {V _ x} hx N j ↦ ?_⟩
  rw [ha j]
  calc 2 ^ (s * j) * ‖∑ k ∈ Finset.range (j - N), x k‖
      ≤ 2 ^ (s * j) * ∑ k ∈ Finset.range j, ‖x k‖ := by
        gcongr
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le j N)) fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ k ∈ Finset.range j, ((2 : ℝ) ^ s) ^ (j - k) • w k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hexp : (2 : ℝ) ^ (s * j) = (2 ^ s) ^ (j - k) * 2 ^ (s * k) := by
          rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, ← mul_add]
          congr 2
          exact_mod_cast (Nat.sub_add_cancel (Finset.mem_range.1 hk).le).symm
        rw [hexp, mul_assoc, smul_eq_mul]
        gcongr
        exact hx k
