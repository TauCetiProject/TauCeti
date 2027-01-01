/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct.BowenProperty
public import TauCeti.Dynamics.LocalProduct.FullShift
import Mathlib.Analysis.PSeries

/-!
# The Bowen property on the two-sided full shift

Potentials of the full shift on `ℤ → α`, for a discrete alphabet `α` and the metric
`dist x y = (1/2)^N`, `N` the least `|i|` with `x i ≠ y i`:

* `x ↦ f (x 0)`, for any `f : α → ℝ`, has the Bowen property
  (`hasBowenProperty_shift_comp_eval_zero`): its Birkhoff sums along orbit segments that stay
  `1/2`-close are equal (`birkhoffSum_shift_comp_eval_zero_eq`). For `α = Bool` and `x 0` read as a
  number, it is Lipschitz (`lipschitzWith_toNat_zero`);
* `invFirstTrueIndex` on `ℤ → Bool`, with value `1/m` at a sequence whose first `true` among the
  indices `i ≥ 1` is at `m`, and `0` if there is none, is continuous but does not have the Bowen
  property. By
  `Homeomorph.HasHyperbolicLocalProductStructure.hasBowenProperty`, it is not Hölder continuous
  with any positive exponent.
-/

public section

open Function Set Filter Finset SymbolicDynamics.FullShift
open scoped Topology NNReal

namespace TauCeti.Examples.FullShiftBowen

attribute [local instance] twoSidedMetricSpace

/-- The potential `x ↦ x 0` of the full shift on `ℤ → Bool`, with `true` read as `1` and `false` as
`0`, is Lipschitz with constant `1`. -/
theorem lipschitzWith_toNat_zero : LipschitzWith 1 fun x : ℤ → Bool ↦ ((x 0).toNat : ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  by_cases h : x 0 = y 0
  · simp [h]
  · have hxy : x ≠ y := fun h' ↦ h (h' ▸ rfl)
    obtain ⟨i, -, hlt, hdist⟩ := exists_dist_twoSided_eq hxy
    have hi : i.natAbs = 0 := by
      by_contra hi
      exact h (hlt 0 (by simpa [Nat.pos_iff_ne_zero] using hi))
    rw [hdist, hi, pow_zero]
    cases x 0 <;> cases y 0 <;> simp

/-- For a potential `x ↦ f (x 0)` of the full shift on `ℤ → α`, the Birkhoff sums along two orbit
segments that stay `1/2`-close are equal. -/
theorem birkhoffSum_shift_comp_eval_zero_eq {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : α → ℝ) {n : ℕ} {x y : ℤ → α}
    (h : ∀ j < n, dist ((shift (1 : ℤ))^[j] x) ((shift (1 : ℤ))^[j] y) ≤ 1 / 2) :
    birkhoffSum (shift (1 : ℤ)) (fun x : ℤ → α ↦ f (x 0)) n x =
      birkhoffSum (shift (1 : ℤ)) (fun x : ℤ → α ↦ f (x 0)) n y := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact congrArg f (dist_twoSided_le_iff.1 ((h j (Finset.mem_range.1 hj)).trans_eq
    (pow_one _).symm) 0 (by simp))

/-- A potential depending only on the coordinate `0` has the Bowen property on the two-sided full
shift. -/
theorem hasBowenProperty_shift_comp_eval_zero {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : α → ℝ) : HasBowenProperty (shift (1 : ℤ)) fun x : ℤ → α ↦ f (x 0) :=
  hasBowenProperty_iff.2 ⟨1 / 2, by norm_num, 0, le_rfl, fun n x y h ↦ by
    simp [birkhoffSum_shift_comp_eval_zero_eq f h]⟩

open Classical in
/-- The potential `1 / m` of the full shift on `ℤ → Bool`, where `m` is the least index `i ≥ 1` with
`x i = true`, and `0` if there is none. -/
noncomputable def invFirstTrueIndex (x : ℤ → Bool) : ℝ :=
  if h : ∃ m : ℕ, x (m + 1) = true then 1 / ((Nat.find h : ℝ) + 1) else 0

/-- If the first `true` of `x` among the indices `i ≥ 1` is at `m + 1`, the potential is
`1 / (m + 1)`. -/
theorem invFirstTrueIndex_eq {x : ℤ → Bool} {m : ℕ} (hm : x (m + 1) = true)
    (hlt : ∀ k < m, x (k + 1) = false) : invFirstTrueIndex x = 1 / ((m : ℝ) + 1) := by
  classical
  have h : ∃ m : ℕ, x (m + 1) = true := ⟨m, hm⟩
  have hfind : Nat.find h = m := (Nat.find_eq_iff h).2 ⟨hm, fun k hk ↦ by simp [hlt k hk]⟩
  rw [invFirstTrueIndex, dite_eq_left h, hfind]

/-- If `x i` is `false` at every `i ≥ 1`, the potential vanishes. -/
theorem invFirstTrueIndex_eq_zero {x : ℤ → Bool} (h : ∀ k : ℕ, x (k + 1) = false) :
    invFirstTrueIndex x = 0 := by
  classical
  exact dite_eq_right (by simp [h])

/-- If `x` has no `true` at the indices `1, …, n`, the potential at `x` lies in
`[0, 1 / (n + 1)]`. -/
theorem invFirstTrueIndex_mem_Icc {x : ℤ → Bool} {n : ℕ} (h : ∀ k < n, x (k + 1) = false) :
    invFirstTrueIndex x ∈ Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
  classical
  by_cases hx : ∃ m : ℕ, x (m + 1) = true
  · have hn : n ≤ Nat.find hx := by
      by_contra! hlt
      simpa [h _ hlt] using Nat.find_spec hx
    rw [invFirstTrueIndex, dite_eq_left hx]
    exact ⟨by positivity, by gcongr⟩
  · rw [invFirstTrueIndex, dite_eq_right hx]
    exact ⟨le_rfl, by positivity⟩

/-- The potential `invFirstTrueIndex` is continuous. -/
theorem continuous_invFirstTrueIndex : Continuous invFirstTrueIndex := by
  refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
  by_cases hx : ∃ m : ℕ, x (m + 1) = true
  · -- `invFirstTrueIndex` is locally constant at `x`
    classical
    refine ⟨(1 / 2) ^ (Nat.find hx + 1), by positivity, fun y hy ↦ ?_⟩
    have hyx := dist_twoSided_lt_iff.1 hy
    have hmin (k : ℕ) (hk : k < Nat.find hx) : x (k + 1) = false := by
      simpa using Nat.find_min hx hk
    rw [invFirstTrueIndex_eq (Nat.find_spec hx) hmin, invFirstTrueIndex_eq (m := Nat.find hx)
      ((hyx _ (by omega)).trans (Nat.find_spec hx))
      fun k hk ↦ (hyx _ (by omega)).trans (hmin k hk), dist_self]
    exact hε
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨(1 / 2) ^ n, by positivity, fun y hy ↦ ?_⟩
    have hyx := dist_twoSided_lt_iff.1 hy
    simp only [not_exists, Bool.not_eq_true] at hx
    obtain ⟨h₀, h₁⟩ := invFirstTrueIndex_mem_Icc (x := y) (n := n) fun k hk ↦
      (hyx _ (by omega)).trans (hx k)
    rw [invFirstTrueIndex_eq_zero hx, Real.dist_0_eq_abs, abs_of_nonneg h₀]
    exact h₁.trans_lt hn

/-- The Birkhoff sum of `invFirstTrueIndex` over the times `0, …, n - 1` at the sequence whose only
`true` is at the index `n + m` is `1 / (m + 1) + ⋯ + 1 / (m + n)`. -/
private theorem birkhoffSum_invFirstTrueIndex_single (n m : ℕ) :
    birkhoffSum (shiftHomeomorph (1 : ℤ)) invFirstTrueIndex n (fun i ↦ decide (i = (n + m : ℕ))) =
      ∑ k ∈ range n, 1 / (((m + k : ℕ) : ℝ) + 1) := by
  rw [birkhoffSum, ← Finset.sum_range_reflect fun k ↦ 1 / (((m + k : ℕ) : ℝ) + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [coe_shiftHomeomorph, shift_iterate]
  refine invFirstTrueIndex_eq ?_ fun k hk ↦ ?_
  · simp only [shift_apply, nsmul_eq_mul, mul_one, decide_eq_true_eq]
    omega
  · simp only [shift_apply, nsmul_eq_mul, mul_one, decide_eq_false_iff_not]
    omega

/-- The continuous potential `invFirstTrueIndex` does not have the Bowen property for
the full shift. The constant sequence `false` and the sequence whose only `true` is at `n + m` stay
`(1/2)^(m+1)`-close at the times `0, …, n - 1`, and their Birkhoff sums differ by the partial sum
`1 / (m + 1) + ⋯ + 1 / (m + n)` of the harmonic series. -/
theorem not_hasBowenProperty_invFirstTrueIndex :
    ¬ HasBowenProperty (shiftHomeomorph (1 : ℤ)) invFirstTrueIndex := by
  rw [hasBowenProperty_iff]
  rintro ⟨ε, hε, K, -, h⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hbound (n : ℕ) : ∑ k ∈ range n, 1 / (((m + k : ℕ) : ℝ) + 1) ≤ K := by
    have hzero : birkhoffSum (shiftHomeomorph (1 : ℤ)) invFirstTrueIndex n (fun _ ↦ false) = 0 := by
      rw [birkhoffSum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [coe_shiftHomeomorph, shift_iterate]
      exact invFirstTrueIndex_eq_zero fun k ↦ rfl
    have := h n (x := fun i ↦ decide (i = (n + m : ℕ))) (y := fun _ ↦ false) fun j hj ↦ by
      refine (dist_twoSided_le_iff.2 fun i hi ↦ ?_).trans hm.le
      simp only [coe_shiftHomeomorph, shift_iterate, shift_apply, nsmul_eq_mul, mul_one,
        decide_eq_false_iff_not]
      omega
    rw [birkhoffSum_invFirstTrueIndex_single, hzero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hsum : Summable fun k : ℕ ↦ 1 / (((m + k : ℕ) : ℝ) + 1) :=
    summable_of_sum_range_le (fun k ↦ by positivity) hbound
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (m + 1)).1 ?_)
  refine hsum.congr fun k ↦ ?_
  push_cast
  ring

/-- The potential `invFirstTrueIndex` is not Hölder continuous with any positive
exponent, since Hölder potentials of the full shift have the Bowen property. -/
theorem not_holderWith_invFirstTrueIndex {C θ : ℝ≥0} (hθ : 0 < θ) :
    ¬ HolderWith C θ invFirstTrueIndex :=
  fun h ↦ not_hasBowenProperty_invFirstTrueIndex
    (hasHyperbolicLocalProductStructure_shiftHomeomorph.hasBowenProperty h hθ)

end TauCeti.Examples.FullShiftBowen
