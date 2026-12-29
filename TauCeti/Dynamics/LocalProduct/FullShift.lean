/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
public import TauCeti.Dynamics.TopologicalMixing

/-!
# The two-sided full shift has hyperbolic local product structure

Give the space `ℤ → A` of two-sided sequences over a discrete alphabet `A` the metric
`dist x y = (1/2)^N`, `N` the least `|i|` with `x i ≠ y i`
(`SymbolicDynamics.FullShift.twoSidedMetricSpace`). The local stable set of radius `1/2` of `x`
consists of the sequences that agree with `x` at every `i ≥ 0`, and its local unstable set of those
that agree with `x` at every `i ≤ 0`. The shift contracts the first by `1/2` in forward time and the
second by `1/2` in backward time, and the sequence equal to `z` on the negative and to `x` on the
nonnegative coordinates is the bracket `[x, z]` when `x 0 = z 0`. So the full shift has hyperbolic
local product structure.

The alphabet may be infinite.

## Main results

* `SymbolicDynamics.FullShift.mem_localStableSet_shiftHomeomorph_iff` and
  `SymbolicDynamics.FullShift.mem_localUnstableSet_shiftHomeomorph_iff`: the local sets of radius
  `(1/2)^(n+1)`.
* `SymbolicDynamics.FullShift.hasHyperbolicLocalProductStructure_shiftHomeomorph`: the full shift
  has hyperbolic local product structure.
* `SymbolicDynamics.FullShift.isExpansive_shiftHomeomorph`: the full shift is expansive with
  constant `1/2`.
* `SymbolicDynamics.FullShift.isTopologicallyMixing_shiftHomeomorph`: the full shift is
  topologically mixing.
-/

public section

open Function Set TauCeti

namespace SymbolicDynamics.FullShift

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] {x y : ℤ → A} {n : ℕ}

attribute [local instance] twoSidedMetricSpace

/-- The local stable set of the full shift of radius `(1/2)^(n+1)`: the sequences that agree with
`x` at every `i ≥ -n`. -/
theorem mem_localStableSet_shiftHomeomorph_iff :
    y ∈ localStableSet (shiftHomeomorph (A := A) (1 : ℤ)) x ((1 / 2) ^ (n + 1)) ↔
      ∀ i : ℤ, -n ≤ i → x i = y i := by
  simp only [mem_localStableSet_iff, coe_shiftHomeomorph, shift_iterate, dist_twoSided_le_iff,
    shift_apply, nsmul_eq_mul, mul_one]
  refine ⟨fun h i hi ↦ ?_, fun h m i hi ↦ h _ (by omega)⟩
  rcases le_or_gt 0 i with hi₀ | hi₀
  · simpa [abs_of_nonneg hi₀] using h i.natAbs 0 (by omega)
  · simpa using h 0 i (by omega)

/-- The local unstable set of the full shift of radius `(1/2)^(n+1)`: the sequences that agree with
`x` at every `i ≤ n`. -/
theorem mem_localUnstableSet_shiftHomeomorph_iff :
    y ∈ (shiftHomeomorph (A := A) (1 : ℤ)).localUnstableSet x ((1 / 2) ^ (n + 1)) ↔
      ∀ i : ℤ, i ≤ n → x i = y i := by
  simp only [Homeomorph.mem_localUnstableSet_iff, shiftHomeomorph_symm, coe_shiftHomeomorph,
    shift_iterate, dist_twoSided_le_iff, shift_apply, nsmul_eq_mul, mul_neg, mul_one]
  refine ⟨fun h i hi ↦ ?_, fun h m i hi ↦ h _ (by omega)⟩
  rcases le_or_gt 0 i with hi₀ | hi₀
  · simpa using h 0 i (by omega)
  · simpa [abs_of_neg hi₀] using h i.natAbs 0 (by omega)

/-- If `x` and `y` agree on a half line `k * i ≥ 0`, shifting them by `m` steps towards that half
line divides their distance by at least `2 ^ m`. -/
private theorem dist_shift_le {k : ℤ} (hk : k = 1 ∨ k = -1) (h : ∀ i : ℤ, 0 ≤ k * i → x i = y i)
    (m : ℕ) : dist (shift ((m : ℤ) * k) x) (shift ((m : ℤ) * k) y) ≤ (1 / 2) ^ m * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  obtain ⟨i, -, hlt, hdist⟩ := exists_dist_twoSided_eq hxy
  rw [hdist, ← pow_add, dist_twoSided_le_iff]
  intro j hj
  rw [shift_apply, shift_apply]
  rcases le_or_gt 0 (k * ((m : ℤ) * k + j)) with hj₀ | hj₀
  · exact h _ hj₀
  · refine hlt _ ?_
    rcases hk with rfl | rfl <;> omega

/-- **The two-sided full shift has hyperbolic local product structure**, for the metric
`dist x y = (1/2)^N`, `N` the least `|i|` with `x i ≠ y i`. The contraction holds at the scale
`1/2`, with rate `1/2` and constant `1`. -/
theorem hasHyperbolicLocalProductStructure_shiftHomeomorph :
    (shiftHomeomorph (A := A) (1 : ℤ)).HasHyperbolicLocalProductStructure where
  inter_nonempty δ hδ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    have hn' : (1 / 2 : ℝ) ^ (n + 1) ≤ δ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ).trans hn.le
    refine ⟨(1 / 2) ^ (n + 1), by positivity, fun x z hxz ↦ ?_⟩
    have hxz' := dist_twoSided_lt_iff.1 hxz
    refine ⟨fun i ↦ if 0 ≤ i then x i else z i,
      localStableSet_mono hn' (mem_localStableSet_shiftHomeomorph_iff.2 fun i hi ↦ ?_),
      Homeomorph.localUnstableSet_mono hn' (mem_localUnstableSet_shiftHomeomorph_iff.2
        fun i hi ↦ ?_)⟩
    · split_ifs with hi₀
      · rfl
      · exact hxz' i (by omega)
    · split_ifs with hi₀
      · exact (hxz' i (by omega)).symm
      · rfl
  contraction := by
    refine ⟨(1 / 2) ^ (0 + 1), by norm_num, 1 / 2, by norm_num, 1, le_rfl, fun x y hy m ↦ ?_,
      fun x y hy m ↦ ?_⟩
    · rw [mem_localStableSet_shiftHomeomorph_iff] at hy
      simpa using dist_shift_le (.inl rfl) (fun i hi ↦ hy i (by omega)) m
    · rw [mem_localUnstableSet_shiftHomeomorph_iff] at hy
      simpa using dist_shift_le (.inr rfl) (fun i hi ↦ hy i (by omega)) m

/-- The two-sided full shift is expansive with constant `1/2`, for the metric
`dist x y = (1/2)^N`, `N` the least `|i|` with `x i ≠ y i`. -/
theorem isExpansive_shiftHomeomorph :
    IsExpansive (shiftHomeomorph (A := A) (1 : ℤ)).toEquiv (1 / 2) := by
  refine Homeomorph.isExpansive_toEquiv_iff.2 fun x y hxy ↦ ?_
  by_contra! h
  obtain ⟨hs, hu⟩ := Homeomorph.mem_localStableSet_inter_localUnstableSet_iff.2 h
  rw [← pow_one (1 / 2 : ℝ), ← zero_add 1] at hs hu
  refine hxy (funext fun i ↦ (le_total 0 i).elim (fun hi ↦ ?_) fun hi ↦ ?_)
  · exact mem_localStableSet_shiftHomeomorph_iff.1 hs i (by simpa using hi)
  · exact mem_localUnstableSet_shiftHomeomorph_iff.1 hu i (by simpa using hi)

omit [DiscreteTopology A] in
/-- An open set of two-sided sequences contains, with `x`, every sequence that agrees with `x` at
the indices `|i| ≤ m`, for some `m`. -/
private theorem exists_forall_natAbs_le_mem {U : Set (ℤ → A)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ m : ℕ, ∀ z : ℤ → A, (∀ i : ℤ, i.natAbs ≤ m → z i = x i) → z ∈ U := by
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU x hx
  exact ⟨I.sup Int.natAbs, fun z hz ↦ hIU fun i hi ↦
    (hz i (Finset.le_sup (f := Int.natAbs) hi)).symm ▸ (hu i hi).2⟩

omit [DiscreteTopology A] in
/-- The two-sided full shift is topologically mixing: a sequence can follow one sequence near `0`
and another one near a large time. -/
theorem isTopologicallyMixing_shiftHomeomorph :
    IsTopologicallyMixing (shiftHomeomorph (A := A) (1 : ℤ)) := by
  refine isTopologicallyMixing_iff.2 fun U V hU ⟨x, hx⟩ hV ⟨y, hy⟩ ↦ ?_
  obtain ⟨m, hm⟩ := exists_forall_natAbs_le_mem hU hx
  obtain ⟨k, hk⟩ := exists_forall_natAbs_le_mem hV hy
  filter_upwards [Filter.eventually_gt_atTop (m + k)] with n hn
  refine ⟨_, mem_image_of_mem _ (hm (fun i ↦ if i ≤ m then x i else y (i - n)) fun i hi ↦
    ite_eq_left (by omega)), hk _ fun i hi ↦ ?_⟩
  rw [coe_shiftHomeomorph, shift_iterate, shift_apply, nsmul_eq_mul, mul_one,
    ite_eq_right (by omega), add_sub_cancel_left]

end SymbolicDynamics.FullShift
