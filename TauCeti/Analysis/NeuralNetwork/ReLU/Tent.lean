/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Constructions
public import TauCeti.Analysis.NeuralNetwork.ReLU.Breakpoints
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Real.AffineOffFinset

/-!
# The tent map and its iterates

The tent map `Δ(x) = 2σ(x) - 4σ(x - 1/2) + 2σ(x - 1)`, with `σ(t) = max 0 t`, rises from `0` to
`1` on `[0, 1/2]`, falls back to `0` on `[1/2, 1]` and vanishes off `[0, 1]`. Its iterates are the
standard example of functions with exponentially many affine pieces computed by deep, narrow ReLU
networks: on `[0, 1]`, `Δ^[m]` is the sawtooth made of `2 ^ (m - 1)` copies of `Δ` compressed by
`2 ^ (m - 1)`, while a network of depth `m + 1` and width `3` computes it. This is the function
behind Telgarsky's depth separation and Yarotsky's approximation of `x ↦ x ^ 2`.

## Main definitions

* `TauCeti.tent`: the tent map `Δ`.

## Main statements

* `TauCeti.tent_iterate_succ_eq_tent_fract`: on `[0, 1]`, `Δ^[m + 1] x = Δ(fract (2 ^ m * x))`.
* `TauCeti.tent_iterate_of_mem_Icc`: on `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`, the
  iterate `Δ^[m]` is the affine function `2 ^ m * x - k` when `k` is even and `k + 1 - 2 ^ m * x`
  when `k` is odd.
* `TauCeti.tent_iterate_natCast_div_two_pow`: `Δ^[m]` is `0` at the even and `1` at the odd
  multiples of `2 ^ (-m)` in `[0, 1]`.
* `TauCeti.tent_iterate_eq_zero_of_notMem_Ioo`: for `m ≠ 0`, `Δ^[m]` vanishes off `(0, 1)`.
* `TauCeti.affineOffFinset_tent_iterate`: `Δ^[m]` is affine off the `2 ^ m + 1` points
  `k / 2 ^ m`, `0 ≤ k ≤ 2 ^ m`.
* `TauCeti.image_subset_of_affineOffFinset_tent_iterate`,
  `TauCeti.card_le_of_affineOffFinset_tent_iterate`: for `m ≠ 0`, every finite set off which
  `Δ^[m]` is affine contains these points, so `Δ^[m]` has exactly `2 ^ m + 2` affine pieces.
* `TauCeti.reluNetComputes_tent_iterate`: `Δ^[m]` is computed by a ReLU network of depth `m + 1`
  whose hidden layers all have width `3`.

## References

* Matus Telgarsky, *Benefits of depth in neural networks*, COLT 2016, Lemma 3.11.
* Matus Telgarsky, *Deep learning theory lecture notes*, 2021, Proposition 5.1.
* Dmitry Yarotsky, *Error bounds for approximations with deep ReLU networks*, Neural Networks 94
  (2017), proof of Proposition 2.
-/

public section

open Set

namespace TauCeti

/-- The tent map `Δ(x) = 2σ(x) - 4σ(x - 1/2) + 2σ(x - 1)` with `σ(t) = max 0 t`. It is `2 * x` on
`[0, 1/2]`, `2 - 2 * x` on `[1/2, 1]` and `0` off `[0, 1]`. -/
noncomputable def tent (x : ℝ) : ℝ :=
  2 * max 0 x - 4 * max 0 (x - 1 / 2) + 2 * max 0 (x - 1)

/-- The tent map as a combination of three rectifiers. -/
theorem tent_def (x : ℝ) : tent x = 2 * max 0 x - 4 * max 0 (x - 1 / 2) + 2 * max 0 (x - 1) :=
  (rfl)

/-- The tent map vanishes on `(-∞, 0]`. -/
theorem tent_of_nonpos {x : ℝ} (hx : x ≤ 0) : tent x = 0 := by
  rw [tent_def, max_eq_left hx, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The tent map vanishes on `[1, ∞)`. -/
theorem tent_of_one_le {x : ℝ} (hx : 1 ≤ x) : tent x = 0 := by
  rw [tent_def, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The tent map is `2 * x` on `[0, 1/2]`. -/
theorem tent_of_le_half {x : ℝ} (h₀ : 0 ≤ x) (h : x ≤ 1 / 2) : tent x = 2 * x := by
  rw [tent_def, max_eq_right h₀, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The tent map is `2 - 2 * x` on `[1/2, 1]`. -/
theorem tent_of_half_le {x : ℝ} (h : 1 / 2 ≤ x) (h₁ : x ≤ 1) : tent x = 2 - 2 * x := by
  rw [tent_def, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- The tent map vanishes at `0`. -/
@[simp] theorem tent_zero : tent 0 = 0 := tent_of_nonpos le_rfl

/-- The tent map takes its maximum `1` at `1/2`. -/
@[simp] theorem tent_inv_two : tent 2⁻¹ = 1 := by
  rw [tent_of_le_half (by norm_num) (by norm_num)]
  norm_num

/-- The tent map vanishes at `1`. -/
@[simp] theorem tent_one : tent 1 = 0 := tent_of_one_le le_rfl

/-- The tent map vanishes off the open interval `(0, 1)`. -/
theorem tent_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo 0 1) : tent x = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  exact hx.elim tent_of_nonpos tent_of_one_le

/-- The tent map takes its values in `[0, 1]`. -/
theorem tent_mem_Icc (x : ℝ) : tent x ∈ Icc 0 1 := by
  rcases le_or_gt x 0 with h₀ | h₀
  · simp [tent_of_nonpos h₀]
  rcases le_or_gt x (1 / 2) with h | h
  · rw [tent_of_le_half h₀.le h]
    constructor <;> linarith
  rcases le_or_gt x 1 with h₁ | h₁
  · rw [tent_of_half_le h.le h₁]
    constructor <;> linarith
  · simp [tent_of_one_le h₁.le]

/-- The tent map is nonnegative. -/
theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := (tent_mem_Icc x).1

/-- The tent map is at most `1`. -/
theorem tent_le_one (x : ℝ) : tent x ≤ 1 := (tent_mem_Icc x).2

/-- The tent map is symmetric about `1/2`. -/
theorem tent_one_sub (x : ℝ) : tent (1 - x) = tent x := by
  rcases le_or_gt x 0 with h₀ | h₀
  · rw [tent_of_one_le (by linarith), tent_of_nonpos h₀]
  rcases le_or_gt x (1 / 2) with h | h
  · rw [tent_of_half_le (by linarith) (by linarith), tent_of_le_half h₀.le h]
    ring
  rcases le_or_gt x 1 with h₁ | h₁
  · rw [tent_of_le_half (by linarith) (by linarith), tent_of_half_le h.le h₁]
    ring
  · rw [tent_of_nonpos (by linarith), tent_of_one_le h₁.le]

/-- On `[j, j + 1]`, the tent map of the fractional part is the tent map of `y - j`: the two
differ only at `y = j + 1`, where both vanish. -/
theorem tent_fract_of_mem_Icc {y : ℝ} {j : ℤ} (hy : y ∈ Icc (j : ℝ) (j + 1)) :
    tent (Int.fract y) = tent (y - j) := by
  rcases hy.2.lt_or_eq with h | h
  · rw [(Int.fract_eq_iff (b := y - j)).2 ⟨by linarith [hy.1], by linarith, j, by ring⟩]
  · rw [h, add_sub_cancel_left, ← Int.cast_one, ← Int.cast_add, Int.fract_intCast, tent_zero,
      Int.cast_one, tent_one]

/-- The tent map of the fractional part is even, since `fract (-y) = 1 - fract y` unless
`fract y = 0`. -/
theorem tent_fract_neg (y : ℝ) : tent (Int.fract (-y)) = tent (Int.fract y) := by
  by_cases h : Int.fract y = 0
  · rw [h, Int.fract_neg_eq_zero.2 h]
  · rw [Int.fract_neg h, tent_one_sub]

/-! ### Iterates -/

/-- Every iterate of the tent map fixes `0`. -/
@[simp] theorem tent_iterate_apply_zero (m : ℕ) : tent^[m] 0 = 0 :=
  Function.iterate_fixed tent_zero m

/-- A positive iterate of the tent map takes its values in `[0, 1]`. -/
theorem tent_iterate_mem_Icc {m : ℕ} (hm : m ≠ 0) (x : ℝ) : tent^[m] x ∈ Icc 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Function.iterate_succ_apply']
  exact tent_mem_Icc _

/-- A positive iterate of the tent map vanishes off `(0, 1)`. -/
theorem tent_iterate_eq_zero_of_notMem_Ioo {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : x ∉ Ioo 0 1) :
    tent^[m] x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Function.iterate_succ_apply, tent_eq_zero_of_notMem_Ioo hx, tent_iterate_apply_zero]

/-- One step of the closed form: on `[0, 1]`, `Δ(fract (2 ^ n * Δ x)) = Δ(fract (2 ^ (n + 1) * x))`.
On `[0, 1/2]` this is `Δ x = 2 * x`; on `[1/2, 1]`, `2 ^ n * Δ x` is an integer minus
`2 ^ (n + 1) * x`, and `Δ ∘ fract` is even. -/
private theorem tent_fract_two_pow_mul_tent {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    tent (Int.fract (2 ^ n * tent x)) = tent (Int.fract (2 ^ (n + 1) * x)) := by
  rcases le_total x (1 / 2) with h | h
  · rw [tent_of_le_half hx.1 h, pow_succ, mul_assoc]
  · rw [tent_of_half_le h hx.2]
    have : 2 ^ n * (2 - 2 * x) = -(2 ^ (n + 1) * x) + ((2 ^ (n + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [this, Int.fract_add_natCast, tent_fract_neg]

/-- The closed form of the iterates of the tent map on `[0, 1]` (Telgarsky, Lemma 3.11):
`Δ^[m + 1] x = Δ(fract (2 ^ m * x))`, so `Δ^[m + 1]` consists of `2 ^ m` copies of `Δ`, each
compressed by `2 ^ m`. -/
theorem tent_iterate_succ_eq_tent_fract (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    tent^[m + 1] x = tent (Int.fract (2 ^ m * x)) := by
  induction m generalizing x with
  | zero =>
    have h := tent_fract_of_mem_Icc (j := 0) (y := x) (by simpa using hx)
    simpa using h.symm
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (tent_mem_Icc x), tent_fract_two_pow_mul_tent hx]

/-- On the dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`, the iterate `Δ^[m]`
is affine: it rises as `2 ^ m * x - k` from `0` to `1` when `k` is even and falls as
`k + 1 - 2 ^ m * x` from `1` to `0` when `k` is odd. -/
theorem tent_iterate_of_mem_Icc {m k : ℕ} (hk : k < 2 ^ m) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / 2 ^ m) ((k + 1) / 2 ^ m)) :
    tent^[m] x = if Even k then 2 ^ m * x - k else k + 1 - 2 ^ m * x := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hlo : (k : ℝ) ≤ 2 ^ m * x := by
    have := hx.1
    rw [div_le_iff₀ h2] at this
    linarith
  have hhi : 2 ^ m * x ≤ k + 1 := by
    have := hx.2
    rw [le_div_iff₀ h2] at this
    linarith
  cases m with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simp
  | succ n =>
    have hk' : (k : ℝ) + 1 ≤ 2 ^ (n + 1) := by exact_mod_cast hk
    have hx01 : x ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [tent_iterate_succ_eq_tent_fract n hx01]
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hpow] at hlo hhi ⊢
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hj : 2 ^ n * x ∈ Icc ((j : ℤ) : ℝ) ((j : ℤ) + 1) := by
        constructor <;> push_cast at hlo hhi ⊢ <;> linarith
      rw [tent_fract_of_mem_Icc hj, ite_eq_left (even_two_mul j)]
      push_cast at hlo hhi ⊢
      rw [tent_of_le_half (by linarith) (by linarith)]
      ring
    · have hj : 2 ^ n * x ∈ Icc ((j : ℤ) : ℝ) ((j : ℤ) + 1) := by
        constructor <;> push_cast at hlo hhi ⊢ <;> linarith
      rw [tent_fract_of_mem_Icc hj, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))]
      push_cast at hlo hhi ⊢
      rw [tent_of_half_le (by linarith) (by linarith)]
      ring

/-- The iterate `Δ^[m]` is `0` at the even and `1` at the odd multiples `k / 2 ^ m` of `2 ^ (-m)`
in `[0, 1]`. -/
theorem tent_iterate_natCast_div_two_pow {m k : ℕ} (hk : k ≤ 2 ^ m) :
    tent^[m] ((k : ℝ) / 2 ^ m) = if Even k then 0 else 1 := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rcases hk.lt_or_eq with hk | rfl
  · rw [tent_iterate_of_mem_Icc hk ⟨le_rfl, by gcongr; linarith⟩, mul_div_cancel₀ _ h2]
    split_ifs <;> ring
  · -- The point `1`: `Δ^[0]` is the identity, and a positive iterate vanishes there.
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self h2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [tent_iterate_eq_zero_of_notMem_Ioo hm.ne' (by simp),
        ite_eq_left ((Nat.even_pow' hm.ne').2 even_two)]

/-- An open interval containing none of the dyadic points `k / 2 ^ m`, `0 ≤ k ≤ 2 ^ m`, either
misses `(0, 1)` or lies in one dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with `k < 2 ^ m`:
that of its midpoint. -/
private theorem disjoint_or_subset_Icc_dyadic {m : ℕ} {a b : ℝ}
    (hab : ∀ k : ℕ, k ≤ 2 ^ m → (k : ℝ) / 2 ^ m ∉ Ioo a b) :
    Disjoint (Ioo a b) (Ioo 0 1) ∨
      ∃ k : ℕ, k < 2 ^ m ∧ Ioo a b ⊆ Icc ((k : ℝ) / 2 ^ m) ((k + 1) / 2 ^ m) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rcases le_or_gt b a with hba | hab'
  · exact .inl (by rw [Ioo_eq_empty (not_lt.2 hba)]; exact disjoint_bot_left)
  set c := (a + b) / 2
  have hac : a < c := by simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  have h0 : (0 : ℝ) ∉ Ioo a b := by simpa using hab 0 (Nat.zero_le _)
  have h1 : (1 : ℝ) ∉ Ioo a b := by simpa [h2.ne'] using hab (2 ^ m) le_rfl
  rcases le_or_gt c 0 with hc0 | hc0
  · exact .inl (disjoint_left.2 fun x hx hx' => h0 ⟨by linarith, by linarith [hx.2, hx'.1]⟩)
  rcases le_or_gt 1 c with hc1 | hc1
  · exact .inl (disjoint_left.2 fun x hx hx' => h1 ⟨by linarith [hx.1, hx'.2], by linarith⟩)
  -- The dyadic interval containing the midpoint `c` has index `k = ⌊2 ^ m * c⌋`.
  set k := ⌊2 ^ m * c⌋₊
  have hk : k < 2 ^ m := by
    have : 2 ^ m * c < (2 ^ m : ℕ) := by push_cast; nlinarith
    exact (Nat.floor_lt (by positivity)).2 this
  have hkc : (k : ℝ) / 2 ^ m ≤ c := by
    rw [div_le_iff₀ h2, mul_comm]
    exact Nat.floor_le (by positivity)
  have hck : c < ((k : ℝ) + 1) / 2 ^ m := by
    rw [lt_div_iff₀ h2, mul_comm]
    exact Nat.lt_floor_add_one _
  have hak : (k : ℝ) / 2 ^ m ≤ a := by
    by_contra h
    exact hab k hk.le ⟨not_le.1 h, by linarith⟩
  have hkb : b ≤ ((k : ℝ) + 1) / 2 ^ m := by
    by_contra h
    have := hab (k + 1) hk
    push_cast at this
    exact this ⟨by linarith, not_le.1 h⟩
  exact .inr ⟨k, hk, fun x hx => ⟨hak.trans hx.1.le, hx.2.le.trans hkb⟩⟩

/-- The iterate `Δ^[m]` is affine off the `2 ^ m + 1` dyadic points `k / 2 ^ m`,
`0 ≤ k ≤ 2 ^ m`: it is affine on each dyadic interval of length `2 ^ (-m)` in `[0, 1]`, and for
`m ≠ 0` it vanishes off `[0, 1]`. -/
theorem affineOffFinset_tent_iterate (m : ℕ) :
    AffineOffFinset tent^[m] ((Finset.range (2 ^ m + 1)).image fun k : ℕ => (k : ℝ) / 2 ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Function.iterate_zero]
    have h := AffineOffFinset.affine 1 0
      ((Finset.range (2 ^ 0 + 1)).image fun k : ℕ => (k : ℝ) / 2 ^ 0)
    simp only [one_mul, add_zero] at h
    exact h
  refine affineOffFinset_iff_forall_notMem.2 fun a b hab => ?_
  rcases disjoint_or_subset_Icc_dyadic (m := m) (a := a) (b := b)
    (fun k hk => hab _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩))
    with hd | ⟨k, hk, hcell⟩
  · exact ⟨0, 0, fun x hx => by
      rw [tent_iterate_eq_zero_of_notMem_Ioo hm.ne' (disjoint_left.1 hd hx)]
      ring⟩
  by_cases he : Even k
  · exact ⟨2 ^ m, -k, fun x hx => by
      rw [tent_iterate_of_mem_Icc hk (hcell hx), ite_eq_left he]
      ring⟩
  · exact ⟨-2 ^ m, k + 1, fun x hx => by
      rw [tent_iterate_of_mem_Icc hk (hcell hx), ite_eq_right he]
      ring⟩

/-- To the right of a dyadic point `k / 2 ^ m` with `k < 2 ^ m`, within one dyadic interval, the
iterate `Δ^[m]` moves away from its value at `k / 2 ^ m` with slope `2 ^ m` when `k` is even and
`-2 ^ m` when `k` is odd. -/
private theorem tent_iterate_add_of_lt {m k : ℕ} (hk : k < 2 ^ m) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2 ^ m) :
    tent^[m] ((k : ℝ) / 2 ^ m + δ) =
      tent^[m] ((k : ℝ) / 2 ^ m) + if Even k then 2 ^ m * δ else -(2 ^ m * δ) := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [tent_iterate_of_mem_Icc hk ⟨by linarith, by rw [add_div]; linarith⟩,
    tent_iterate_natCast_div_two_pow hk.le, mul_add, mul_div_cancel₀ _ h2]
  split_ifs <;> ring

/-- To the left of a dyadic point `k / 2 ^ m` with `0 < k ≤ 2 ^ m`, within one dyadic interval,
the iterate `Δ^[m]` moves away from its value at `k / 2 ^ m` with slope `-2 ^ m` when `k` is even
and `2 ^ m` when `k` is odd. -/
private theorem tent_iterate_sub_of_pos {m k : ℕ} (hk₀ : 0 < k) (hk : k ≤ 2 ^ m) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ m) :
    tent^[m] ((k : ℝ) / 2 ^ m - δ) =
      tent^[m] ((k : ℝ) / 2 ^ m) + if Even k then 2 ^ m * δ else -(2 ^ m * δ) := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hx : ((j + 1 : ℕ) : ℝ) / 2 ^ m - δ ∈ Icc ((j : ℝ) / 2 ^ m) ((j + 1) / 2 ^ m) := by
    push_cast
    constructor <;> [rw [add_div]; skip] <;> linarith
  rw [tent_iterate_of_mem_Icc (by omega) hx, tent_iterate_natCast_div_two_pow hk, mul_sub,
    mul_div_cancel₀ _ h2]
  simp only [Nat.even_add_one]
  push_cast
  split_ifs <;> ring

/-- For `m ≠ 0` and `0 < δ ≤ 2 ^ (-m)`, the second difference
`Δ^[m](p - δ) + Δ^[m](p + δ) - 2 Δ^[m](p)` at a dyadic point `p = k / 2 ^ m`, `0 ≤ k ≤ 2 ^ m`,
does not vanish: the slope of `Δ^[m]` changes at `p`, between `2 ^ m` and `-2 ^ m` inside
`(0, 1)` and between `0` and `± 2 ^ m` at the endpoints. -/
private theorem tent_iterate_sub_add_add_ne {m k : ℕ} (hm : m ≠ 0) (hk : k ≤ 2 ^ m) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2 ^ m) :
    tent^[m] ((k : ℝ) / 2 ^ m - δ) + tent^[m] ((k : ℝ) / 2 ^ m + δ) ≠
      2 * tent^[m] ((k : ℝ) / 2 ^ m) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hmδ : 0 < 2 ^ m * δ := by positivity
  have heven : Even (2 ^ m) := (Nat.even_pow' hm).2 even_two
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · -- At `0`, the slope is `0` on the left and `2 ^ m` on the right.
    have hl : tent^[m] (((0 : ℕ) : ℝ) / 2 ^ m - δ) = 0 := by
      refine tent_iterate_eq_zero_of_notMem_Ioo hm fun h => ?_
      simp only [Nat.cast_zero, zero_div, zero_sub, mem_Ioo] at h
      linarith [h.1]
    have hr := tent_iterate_add_of_lt (m := m) (k := 0) (by positivity) hδ₀.le hδ
    rw [ite_eq_left ⟨0, rfl⟩] at hr
    simp only [Nat.cast_zero, zero_div, tent_iterate_apply_zero] at hl hr ⊢
    linarith
  rcases hk.lt_or_eq with hk' | rfl
  · -- Inside `(0, 1)`, the slope changes sign.
    have hl := tent_iterate_sub_of_pos hk₀ hk hδ₀.le hδ
    have hr := tent_iterate_add_of_lt hk' hδ₀.le hδ
    by_cases he : Even k
    · rw [ite_eq_left he] at hl hr
      linarith
    · rw [ite_eq_right he] at hl hr
      linarith
  · -- At `1`, the slope is `-2 ^ m` on the left and `0` on the right.
    have hl := tent_iterate_sub_of_pos hk₀ hk hδ₀.le hδ
    rw [ite_eq_left heven] at hl
    have h1 := tent_iterate_natCast_div_two_pow hk
    rw [ite_eq_left heven] at h1
    have hr : tent^[m] (((2 ^ m : ℕ) : ℝ) / 2 ^ m + δ) = 0 := by
      refine tent_iterate_eq_zero_of_notMem_Ioo hm fun h => ?_
      simp only [Nat.cast_pow, Nat.cast_ofNat, div_self h2.ne'] at h
      linarith [h.2]
    linarith

/-- The breakpoints of `Δ^[m]` cannot be avoided: for `m ≠ 0`, every finite set off which `Δ^[m]`
is affine contains all `2 ^ m + 1` dyadic points `k / 2 ^ m`, `0 ≤ k ≤ 2 ^ m`, since the slope of
`Δ^[m]` changes at each of them. -/
theorem image_subset_of_affineOffFinset_tent_iterate {m : ℕ} (hm : m ≠ 0) {s : Finset ℝ}
    (hs : AffineOffFinset tent^[m] s) :
    (Finset.range (2 ^ m + 1)).image (fun k : ℕ => (k : ℝ) / 2 ^ m) ⊆ s := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  by_contra hps
  -- Some interval `(p - ε, p + ε)` misses `s`, so `Δ^[m]` is affine there.
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 s.finite_toSet.isClosed.isOpen_compl _ hps
  rw [Real.ball_eq_Ioo] at hεs
  obtain ⟨c, e, hce⟩ := hs.exists_eq_mul_add fun z hz hzε => hεs hzε hz
  set δ := min (ε / 2) (1 / 2 ^ m)
  have hδ₀ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  -- An affine function has vanishing second difference.
  refine tent_iterate_sub_add_add_ne hm hk hδ₀ (min_le_right _ _) ?_
  rw [hce _ ⟨by linarith, by linarith⟩, hce _ ⟨by linarith, by linarith⟩,
    hce _ ⟨by linarith, by linarith⟩]
  ring

/-- For `m ≠ 0`, `Δ^[m]` is affine off no set of fewer than `2 ^ m + 1` points: it has exactly
`2 ^ m + 2` affine pieces on `ℝ`. -/
theorem card_le_of_affineOffFinset_tent_iterate {m : ℕ} (hm : m ≠ 0) {s : Finset ℝ}
    (hs : AffineOffFinset tent^[m] s) : 2 ^ m + 1 ≤ s.card := by
  have hinj : Function.Injective fun k : ℕ => (k : ℝ) / 2 ^ m :=
    fun a b h => Nat.cast_injective ((div_left_inj₀ (by positivity)).1 h)
  calc 2 ^ m + 1 = ((Finset.range (2 ^ m + 1)).image fun k : ℕ => (k : ℝ) / 2 ^ m).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ s.card := Finset.card_le_card (image_subset_of_affineOffFinset_tent_iterate hm hs)

/-! ### Networks for the iterates -/

/-- The tent map is computed by a ReLU network of depth `2` with three hidden units
`σ(x)`, `σ(x - 1/2)` and `σ(x - 1)`. -/
theorem reluNetComputes_tent : ReLUNetComputes ![1, 3, 1] fun x : Fin 1 → ℝ => tent (x 0) := by
  refine reluNetComputes_depth_two_iff.2
    ⟨fun _ _ => 1, ![0, -(1 / 2), -1], ![2, -4, 2], 0, fun x => ?_⟩
  simp [Fin.sum_univ_three, dotProduct, tent_def, sub_eq_add_neg]

/-- The iterate `Δ^[m]` of the tent map is computed by a ReLU network of depth `m + 1` whose hidden
layers all have width `3` (Telgarsky, Lemma 3.11; Yarotsky, proof of Proposition 2): hidden layer
`i` holds `σ(y)`, `σ(y - 1/2)` and `σ(y - 1)` for `y = Δ^[i - 1] x`, and the next value
`Δ y = 2σ(y) - 4σ(y - 1/2) + 2σ(y - 1)` is merged into the following affine map. -/
theorem reluNetComputes_tent_iterate (m : ℕ) :
    ReLUNetComputes (fun i : Fin (m + 2) => if i = 0 ∨ i = Fin.last (m + 1) then 1 else 3)
      fun x : Fin 1 → ℝ => tent^[m] (x 0) := by
  induction m with
  | zero =>
    refine reluNetComputes_iff_reluNetRealizes.2 (reluNetRealizes_depth_one_iff.2
      ⟨by simp, by simp, 1, 0, fun x => ?_⟩)
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp
  | succ m ih =>
    have h := reluNetComputes_tent.comp (reluNetComputes_iff_reluNetRealizes.1 ih) (by omega)
    have hfun : ((fun y : Fin 1 → ℝ => tent (y 0)) ∘ fun x (_ : Fin 1) => tent^[m] (x 0)) =
        fun x : Fin 1 → ℝ => tent^[m + 1] (x 0) :=
      funext fun x => (Function.iterate_succ_apply' tent m (x 0)).symm
    rw [hfun] at h
    refine reluNetComputes_iff_reluNetRealizes.2
      ((reluNetComputes_iff_reluNetRealizes.1 h).congr_widths rfl fun i => ?_)
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ : (∃ j : Fin (m + 1), i = Fin.castAdd 2 j) ∨
        ∃ j : Fin 2, i = Fin.natAdd (m + 1) j :=
      Fin.addCases (m := m + 1) (n := 2) (fun j => .inl ⟨j, rfl⟩) (fun j => .inr ⟨j, rfl⟩) i
    · rw [Fin.append_left]
      simp only [Fin.init, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc,
        Fin.val_zero, Fin.val_last]
      have := j.isLt
      split_ifs <;> omega
    · rw [Fin.append_right]
      fin_cases j <;> simp only [Fin.ext_iff, Fin.val_cast, Fin.val_natAdd, Fin.val_last]
      · rw [ite_eq_right (by simp)]
        rfl
      · rw [ite_eq_left (by simp)]
        rfl

end TauCeti
