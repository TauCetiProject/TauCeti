/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The complement of a proportion of the first `n` integers

Let `k : ℕ → ℕ` satisfy `k n / n → a`. If `a ≤ 1`, the truncated differences satisfy
`(n - k n) / n → 1 - a`. If `a < 1`, then moreover `k n < n` for large `n`, and `n - k n → ∞`; for
`a = 1` these two statements can fail, as `k n = n` shows. The bound `k n < n` holds more generally
for a proportion `k i / m i → a < 1` of natural numbers `m i` that are eventually nonzero, along any
filter.

Subtracting from `m i` does not destroy an upper bound on a product: if `m i * x i → c` with
`x i ≥ 0`, then `(m i - k i) * x i` is eventually at most `d`, for every `d > c`.

If `k n / n → a`, then subtracting a constant `r` from `k n` does not change the limit of the
proportion, and neither does replacing `k n - r` by the positive number `max (k n - r) 1`. For
`a > 0` we have `k n → ∞`, so that `max (k n - r) 1` is equal to `k n - r` for large `n`. More
generally, a sequence with a nonzero limiting proportion is eventually equal to a positive one.

## Main results

* `Filter.Tendsto.eventually_lt_of_natCast_div`: if `k i / m i → a` with `a < 1`, and `m i ≠ 0`
  eventually, then eventually `k i < m i`.
* `Filter.Tendsto.natCast_sub_div`: `(n - k n) / n → 1 - a`, if `a ≤ 1`.
* `Filter.Tendsto.sub_atTop_of_natCast_div`: `n - k n → ∞`, if `a < 1`.
* `Filter.Tendsto.eventually_natCast_sub_mul_le`: if `m i * x i → c < d` and `x i ≥ 0` eventually,
  then eventually `(m i - k i) * x i ≤ d`.
* `Filter.Tendsto.atTop_of_natCast_div`: if `k i / m i → a > 0` and `m i → ∞`, then `k i → ∞`.
* `Filter.Tendsto.exists_neZero_and_eventually_eq_of_natCast_div`: if `k i / m i → a` with `a ≠ 0`,
  then `k` is eventually equal to a family of positive integers with the same limiting proportion.
* `Filter.Tendsto.eventually_max_sub_one_add_eq`: `max (k i - r) 1 + r = k i` for large `k i`.
* `Filter.Tendsto.natCast_max_sub_one_div`: `max (k i - r) 1 / m i → lim (k i / m i)` if `m i → ∞`.
-/

public section

open Filter Topology

namespace Filter.Tendsto

/-- If `k i / m i → a` with `a < 1`, for natural numbers `k i` and `m i` with `m i ≠ 0` eventually,
then eventually `k i < m i`. -/
theorem eventually_lt_of_natCast_div {ι 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [ClosedIciTopology 𝕜] {l : Filter ι}
    {k m : ι → ℕ} {a : 𝕜} (hk : Tendsto (fun i ↦ (k i : 𝕜) / m i) l (𝓝 a)) (ha : a < 1)
    (hm : ∀ᶠ i in l, m i ≠ 0) : ∀ᶠ i in l, k i < m i := by
  filter_upwards [hk.eventually_lt_const ha, hm] with i hi hi0
  rwa [div_lt_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi0)), Nat.cast_lt] at hi

/-- If `m i * x i → c` with `c < d`, for natural numbers `m i` and `x i ≥ 0` eventually, then
eventually `(m i - k i) * x i ≤ d`, where `m i - k i` is the truncated difference of natural
numbers. -/
theorem eventually_natCast_sub_mul_le {ι 𝕜 : Type*} [Semiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [ClosedIciTopology 𝕜] {l : Filter ι}
    {m : ι → ℕ} {x : ι → 𝕜} {c d : 𝕜} (h : Tendsto (fun i ↦ (m i : 𝕜) * x i) l (𝓝 c))
    (hcd : c < d) (hx : ∀ᶠ i in l, 0 ≤ x i) (k : ι → ℕ) :
    ∀ᶠ i in l, ((m i - k i : ℕ) : 𝕜) * x i ≤ d := by
  filter_upwards [h.eventually_le_const hcd, hx] with i hi hxi
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) hxi).trans hi

variable {k : ℕ → ℕ} {a : ℝ}

/-- If `k n / n → a` with `a ≤ 1`, then `(n - k n) / n → 1 - a`, where `n - k n` is the truncated
difference of natural numbers. For `a > 1` the limit is `0`. -/
theorem natCast_sub_div (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a)) (ha : a ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 (1 - a)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hk).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_left (sub_nonneg.2 ha)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← div_self hn', ← sub_div, ← zero_div (n : ℝ), max_div_div_right n.cast_nonneg]
  rcases le_total (k n) n with hkn | hkn
  · rw [Nat.cast_sub hkn, max_eq_left (sub_nonneg.2 (Nat.cast_le.2 hkn))]
  · rw [Nat.sub_eq_zero_of_le hkn, Nat.cast_zero, max_eq_right (sub_nonpos.2 (Nat.cast_le.2 hkn))]

/-- For natural numbers `k i` and `m i`, if `k i / m i → a > 0` and `m i → ∞`, then `k i → ∞`. -/
theorem atTop_of_natCast_div {ι 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter ι} {k m : ι → ℕ} {a : 𝕜}
    (hk : Tendsto (fun i ↦ (k i : 𝕜) / m i) l (𝓝 a)) (ha : 0 < a) (hm : Tendsto m l atTop) :
    Tendsto k l atTop := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- Some ratio is positive and less than `2 * a`, so that `1 / (2 * M) < a` for some `M ≥ 1`.
  obtain ⟨M, hM, hMa⟩ : ∃ M : ℕ, 0 < M ∧ ((2 * M : ℕ) : 𝕜)⁻¹ < a := by
    obtain ⟨i, hi, hi'⟩ := ((hk.eventually_const_lt ha).and
      (hk.eventually_lt_const (lt_two_mul_self ha))).exists
    have hm0 : 0 < m i := Nat.pos_of_ne_zero fun h ↦ hi.ne' (by rw [h, Nat.cast_zero, div_zero])
    have hk0 : 1 ≤ k i := Nat.one_le_iff_ne_zero.2 fun h ↦ hi.ne' (by
      rw [h, Nat.cast_zero, zero_div])
    refine ⟨m i, hm0, (inv_lt_iff_one_lt_mul₀ (by positivity)).2 ?_⟩
    calc (1 : 𝕜) ≤ k i := by exact_mod_cast hk0
      _ < 2 * a * m i := (div_lt_iff₀ (Nat.cast_pos.2 hm0)).1 hi'
      _ = a * (2 * m i : ℕ) := by push_cast; ring
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hk.eventually_const_lt hMa, hm.eventually_ge_atTop (2 * M * b),
    hm.eventually_ne_atTop 0] with i hi hb hi0
  rw [lt_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi0)), inv_mul_lt_iff₀ (by positivity)] at hi
  exact Nat.le_of_mul_le_mul_left (hb.trans (by exact_mod_cast hi.le)) (by positivity)

/-- If `k i / m i → a` with `a ≠ 0`, for natural numbers `k i` and `m i`, then `k` is eventually
equal to a family `k'` of positive integers with `k' i / m i → a`. This reduces limit theorems for
objects of size `k i` to nonempty ones. -/
theorem exists_neZero_and_eventually_eq_of_natCast_div {ι 𝕜 : Type*} [Semifield 𝕜]
    [TopologicalSpace 𝕜] [T1Space 𝕜] {l : Filter ι} {k m : ι → ℕ} {a : 𝕜}
    (hk : Tendsto (fun i ↦ (k i : 𝕜) / m i) l (𝓝 a)) (ha : a ≠ 0) :
    ∃ k' : ι → ℕ, (∀ i, NeZero (k' i)) ∧ (∀ᶠ i in l, k' i = k i) ∧
      Tendsto (fun i ↦ (k' i : 𝕜) / m i) l (𝓝 a) := by
  have h : ∀ᶠ i in l, max (k i) 1 = k i := by
    filter_upwards [hk.eventually_ne ha] with i hi
    refine max_eq_left (Nat.one_le_iff_ne_zero.2 fun h ↦ hi ?_)
    rw [h, Nat.cast_zero, zero_div]
  exact ⟨fun i ↦ max (k i) 1, fun _ ↦ .of_pos (lt_max_of_lt_right one_pos), h,
    hk.congr' (h.mono fun i hi ↦ by simp only [hi])⟩

/-- If `k n / n → a` with `a < 1`, then `n - k n → ∞`. -/
theorem sub_atTop_of_natCast_div (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a))
    (ha : a < 1) : Tendsto (fun n ↦ n - k n) atTop atTop :=
  (hk.natCast_sub_div ha.le).atTop_of_natCast_div (sub_pos.2 ha) tendsto_id

/-- If `k i → ∞`, then eventually `max (k i - r) 1` is `k i - r`, and `r ≤ k i`. -/
theorem eventually_max_sub_one_add_eq {ι : Type*} {l : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k l atTop) (r : ℕ) : ∀ᶠ i in l, max (k i - r) 1 + r = k i := by
  filter_upwards [hk.eventually_ge_atTop (r + 1)] with i hi
  omega

/-- If `k i / m i → a` for natural numbers with `m i → ∞`, then `max (k i - r) 1 / m i → a`. -/
theorem natCast_max_sub_one_div {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Archimedean 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter ι} {k m : ι → ℕ} {a : 𝕜}
    (hk : Tendsto (fun i ↦ (k i : 𝕜) / m i) l (𝓝 a)) (hm : Tendsto m l atTop) (r : ℕ) :
    Tendsto (fun i ↦ ((max (k i - r) 1 : ℕ) : 𝕜) / m i) l (𝓝 a) := by
  have hm' : Tendsto (fun i ↦ (m i : 𝕜)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have hlow := hk.sub (hm'.const_div_atTop (r : 𝕜))
  have hup := hk.add (hm'.const_div_atTop (1 : 𝕜))
  rw [sub_zero] at hlow
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun i ↦ ?_) fun i ↦ ?_
  · dsimp only
    rw [← sub_div]
    gcongr
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : k i ≤ max (k i - r) 1 + r)
  · dsimp only
    rw [← add_div]
    gcongr
    exact_mod_cast (by omega : max (k i - r) 1 ≤ k i + 1)

end Filter.Tendsto
