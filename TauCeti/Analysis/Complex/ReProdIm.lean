/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic

/-!
# The sets `s ×ℂ t` and periodicity in the coordinate directions

Facts about the sets `s ×ℂ t = {z | z.re ∈ s ∧ z.im ∈ t}` that are used for functions on `ℂ`
periodic under `z ↦ z + 1` or `z ↦ z + i`.

* `Complex.reProdIm_union_right`: `s ×ℂ (t ∪ t') = s ×ℂ t ∪ s ×ℂ t'`.
* `Complex.conj_bijOn_reProdIm_Ioc`: conjugation bijects a product with a half-open height
  interval onto the product with the reflected height interval.
* `Complex.sub_floor_mem_reProdIm`: subtracting the lattice vector `⌊z.re⌋ + ⌊z.im⌋ i` moves `z`
  into the unit square `[0, 1) ×ℂ [0, 1)`.
* `Complex.re_sub_floor_re_mem_Ico`: subtracting `⌊z.re⌋` moves `z` into the strip
  `0 ≤ Re z < 1`.
* `Function.Periodic.le_of_le_on_strip`: a bound on the strip `0 ≤ Re z ≤ 1` bounds a
  `1`-periodic real function everywhere.
* `Function.Periodic.exists_re_eq_and_im_mem_Ico_and_apply_eq`: a map periodic under
  `z ↦ z + i` takes each of its values at a point with the same real part and imaginary part in
  `[0, 1)`.
* `Function.Periodic.exists_bound_of_continuousOn_reProdIm_univ`: a function periodic under
  `z ↦ z + i` and continuous on a vertical band `s ×ℂ univ` over a compact `s` is bounded there.
* `Function.Periodic.exists_isLocalMax_of_continuous`: a continuous function periodic under
  `z ↦ z + i` which on two circles `|ℜ w| = S` is smaller than at a point between them has a local
  maximum between them, at least as large as that value.
-/

public section

open Function Set

namespace Complex

/-- The set `s ×ℂ t` distributes over unions in the imaginary factor. -/
theorem reProdIm_union_right (s t t' : Set ℝ) : s ×ℂ (t ∪ t') = s ×ℂ t ∪ s ×ℂ t' := by
  ext z
  simp only [mem_reProdIm, mem_union, and_or_left]

open scoped ComplexConjugate in
/-- Complex conjugation bijects the product with the height interval `Ioc a b` onto the
product with the reflected height interval `Ico (-b) (-a)`, keeping the real factor fixed. -/
theorem conj_bijOn_reProdIm_Ioc {S : Set ℝ} {a b : ℝ} :
    BijOn (conj : ℂ → ℂ) (S ×ℂ Ioc a b) (S ×ℂ Ico (-b) (-a)) := by
  have hmem (z : ℂ) : conj z ∈ S ×ℂ Ico (-b) (-a) ↔ z ∈ S ×ℂ Ioc a b := by
    simp only [mem_reProdIm, conj_re, conj_im, mem_Ico, mem_Ioc, neg_le_neg_iff,
      neg_lt_neg_iff, and_comm]
  exact (starRingAut : ℂ ≃+* ℂ).toEquiv.bijOn hmem

/-- Subtracting the lattice vector `⌊z.re⌋ + ⌊z.im⌋ i` moves `z` into the unit square. -/
theorem sub_floor_mem_reProdIm (z : ℂ) :
    z - ((⌊z.re⌋ : ℂ) + ⌊z.im⌋ * I) ∈ Ico 0 1 ×ℂ Ico 0 1 := by
  simp only [mem_reProdIm, sub_re, add_re, intCast_re, mul_re, intCast_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, sub_im, add_im, mul_im, zero_add, mem_Ico, sub_nonneg]
  exact ⟨⟨Int.floor_le _, by linarith [Int.lt_floor_add_one z.re]⟩,
    Int.floor_le _, by linarith [Int.lt_floor_add_one z.im]⟩

/-- Subtracting `⌊z.re⌋` moves `z` into the strip `0 ≤ Re z < 1`. -/
theorem re_sub_floor_re_mem_Ico (z : ℂ) : (z - ⌊z.re⌋).re ∈ Ico 0 1 := by
  rw [sub_re, intCast_re]
  exact ⟨Int.fract_nonneg z.re, Int.fract_lt_one z.re⟩

end Complex

namespace Function

open Complex

/-- A `1`-periodic real function on `ℂ` that is bounded by `M` on the strip `0 ≤ Re z ≤ 1` is
bounded by `M` everywhere. -/
theorem Periodic.le_of_le_on_strip {q : ℂ → ℝ} (hq : Function.Periodic q 1) {M : ℝ}
    (hM : ∀ z : ℂ, z.re ∈ Icc 0 1 → q z ≤ M) (z : ℂ) : q z ≤ M := by
  rw [← hq.sub_int_mul_eq ⌊z.re⌋, mul_one]
  exact hM _ (Ico_subset_Icc_self (re_sub_floor_re_mem_Ico z))

/-- A map periodic under `z ↦ z + i` takes each of its values at a point with the same real part
and imaginary part in `[0, 1)`. -/
theorem Periodic.exists_re_eq_and_im_mem_Ico_and_apply_eq {X : Type*} {g : ℂ → X}
    (hg : Periodic g I) (z : ℂ) : ∃ w : ℂ, w.re = z.re ∧ w.im ∈ Ico 0 1 ∧ g w = g z := by
  refine ⟨z - ⌊z.im⌋ * I, by simp, ?_, hg.sub_int_mul_eq _⟩
  simp only [sub_im, mul_im, intCast_re, I_im, mul_one, intCast_im, I_re, mul_zero, add_zero,
    mem_Ico, sub_nonneg]
  exact ⟨Int.floor_le _, by linarith [Int.lt_floor_add_one z.im]⟩

/-- A function periodic under `z ↦ z + i` and continuous on the vertical band `s ×ℂ univ` over a
compact set `s` is bounded on that band. -/
theorem Periodic.exists_bound_of_continuousOn_reProdIm_univ {E : Type*} [SeminormedAddGroup E]
    {g : ℂ → E} (hg : Periodic g I) {s : Set ℝ} (hs : IsCompact s)
    (hc : ContinuousOn g (s ×ℂ univ)) : ∃ C, ∀ z ∈ s ×ℂ univ, ‖g z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hs.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono fun z (hz : z ∈ s ×ℂ Icc 0 1) ↦ ⟨hz.1, mem_univ _⟩)
  refine ⟨C, fun z hz ↦ ?_⟩
  obtain ⟨w, hre, him, hw⟩ := hg.exists_re_eq_and_im_mem_Ico_and_apply_eq z
  rw [← hw]
  exact hC w ⟨(hre ▸ hz.1 : w.re ∈ s), Ico_subset_Icc_self him⟩

/-- A continuous function on the plane, periodic under `z ↦ z + i`, which on the two circles
`|ℜ w| = S` is smaller than its value at a point `z` with `|ℜ z| ≤ S`, has a local maximum `z₁`
with `|ℜ z₁| < S` and `g z ≤ g z₁`: it is maximized on the fundamental domain `[-S, S] × [0, 1]`,
and by periodicity a maximizer off the two circles is a local maximum on the plane. -/
theorem Periodic.exists_isLocalMax_of_continuous {g : ℂ → ℝ} (hper : Periodic g I)
    (hgc : Continuous g) {S : ℝ} {z : ℂ} (hz : |z.re| ≤ S)
    (hS : ∀ w : ℂ, |w.re| = S → g w < g z) : ∃ z₁, g z ≤ g z₁ ∧ |z₁.re| < S ∧ IsLocalMax g z₁ := by
  -- Every value of `g` on `|ℜ w| ≤ S` is taken on the fundamental domain `K = [-S, S] × [0, 1]`.
  set K := Icc (-S) S ×ℂ Icc (0 : ℝ) 1
  have hred (w : ℂ) (hw : |w.re| ≤ S) : ∃ w' ∈ K, g w' = g w := by
    obtain ⟨w', hre, him, hw'⟩ := hper.exists_re_eq_and_im_mem_Ico_and_apply_eq w
    refine ⟨w', ⟨?_, Ico_subset_Icc_self him⟩, hw'⟩
    rw [mem_preimage, hre]
    exact abs_le.1 hw
  obtain ⟨z', hz'K, hz'⟩ := hred z hz
  obtain ⟨z₁, hz₁K, hmax⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn ⟨z', hz'K⟩ hgc.continuousOn
  have hgz : g z ≤ g z₁ := hz' ▸ hmax hz'K
  have hz₁S : |z₁.re| < S :=
    (abs_le.2 hz₁K.1).lt_of_ne fun h ↦ (hS z₁ h).not_ge hgz
  refine ⟨z₁, hgz, hz₁S, ?_⟩
  filter_upwards [(isOpen_lt (continuous_abs.comp continuous_re) continuous_const).mem_nhds
    hz₁S] with w hw
  obtain ⟨w', hw'K, hw'⟩ := hred w hw.le
  exact hw' ▸ hmax hw'K

end Function
