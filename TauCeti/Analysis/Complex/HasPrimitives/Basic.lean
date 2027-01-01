/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Complex.Rectangle

/-!
# Primitives of holomorphic functions and wedge integrals on product domains

Mathlib's `DifferentiableOn.isExactOn_ball` gives every holomorphic function on a disc a
primitive there, built from `Complex.wedgeIntegral`. This file records:

* `DifferentiableOn.exists_hasDerivAt_eqOn_ball_inter` -- a primitive of a holomorphic integrand
  on `ball c r ∩ U`, for convex `U`, is the restriction of a primitive on `ball c r`.
* `Differentiable.hasDerivAt_smul_integral_comp_mul` -- for an entire `f`, the segment integral
  `w ↦ w ∫₀¹ f(tw) dt` is a primitive of `f`.
* `Differentiable.hasDerivAt_integral_mul_comp_mul` -- the same for a scalar entire `f`, with `w`
  inside the integral: `w ↦ ∫₀¹ w f(tw) dt` is a primitive of `f`.
* `TauCeti.norm_wedgeIntegral_le_of_norm_le_const` and
  `TauCeti.norm_wedgeIntegral_le_of_norm_le_mul_norm` -- norm bounds on
  `Complex.wedgeIntegral z w f` from constant or linear bounds on `Complex.Rectangle z w`.
* `TauCeti.isConservativeOn_iff_wedgeIntegral_add_eq_zero` -- test conservativity on
  rectangles with strictly increasing real and imaginary coordinates.
* `ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_add_re` and
  `ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_add_im` -- the boundary integral of a continuous
  function is additive when a rectangle is cut by a vertical or by a horizontal line.
* `Complex.isConservativeOn_of_continuousOn_of_differentiableOn_interior` -- Cauchy–Goursat
  conservativity on any set `S` for functions continuous on `S` and holomorphic on `interior S`.
* `ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_zero` and
  `ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_of_differentiableOn_sdiff` -- the boundary
  integral of a function continuous on a rectangle vanishes if the function is holomorphic inside,
  and equals that over a smaller rectangle contained in it if the function is holomorphic inside and
  off the smaller one.
* `Complex.IsConservativeOn.wedgeIntegral_sub_wedgeIntegral_eq_of_mem_reProdIm`,
  `Complex.IsConservativeOn.continuousOn_wedgeIntegral_of_mem_reProdIm`, and
  `Complex.IsConservativeOn.hasDerivAt_wedgeIntegral_of_mem_reProdIm` -- path additivity (adapting
  `Complex.IsConservativeOn.eventually_nhds_wedgeIntegral_sub_wedgeIntegral` from
  `Mathlib.Analysis.Complex.HasPrimitives`), continuity, and differentiation of
  `Complex.wedgeIntegral` on any axis-aligned product `A ×ℂ B` of order-connected real sets
  (covering half-planes, open and closed strips, and rectangles, including base points on the
  boundary).

The segment-integral lemma is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Complex/SegmentPrimitive.lean`.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

section BallInter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A holomorphic integrand `g` on a disc has a primitive on the disc agreeing with any given
primitive `f` of `g` on the intersection of the disc with a convex set `U`. -/
theorem DifferentiableOn.exists_hasDerivAt_eqOn_ball_inter {f g : ℂ → E} {c : ℂ} {r : ℝ}
    {U : Set ℂ} (hg : DifferentiableOn ℂ g (ball c r)) (hU : Convex ℝ U)
    (hf : ∀ z ∈ ball c r ∩ U, HasDerivWithinAt f (g z) (ball c r ∩ U) z) :
    ∃ G : ℂ → E, (∀ z ∈ ball c r, HasDerivAt G (g z) z) ∧ EqOn G f (ball c r ∩ U) := by
  obtain ⟨P, hP⟩ := hg.isExactOn_ball
  rcases (ball c r ∩ U).eq_empty_or_nonempty with hV | ⟨z₀, hz₀⟩
  · exact ⟨P, hP, by simp [hV]⟩
  refine ⟨fun z ↦ P z + (f z₀ - P z₀), fun z hz ↦ (hP z hz).add_const _, fun z hz ↦ ?_⟩
  have hderiv (w) (hw : w ∈ ball c r ∩ U) :
      HasDerivWithinAt (f - P) 0 (ball c r ∩ U) w := by
    simpa using (hf w hw).sub (hP w hw.1).hasDerivWithinAt
  have := ((convex_ball c r).inter hU).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ norm_zero.le) hz₀ hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Pi.sub_apply, Pi.sub_apply] at this
  simp [← this]

/-- For an entire function `f`, the straight-segment integral `w ↦ w ∫₀¹ f(tw) dt` is a primitive
of `f`. -/
theorem Differentiable.hasDerivAt_smul_integral_comp_mul {f : ℂ → E}
    (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (fun w : ℂ => w • (∫ t : ℝ in 0..1, f (t * w))) (f z) z := by
  obtain ⟨g, hg⟩ := hf.isExactOn_univ
  have hg' (w : ℂ) := hg w (mem_univ w)
  have he : (fun w : ℂ => w • (∫ t : ℝ in 0..1, f (t * w))) = fun w => g w - g 0 :=
    funext fun w => by
      simpa [Complex.real_smul] using intervalIntegral.integral_unitInterval_deriv_eq_sub
        (z₀ := 0) (z₁ := w) (hf.continuous.comp (by fun_prop)).continuousOn
        (fun t _ => hg' _)
  rw [he]
  exact (hg' z).sub_const _

/-- For an entire function `f : ℂ → ℂ`, the straight-segment integral `w ↦ ∫₀¹ w f(tw) dt` is a
primitive of `f`: `Differentiable.hasDerivAt_smul_integral_comp_mul` with `w` moved inside the
integral. -/
theorem Differentiable.hasDerivAt_integral_mul_comp_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (z : ℂ) : HasDerivAt (fun w : ℂ => ∫ t : ℝ in 0..1, w * f (t * w)) (f z) z := by
  simpa only [intervalIntegral.integral_const_mul, smul_eq_mul] using
    hf.hasDerivAt_smul_integral_comp_mul z

end BallInter

noncomputable section WedgeIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

namespace TauCeti

/-- If `‖f u‖ ≤ M` throughout `Rectangle z w`, then `‖wedgeIntegral z w f‖ ≤ 2 * M * ‖w - z‖`. -/
theorem norm_wedgeIntegral_le_of_norm_le_const {M : ℝ} {z w : ℂ}
    (hf : ∀ u ∈ Rectangle z w, ‖f u‖ ≤ M) : ‖wedgeIntegral z w f‖ ≤ 2 * M * ‖w - z‖ := by
  have hre : ‖∫ x in z.re..w.re, f (x + z.im * I)‖ ≤ M * |w.re - z.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
      hf _ ⟨by simpa using uIoc_subset_uIcc hx, by simp⟩
  have him : ‖∫ y in z.im..w.im, f (w.re + y * I)‖ ≤ M * |w.im - z.im| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      hf _ ⟨by simp, by simpa using uIoc_subset_uIcc hy⟩
  have hM : 0 ≤ M := (norm_nonneg (f z)).trans (hf z ⟨left_mem_uIcc, left_mem_uIcc⟩)
  calc ‖wedgeIntegral z w f‖
      ≤ ‖∫ x in z.re..w.re, f (x + z.im * I)‖ + ‖I • ∫ y in z.im..w.im, f (w.re + y * I)‖ :=
        norm_add_le _ _
    _ ≤ M * |w.re - z.re| + M * |w.im - z.im| := by simpa [norm_smul] using add_le_add hre him
    _ ≤ M * ‖w - z‖ + M * ‖w - z‖ := by
        rw [← sub_re, ← sub_im]; gcongr <;> [exact abs_re_le_norm _; exact abs_im_le_norm _]
    _ = 2 * M * ‖w - z‖ := by ring

/-- Under a linear norm bound `‖f u‖ ≤ C₀ * ‖u‖` on `Rectangle z w`, the wedge integral satisfies
`‖wedgeIntegral z w f‖ ≤ 2 * C₀ * (‖z‖ + ‖w - z‖) * ‖w - z‖`. -/
theorem norm_wedgeIntegral_le_of_norm_le_mul_norm {C₀ : ℝ} {z w : ℂ}
    (hf : ∀ u ∈ Rectangle z w, ‖f u‖ ≤ C₀ * ‖u‖) :
    ‖wedgeIntegral z w f‖ ≤ 2 * C₀ * (‖z‖ + ‖w - z‖) * ‖w - z‖ := by
  by_cases hzw : z = 0 ∧ w = 0; · simp [hzw.1, hzw.2, wedgeIntegral]
  have hC₀ : 0 ≤ C₀ := (not_and_or.1 hzw).elim
    (fun hz ↦ nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hf z ⟨left_mem_uIcc, left_mem_uIcc⟩)) (norm_pos_iff.2 hz))
    (fun hw ↦ nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hf w ⟨right_mem_uIcc, right_mem_uIcc⟩)) (norm_pos_iff.2 hw))
  refine (norm_wedgeIntegral_le_of_norm_le_const (M := C₀ * (‖z‖ + ‖w - z‖)) fun u hu ↦
    (hf u hu).trans <| mul_le_mul_of_nonneg_left ((norm_le_insert' u z).trans <|
      add_le_add_right (by simpa [dist_eq_norm, norm_sub_rev z w] using
        dist_le_of_mem_rectangle hu ⟨left_mem_uIcc, left_mem_uIcc⟩) _)
      hC₀).trans_eq (by ring)

/-- A function is conservative precisely when the sum of its two wedge integrals
vanishes on every rectangle with strictly increasing real and imaginary coordinates.
No continuity or integrability assumption is needed to change the order of the corners. -/
theorem isConservativeOn_iff_wedgeIntegral_add_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {U : Set ℂ} :
    IsConservativeOn f U ↔ ∀ z w : ℂ, z.re < w.re → z.im < w.im → Rectangle z w ⊆ U →
      wedgeIntegral z w f + wedgeIntegral w z f = 0 := by
  refine ⟨fun h z w _ _ hsub => add_eq_zero_iff_eq_neg.mpr (h z w hsub), ?_⟩
  intro h z w hsub
  rw [← add_eq_zero_iff_eq_neg]
  wlog hre : z.re ≤ w.re generalizing z w
  · rw [add_comm]
    apply this w z _ (le_of_not_ge hre)
    simpa only [Rectangle, uIcc_comm w.re z.re, uIcc_comm w.im z.im] using hsub
  rcases hre.eq_or_lt with he | hr
  · simp [wedgeIntegral_add_wedgeIntegral_eq, he]
  rcases lt_trichotomy z.im w.im with hi | he | hi
  · exact h z w hr hi hsub
  · simp [wedgeIntegral_add_wedgeIntegral_eq, he]
  -- Crossing the corners reverses the orientation of the boundary.
  have hc := h ⟨z.re, w.im⟩ ⟨w.re, z.im⟩ hr hi (by
    simpa only [Rectangle, uIcc_comm w.im z.im] using hsub)
  rw [wedgeIntegral_add_wedgeIntegral_eq] at hc ⊢
  dsimp only at hc
  simp only [intervalIntegral.integral_symm z.im w.im, smul_neg] at hc
  apply neg_eq_zero.mp
  rw [← hc]
  abel

end TauCeti

/-- **Cutting a rectangle by a vertical line.** The integral of a continuous function along the
boundary of a rectangle is the sum of its integrals along the boundaries of the two parts into which
the line `re = t` cuts the rectangle. -/
theorem ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_add_re {z w : ℂ}
    (hf : ContinuousOn f (Rectangle z w)) {t : ℝ} (ht : t ∈ [[z.re, w.re]]) :
    wedgeIntegral z w f + wedgeIntegral w z f =
      (wedgeIntegral z ⟨t, w.im⟩ f + wedgeIntegral ⟨t, w.im⟩ z f) +
        (wedgeIntegral ⟨t, z.im⟩ w f + wedgeIntegral w ⟨t, z.im⟩ f) := by
  have hint {y : ℝ} (hy : y ∈ [[z.im, w.im]]) {a b : ℝ} (ha : a ∈ [[z.re, w.re]])
      (hb : b ∈ [[z.re, w.re]]) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) volume a b :=
    hf.intervalIntegrable_horizontal ordConnected_uIcc ha hb hy
  simp only [wedgeIntegral_add_wedgeIntegral_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint left_mem_uIcc left_mem_uIcc ht)
      (hint left_mem_uIcc ht right_mem_uIcc),
    ← intervalIntegral.integral_add_adjacent_intervals (hint right_mem_uIcc left_mem_uIcc ht)
      (hint right_mem_uIcc ht right_mem_uIcc)]
  abel

/-- **Cutting a rectangle by a horizontal line.** The integral of a continuous function along the
boundary of a rectangle is the sum of its integrals along the boundaries of the two parts into which
the line `im = t` cuts the rectangle. -/
theorem ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_add_im {z w : ℂ}
    (hf : ContinuousOn f (Rectangle z w)) {t : ℝ} (ht : t ∈ [[z.im, w.im]]) :
    wedgeIntegral z w f + wedgeIntegral w z f =
      (wedgeIntegral z ⟨w.re, t⟩ f + wedgeIntegral ⟨w.re, t⟩ z f) +
        (wedgeIntegral ⟨z.re, t⟩ w f + wedgeIntegral w ⟨z.re, t⟩ f) := by
  have hint {x : ℝ} (hx : x ∈ [[z.re, w.re]]) {a b : ℝ} (ha : a ∈ [[z.im, w.im]])
      (hb : b ∈ [[z.im, w.im]]) :
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume a b :=
    hf.intervalIntegrable_vertical ordConnected_uIcc hx ha hb
  simp only [wedgeIntegral_add_wedgeIntegral_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint left_mem_uIcc left_mem_uIcc ht)
      (hint left_mem_uIcc ht right_mem_uIcc),
    ← intervalIntegral.integral_add_adjacent_intervals (hint right_mem_uIcc left_mem_uIcc ht)
      (hint right_mem_uIcc ht right_mem_uIcc), smul_add, smul_add]
  abel

/-- Cauchy–Goursat conservativity up to the boundary: a function continuous on `S` and holomorphic
on `interior S` has zero integral around every closed axis-aligned rectangle contained in `S`. -/
theorem Complex.isConservativeOn_of_continuousOn_of_differentiableOn_interior {S : Set ℂ}
    (hcont : ContinuousOn f S) (hdiff : DifferentiableOn ℂ f (interior S)) :
    IsConservativeOn f S := fun z w hzw ↦ by
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  exact integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w (hcont.mono hzw)
    (hdiff.mono <| interior_maximal
      (fun _ hp ↦ hzw ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
      (isOpen_Ioo.reProdIm isOpen_Ioo))

/-- **Cauchy's theorem for a rectangle.** The boundary integral of a function continuous on a closed
rectangle and holomorphic in its interior is zero. -/
theorem ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_zero {z w : ℂ}
    (hf : ContinuousOn f (Rectangle z w)) (hd : DifferentiableOn ℂ f (interior (Rectangle z w))) :
    wedgeIntegral z w f + wedgeIntegral w z f = 0 :=
  add_eq_zero_iff_eq_neg.mpr
    (isConservativeOn_of_continuousOn_of_differentiableOn_interior hf hd z w Subset.rfl)

/-- **Shrinking a rectangle.** Let `f` be continuous on the rectangle with lower left corner `z` and
upper right corner `w`, and holomorphic in its interior outside a smaller rectangle contained in it,
with lower left corner `u` and upper right corner `v`. Then the boundary integrals of `f` over the
two rectangles are equal. -/
theorem ContinuousOn.wedgeIntegral_add_wedgeIntegral_eq_of_differentiableOn_sdiff {z w u v : ℂ}
    (hf : ContinuousOn f (Rectangle z w))
    (hd : DifferentiableOn ℂ f (interior (Rectangle z w) \ Rectangle u v))
    (hzu : z.re ≤ u.re) (huv : u.re ≤ v.re) (hvw : v.re ≤ w.re)
    (hzu' : z.im ≤ u.im) (huv' : u.im ≤ v.im) (hvw' : v.im ≤ w.im) :
    wedgeIntegral z w f + wedgeIntegral w z f = wedgeIntegral u v f + wedgeIntegral v u f := by
  obtain ⟨x₀, y₀⟩ := z
  obtain ⟨x₁, y₁⟩ := w
  obtain ⟨a, α⟩ := u
  obtain ⟨b, β⟩ := v
  dsimp only at hzu huv hvw hzu' huv' hvw'
  -- Rectangles inside the large one, and those whose interior misses the small one.
  have hsub {p q r s : ℝ} (hp : x₀ ≤ p) (hpq : p ≤ q) (hq : q ≤ x₁) (hr : y₀ ≤ r) (hrs : r ≤ s)
      (hs : s ≤ y₁) : Rectangle ⟨p, r⟩ ⟨q, s⟩ ⊆ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ :=
    rectangle_subset_rectangle
      ⟨Icc_subset_uIcc ⟨hp, hpq.trans hq⟩, Icc_subset_uIcc ⟨hr, hrs.trans hs⟩⟩
      ⟨Icc_subset_uIcc ⟨hp.trans hpq, hq⟩, Icc_subset_uIcc ⟨hr.trans hrs, hs⟩⟩
  have hzero {p q r s : ℝ} (hp : x₀ ≤ p) (hpq : p ≤ q) (hq : q ≤ x₁) (hr : y₀ ≤ r) (hrs : r ≤ s)
      (hs : s ≤ y₁) (hout : q ≤ a ∨ b ≤ p ∨ s ≤ α ∨ β ≤ r) :
      wedgeIntegral ⟨p, r⟩ ⟨q, s⟩ f + wedgeIntegral ⟨q, s⟩ ⟨p, r⟩ f = 0 := by
    have hpqrs := hsub hp hpq hq hr hrs hs
    refine (hf.mono hpqrs).wedgeIntegral_add_wedgeIntegral_eq_zero
      (hd.mono fun t ht ↦ ⟨interior_mono hpqrs ht, fun hmem ↦ ?_⟩)
    rw [mem_rectangle_iff huv huv'] at hmem
    rw [interior_rectangle hpq hrs] at ht
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := ht
    obtain ⟨⟨h₅, h₆⟩, h₇, h₈⟩ := hmem
    dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rcases hout with h | h | h | h <;> linarith
  have hax : a ≤ x₁ := huv.trans hvw
  have hαy : α ≤ y₁ := huv'.trans hvw'
  have hy : y₀ ≤ y₁ := hzu'.trans hαy
  -- Cut off the left, right, bottom and top strips in turn.
  rw [hf.wedgeIntegral_add_wedgeIntegral_eq_add_re (Icc_subset_uIcc ⟨hzu, hax⟩),
    hzero le_rfl hzu hax le_rfl hy le_rfl (.inl le_rfl), zero_add,
    (hf.mono (hsub hzu hax le_rfl le_rfl hy le_rfl)).wedgeIntegral_add_wedgeIntegral_eq_add_re
      (Icc_subset_uIcc ⟨huv, hvw⟩),
    hzero (hzu.trans huv) hvw le_rfl le_rfl hy le_rfl (.inr (.inl le_rfl)), add_zero,
    (hf.mono (hsub hzu huv hvw le_rfl hy le_rfl)).wedgeIntegral_add_wedgeIntegral_eq_add_im
      (Icc_subset_uIcc ⟨hzu', hαy⟩),
    hzero hzu huv hvw le_rfl hzu' hαy (.inr (.inr (.inl le_rfl))), zero_add,
    (hf.mono (hsub hzu huv hvw hzu' hαy le_rfl)).wedgeIntegral_add_wedgeIntegral_eq_add_im
      (Icc_subset_uIcc ⟨huv', hvw'⟩),
    hzero hzu huv hvw (hzu'.trans huv') hvw' le_rfl (.inr (.inr (.inr le_rfl))), add_zero]

-- This proof adapts `Complex.IsConservativeOn.eventually_nhds_wedgeIntegral_sub_wedgeIntegral`
-- from `Mathlib.Analysis.Complex.HasPrimitives` from a ball to `A ×ℂ B`.
/-- On an axis-aligned product `A ×ℂ B` of order-connected real sets, wedge integrals of a
continuous conservative function are additive across arbitrary points of `A ×ℂ B`. -/
theorem Complex.IsConservativeOn.wedgeIntegral_sub_wedgeIntegral_eq_of_mem_reProdIm
    {A B : Set ℝ} (hf : IsConservativeOn f (A ×ℂ B)) (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hcont : ContinuousOn f (A ×ℂ B)) {b z w : ℂ} (hb : b ∈ A ×ℂ B) (hz : z ∈ A ×ℂ B)
    (hw : w ∈ A ×ℂ B) : wedgeIntegral b w f - wedgeIntegral b z f = wedgeIntegral z w f := by
  set I₁ := ∫ x in b.re..w.re, f (x + b.im * I); set I₂ := I • ∫ y in b.im..w.im, f (w.re + y * I)
  set I₃ := ∫ x in b.re..z.re, f (x + b.im * I); set I₄ := I • ∫ y in b.im..z.im, f (z.re + y * I)
  set I₅ := ∫ x in z.re..w.re, f (x + z.im * I); set I₆ := I • ∫ y in z.im..w.im, f (w.re + y * I)
  set I₇ := ∫ x in z.re..w.re, f (x + b.im * I); set I₈ := I • ∫ y in b.im..z.im, f (w.re + y * I)
  have hI₁ : I₁ = I₃ + I₇ := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable_horizontal hA hb.1 hz.1 hb.2)
    (hcont.intervalIntegrable_horizontal hA hz.1 hw.1 hb.2)).symm
  have hI₂ : I₂ = I₈ + I₆ := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable_vertical hB hw.1 hb.2 hz.2)
      (hcont.intervalIntegrable_vertical hB hw.1 hz.2 hw.2)]
  have hI₀ : I₇ - I₅ + I₈ - I₄ = 0 := by
    simpa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] using
      hf (z.re + b.im * I) (w.re + z.im * I) fun _ hp ↦
        ⟨hA.uIcc_subset hz.1 hw.1 (by simpa using hp.1),
          hB.uIcc_subset hb.2 hz.2 (by simpa using hp.2)⟩
  grind [wedgeIntegral]

/-- On an axis-aligned product `A ×ℂ B` of order-connected real sets, the wedge integral of a
continuous conservative function from any base point `b ∈ A ×ℂ B` is continuous on `A ×ℂ B`. -/
theorem Complex.IsConservativeOn.continuousOn_wedgeIntegral_of_mem_reProdIm
    {A B : Set ℝ} (hf : IsConservativeOn f (A ×ℂ B)) (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hcont : ContinuousOn f (A ×ℂ B)) {b : ℂ} (hb : b ∈ A ×ℂ B) :
    ContinuousOn (fun z ↦ wedgeIntegral b z f) (A ×ℂ B) := fun z hz ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hcont z hz).preimage_mem_nhdsWithin (ball_mem_nhds (f z) zero_lt_one))
  have hzero : Tendsto (fun w ↦ wedgeIntegral z w f) (𝓝[A ×ℂ B] z) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun w ↦ 2 * (‖f z‖ + 1) * ‖w - z‖) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hδ), self_mem_nhdsWithin] with w hwδ hw
      refine TauCeti.norm_wedgeIntegral_le_of_norm_le_const fun u hu ↦ ?_
      have huAB : u ∈ A ×ℂ B := ⟨hA.uIcc_subset hz.1 hw.1 hu.1, hB.uIcc_subset hz.2 hw.2 hu.2⟩
      have hudist : ‖f u - f z‖ < 1 := mem_ball_iff_norm.1 <|
        hball ⟨mem_ball.2 ((dist_le_of_mem_rectangle hu ⟨left_mem_uIcc, left_mem_uIcc⟩).trans_lt
          (dist_comm z w ▸ mem_ball.1 hwδ)), huAB⟩
      linarith [norm_sub_norm_le (f u) (f z)]
    · simpa using (((continuous_id.sub (continuous_const (y := z))).norm.const_mul
        (2 * (‖f z‖ + 1))).tendsto z).mono_left nhdsWithin_le_nhds
  simpa [ContinuousWithinAt] using (tendsto_const_nhds.add hzero).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (eq_add_of_sub_eq'
      (hf.wedgeIntegral_sub_wedgeIntegral_eq_of_mem_reProdIm hA hB hcont hb hz hw)).symm

/-- On an axis-aligned product `A ×ℂ B` of order-connected real sets, the wedge integral of a
continuous conservative function from any base point `b ∈ A ×ℂ B` has complex derivative `f z` at
every interior point `z` (`A ×ℂ B ∈ 𝓝 z`), even when `b` lies on the boundary of `A ×ℂ B`. -/
theorem Complex.IsConservativeOn.hasDerivAt_wedgeIntegral_of_mem_reProdIm [CompleteSpace E]
    {A B : Set ℝ} (hf : IsConservativeOn f (A ×ℂ B)) (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hcont : ContinuousOn f (A ×ℂ B)) {b z : ℂ} (hb : b ∈ A ×ℂ B) (hz : A ×ℂ B ∈ 𝓝 z) :
    HasDerivAt (fun w ↦ wedgeIntegral b w f) (f z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hz
  refine (((hf.mono hball).hasDerivAt_wedgeIntegral (hcont.mono hball)
    (mem_ball_self hr)).const_add (wedgeIntegral b z f)).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  have := hf.wedgeIntegral_sub_wedgeIntegral_eq_of_mem_reProdIm hA hB hcont hb
    (mem_of_mem_nhds hz) hw
  grind

end WedgeIntegral
