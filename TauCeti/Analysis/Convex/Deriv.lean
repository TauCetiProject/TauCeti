/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Derivatives and convexity on intervals

For real convex functions on a set `I`, inequalities between slopes on adjacent intervals imply
inequalities between their right derivatives at interior points. If the slopes interlace in
both directions, the difference of the functions is constant on the interior of `I`. These
results support uniqueness up to an additive constant when derivatives agree only on a dense set.
At an interior contact with a differentiable minorant, a concave function has the same
derivative as the minorant. A function concave on a right neighborhood has a finite right
derivative at its endpoint when a right-differentiable majorant touches it there.

A real function whose third derivative is positive on `(a, b)` and whose second derivative is
continuous on `[a, b]` and nonnegative at `a` is strictly convex on `[a, b]`, since its second
derivative increases from a nonnegative value.

A differentiable strictly convex function on `[l, u]`, positive at both ends and negative at some
interior point, has exactly two zeros in `(l, u)`, with negative derivative at the first and
positive derivative at the second.

## Main statements

* `ConvexOn.rightDeriv_le_rightDeriv_of_slope_le` compares right derivatives from
  adjacent-slope inequalities.
* `ConvexOn.sub_eq_sub_of_slope_le` proves constancy of the difference when the slopes
  interlace.
* `ConvexOn.add_rightDeriv_mul_sub_le`: the tangent line with the right derivative as slope lies
  below a convex function.
* `ConvexOn.continuousWithinAt_rightDeriv`: the right derivative of a function convex on a set
  is right-continuous at the interior points of the set.
* `ConcaveOn.le_add_rightDeriv_mul_sub`: the tangent line with the right derivative as slope lies
  above a concave function.
* `ConvexOn.exists_mul_sub_le_max_zero`: a supporting line with nonnegative slope and
  nonpositive intercept to the positive part of a convex function `Φ` on `[0, ∞)` with
  `Φ 0 ≤ 0`.
* `ConcaveOn.exists_le_mul_add`: a supporting line with nonnegative slope and nonnegative
  intercept to a nonnegative concave function on `(0, ∞)`.
* `ConvexOn.isMaxOn_Icc_of_hasDerivAt`: if `f'` is convex on `[l, b]`, `f' a = 0` and `f a = f b`,
  where `l ≤ a < b`, then `f` is largest on `[l, b]` at `a`.
* `StrictConvexOn.exists_setOf_eq_zero_eq_pair`: the two zeros of a strictly convex function that
  is positive at the ends of an interval and negative inside.
* `Convex.convexOn_norm_sq_of_hasDerivWithinAt2_nonneg`: convexity of `‖f‖²` for a curve `f` in a
  real inner product space with `‖f'‖² + ⟪f, f''⟫ ≥ 0`.
* `ConcaveOn.hasDerivAt_of_isLocalMin_sub`: a differentiable lower support determines both
  one-sided derivatives at an interior point.
* `ConcaveOn.differentiableWithinAt_Ici_of_eventuallyLE`: a touching right-differentiable
  majorant ensures a finite right derivative where the concavity domain contains a right
  neighborhood.
* `TauCeti.strictConvexOn_Icc_of_deriv3_pos`: strict convexity on `[a, b]` from a positive third
  derivative and a nonnegative second derivative at `a`.
* `TauCeti.exists_convexOn_contDiff_deriv_mem_Icc`: a nonnegative convex `C¹` function with
  derivative in `[0, 1]`, vanishing at `0` with its derivative and positive on `(0, ∞)`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §24
  (one-sided derivatives of convex functions).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5 (the contact argument in `ConcaveOn.hasDerivAt_of_isLocalMin_sub`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace ConvexOn

variable {φ ψ : ℝ → ℝ} {I : Set ℝ}

/-- If no slope of `φ` on an interval `[x, y]` exceeds a slope of `ψ` on an adjacent interval
`[y, z]` in `I`, then the right derivative of `φ` at an interior point `x` of `I` is at most that
of `ψ`. -/
theorem rightDeriv_le_rightDeriv_of_slope_le (hφ : ConvexOn ℝ I φ) (hψ : ConvexOn ℝ I ψ)
    {x : ℝ} (hx : x ∈ interior I)
    (h : ∀ y z, z ∈ I → x < y → y < z → slope φ x y ≤ slope ψ y z) :
    derivWithin φ (Ioi x) x ≤ derivWithin ψ (Ioi x) x := by
  have hφd := hφ.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have hψd := hψ.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hφd hψd
  -- The right derivative of `φ` at `x` is at most every slope of `ψ` starting at `x`.
  refine ge_of_tendsto hψd ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx),
    self_mem_nhdsWithin] with z hz (hxz : x < z)
  have hψx : ContinuousAt ψ x :=
    hψ.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hcont : Tendsto (fun y => slope ψ y z) (𝓝[>] x) (𝓝 (slope ψ x z)) := by
    simp only [slope_def_field]
    exact ((continuousAt_const.sub hψx).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.2 hxz.ne')).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hφd hcont ?_
  filter_upwards [Ioo_mem_nhdsGT hxz] with y hy
  exact h y z hz hy.1 hy.2

/-- Two convex functions on a set `I` whose slopes on adjacent intervals in `I` interlace in both
directions differ by a constant on the interior of `I`. -/
theorem sub_eq_sub_of_slope_le (hφ : ConvexOn ℝ I φ) (hψ : ConvexOn ℝ I ψ)
    (h₁ : ∀ a b c, a ∈ I → c ∈ I → a < b → b < c → slope φ a b ≤ slope ψ b c)
    (h₂ : ∀ a b c, a ∈ I → c ∈ I → a < b → b < c → slope ψ a b ≤ slope φ b c)
    {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior I) : φ t - ψ t = φ s - ψ s := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hsub : Icc s t ⊆ interior I := hφ.1.interior.ordConnected.out hs ht
  refine constant_of_has_deriv_right_zero
    ((hφ.continuousOn_interior.sub hψ.continuousOn_interior).mono hsub) (fun x hx => ?_) t
    ⟨hst, le_rfl⟩
  have hx := hsub (Ico_subset_Icc_self hx)
  have hd := (hφ.hasDerivWithinAt_rightDeriv_of_mem_interior hx).sub
    (hψ.hasDerivWithinAt_rightDeriv_of_mem_interior hx)
  have hxI := interior_subset hx
  rw [le_antisymm (hφ.rightDeriv_le_rightDeriv_of_slope_le hψ hx (h₁ x · · hxI))
    (hψ.rightDeriv_le_rightDeriv_of_slope_le hφ hx (h₂ x · · hxI)), sub_self] at hd
  exact hasDerivWithinAt_Ioi_iff_Ici.1 hd

/-- **The tangent line of a convex function.** At an interior point `x` of `I`, the line through
`(x, φ x)` whose slope is the right derivative of `φ` at `x` lies below `φ` on all of `I`. -/
theorem add_rightDeriv_mul_sub_le (hφ : ConvexOn ℝ I φ) {x y : ℝ} (hx : x ∈ interior I)
    (hy : y ∈ I) : φ x + derivWithin φ (Ioi x) x * (y - x) ≤ φ y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hφ.rightDeriv_le_slope_of_mem_interior hx hy hxy
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    linarith
  · simp
  · have hslope := hφ.slope_le_leftDeriv_of_mem_interior hy hx hyx
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hyx)] at hslope
    have hderiv := mul_le_mul_of_nonneg_right (hφ.leftDeriv_le_rightDeriv_of_mem_interior hx)
      (sub_pos.2 hyx).le
    linarith

/-- The right derivative of a function convex on `I` is right-continuous at the interior points
of `I`. -/
theorem continuousWithinAt_rightDeriv (hφ : ConvexOn ℝ I φ) {x : ℝ} (hx : x ∈ interior I) :
    ContinuousWithinAt (fun y ↦ derivWithin φ (Ioi y) y) (Ici x) x := by
  have hI : ∀ᶠ z in 𝓝[>] x, z ∈ interior I :=
    mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)
  refine continuousWithinAt_Ioi_iff_Ici.1 (tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩)
  · filter_upwards [hI, self_mem_nhdsWithin] with z hz (hxz : x < z)
    exact hl.trans_le (hφ.monotoneOn_rightDeriv hx hz hxz.le)
  -- Some slope `slope φ x y` with `x < y` is less than `u`, and so is `slope φ z y` for `z` close
  -- to `x`. It bounds the right derivative at `z`.
  have hd := hφ.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd
  obtain ⟨y, hyu, hyI, hxy⟩ :=
    ((hd.eventually_lt_const hu).and (hI.and self_mem_nhdsWithin)).exists
  have hcont : ContinuousAt (fun z ↦ slope φ z y) x := by
    simp only [slope_def_field]
    exact (continuousAt_const.sub (hφ.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hx))).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.2 (ne_of_gt hxy))
  filter_upwards [hI, (hcont.eventually_lt_const hyu).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT hxy] with z hz hzu hzy
  exact (hφ.rightDeriv_le_slope_of_mem_interior hz (interior_subset hyI) hzy.2).trans_lt hzu

/-- **A supporting line to the positive part.** If `Φ` is convex on `[0, ∞)` with `Φ 0 ≤ 0`, then
at every `c > 0` the positive part `max (Φ ·) 0` has a supporting line `s ↦ k * s - d` with slope
`k ≥ 0` and intercept `-d ≤ 0`: it lies below `max (Φ ·) 0` on `[0, ∞)` and touches it at `c`. -/
theorem exists_mul_sub_le_max_zero {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Ici 0) Φ) (hΦ0 : Φ 0 ≤ 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ k d : ℝ, 0 ≤ k ∧ 0 ≤ d ∧ (∀ s, 0 ≤ s → k * s ≤ max (Φ s) 0 + d) ∧
      max (Φ c) 0 + d = k * c := by
  set Ψ : ℝ → ℝ := fun s ↦ max (Φ s) 0
  have hΨ : ConvexOn ℝ (Ici 0) Ψ := hΦ.sup (convexOn_const 0 (convex_Ici 0))
  have hc' : c ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
  set k := derivWithin Ψ (Ioi c) c
  have htan (s : ℝ) (hs : 0 ≤ s) : Ψ c + k * (s - c) ≤ Ψ s := hΨ.add_rightDeriv_mul_sub_le hc' hs
  -- The tangent line passes below the origin, where `Ψ` vanishes, so its slope is nonnegative.
  have hd : 0 ≤ k * c - Ψ c := by linarith [htan 0 le_rfl, show Ψ 0 = 0 from max_eq_right hΦ0]
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left (by linarith [le_max_right (Φ c) 0]) hc
  exact ⟨k, k * c - Ψ c, hk, hd, fun s hs ↦ by linarith [htan s hs], by ring⟩

end ConvexOn

namespace ConcaveOn

/-- At an interior point where `w - f` has a local minimum, a concave function `w` inherits
the derivative of `f`. In particular this applies wherever a differentiable minorant touches
`w`, without any differentiability assumption on `w`. -/
theorem hasDerivAt_of_isLocalMin_sub {w f : ℝ → ℝ} {s : Set ℝ} {a D : ℝ}
    (hw : ConcaveOn ℝ s w) (ha : a ∈ interior s) (hmin : IsLocalMin (w - f) a)
    (hf : HasDerivAt f D a) : HasDerivAt w D a := by
  have hl := (hw.neg.hasDerivWithinAt_leftDeriv_of_mem_interior ha).neg
  have hr := (hw.neg.hasDerivWithinAt_rightDeriv_of_mem_interior ha).neg
  simp only [neg_neg] at hl hr
  -- Contact orders the one-sided derivatives in the opposite direction to concavity.
  have hleft := (hmin.isLocalMinOn _).hasDerivWithinAt_Iic_nonpos
    (hl.Iic_of_Iio.sub hf.hasDerivWithinAt)
  have hright := (hmin.isLocalMinOn _).hasDerivWithinAt_Ici_nonneg
    (hr.Ici_of_Ioi.sub hf.hasDerivWithinAt)
  have hord := hw.neg.leftDeriv_le_rightDeriv_of_mem_interior ha
  have hl' : HasDerivWithinAt w D (Iic a) a := hl.Iic_of_Iio.congr_deriv (by linarith)
  have hr' : HasDerivWithinAt w D (Ici a) a := hr.Ici_of_Ioi.congr_deriv (by linarith)
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl'.union hr'

/-- **The tangent line of a concave function.** At an interior point `x` of `I`, the line through
`(x, ψ x)` whose slope is the right derivative of `ψ` at `x` lies above `ψ` on all of `I`. -/
theorem le_add_rightDeriv_mul_sub {ψ : ℝ → ℝ} {I : Set ℝ} (hψ : ConcaveOn ℝ I ψ) {x y : ℝ}
    (hx : x ∈ interior I) (hy : y ∈ I) : ψ y ≤ ψ x + derivWithin ψ (Ioi x) x * (y - x) := by
  have h := hψ.neg.add_rightDeriv_mul_sub_le hx hy
  rw [derivWithin.neg] at h
  simp only [Pi.neg_apply] at h
  linarith

/-- **A supporting line to a nonnegative concave function.** If `ψ` is concave and nonnegative on
`(0, ∞)`, then at every `x > 0` it has a supporting line `r ↦ k * r + d` with slope `k ≥ 0` and
intercept `d ≥ 0`: it lies above `ψ` on `(0, ∞)` and touches it at `x`. -/
theorem exists_le_mul_add {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ r, 0 < r → 0 ≤ ψ r) {x : ℝ} (hx : 0 < x) :
    ∃ k d : ℝ, 0 ≤ k ∧ 0 ≤ d ∧ (∀ r, 0 < r → ψ r ≤ k * r + d) ∧ ψ x = k * x + d := by
  -- The tangent line of `ψ` at `x`, with the right derivative as slope.
  set k := derivWithin ψ (Ioi x) x
  have htan (r : ℝ) (hr : 0 < r) : ψ r ≤ k * r + (ψ x - k * x) := by
    linarith [hψ.le_add_rightDeriv_mul_sub (x := x) (by rwa [interior_Ioi]) (mem_Ioi.2 hr)]
  -- The slope is nonnegative since `ψ` is nondecreasing, and the intercept since `ψ ≥ 0`.
  have hk : 0 ≤ k := by
    have hmono := hψ.monotoneOn_Ioi_of_nonneg hψ₀ (mem_Ioi.2 hx)
      (mem_Ioi.2 (by positivity : 0 < 2 * x)) (by linarith)
    nlinarith [htan (2 * x) (by positivity)]
  have hd : 0 ≤ ψ x - k * x := by
    have hlim : Tendsto (fun r : ℝ ↦ -(k * r)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun r : ℝ ↦ -(k * r) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    linarith [htan r hr, hψ₀ r hr]
  exact ⟨k, ψ x - k * x, hk, hd, htan, by ring⟩

end ConcaveOn

/-- Let `f` be continuous on `[l, b]` with derivative `f'` on `(l, b)`, where `f'` is convex on
`[l, b]`. If `f' a = 0` and `f a = f b` for some `l ≤ a < b`, then `f` attains its maximum over
`[l, b]` at `a`. -/
theorem ConvexOn.isMaxOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {l a b : ℝ}
    (hf' : ConvexOn ℝ (Icc l b) f') (hf : ContinuousOn f (Icc l b))
    (hd : ∀ x ∈ Ioo l b, HasDerivAt f (f' x) x) (hla : l ≤ a) (hab : a < b) (ha : f' a = 0)
    (hfab : f a = f b) : IsMaxOn f (Icc l b) a := by
  -- By Rolle's theorem `f'` has a second zero `c`, so by convexity `f'` is nonnegative on `[l, a]`,
  -- nonpositive on `[a, c]` and nonnegative on `[c, b]`.
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab (hf.mono (Icc_subset_Icc_left hla)) hfab
    fun x hx ↦ hd x ⟨hla.trans_lt hx.1, hx.2⟩
  have haI : a ∈ Icc l b := ⟨hla, hab.le⟩
  have hcI : c ∈ Icc l b := ⟨hla.trans hc.1.le, hc.2.le⟩
  have hd' {u v : ℝ} (hu : l ≤ u) (hv : v ≤ b) :
      ∀ x ∈ interior (Icc u v), HasDerivWithinAt f (f' x) (interior (Icc u v)) x := by
    rw [interior_Icc]
    exact fun x hx ↦ (hd x (Ioo_subset_Ioo hu hv hx)).hasDerivWithinAt
  intro x hx
  rcases le_total x a with hxa | hax
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l a)
      (hf.mono (Icc_subset_Icc_right hab.le)) (hd' le_rfl hab.le) (fun y hy ↦ ?_)
      ⟨hx.1, hxa⟩ ⟨hla, le_rfl⟩ hxa
    have hy := interior_subset hy
    exact ha.ge.trans (hf'.le_left_of_right_le'' ⟨hy.1, hy.2.trans hab.le⟩ hcI hy.2 hc.1
      (hc0.trans ha.symm).le)
  rcases le_total x c with hxc | hcx
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a c)
      (hf.mono (Icc_subset_Icc hla hc.2.le)) (hd' hla hc.2.le) (fun y hy ↦ ?_)
      ⟨le_rfl, hc.1.le⟩ ⟨hax, hxc⟩ hax
    simpa only [ha, hc0, max_self] using hf'.le_max_of_mem_Icc haI hcI (interior_subset hy)
  · refine (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c b)
      (hf.mono (Icc_subset_Icc_left hcI.1)) (hd' hcI.1 le_rfl) (fun y hy ↦ ?_)
      ⟨hcx, hx.2⟩ ⟨hc.2.le, le_rfl⟩ hx.2).trans hfab.ge
    have hy := interior_subset hy
    exact hc0.ge.trans (hf'.le_right_of_left_le'' haI ⟨hcI.1.trans hy.1, hy.2⟩ hc.1 hy.1
      (ha.trans hc0.symm).le)

/-- A strictly convex function, differentiable on `[l, u]`, positive at `l` and `u` and negative
at `x ∈ (l, u)`, has exactly two zeros `p < x < q` in `(l, u)`. It is negative between them, with
negative derivative at `p` and positive derivative at `q`. -/
theorem StrictConvexOn.exists_setOf_eq_zero_eq_pair {φ : ℝ → ℝ} {l u x : ℝ}
    (hφ : StrictConvexOn ℝ (Icc l u) φ) (hd : ∀ y ∈ Icc l u, DifferentiableAt ℝ φ y)
    (hl : 0 < φ l) (hu : 0 < φ u) (hx : x ∈ Ioo l u) (hφx : φ x < 0) :
    ∃ p ∈ Ioo l x, ∃ q ∈ Ioo x u, {y ∈ Ioo l u | φ y = 0} = {p, q} ∧ φ p = 0 ∧ φ q = 0 ∧
      (∀ y ∈ Ioo p q, φ y < 0) ∧ deriv φ p < 0 ∧ 0 < deriv φ q := by
  have hc : ContinuousOn φ (Icc l u) := fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  -- A zero on each side of `x`, by the intermediate value theorem.
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Ioo' hx.1.le
    (hc.mono (Icc_subset_Icc_right hx.2.le)) ⟨hφx, hl⟩
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Ioo hx.2.le
    (hc.mono (Icc_subset_Icc_left hx.1.le)) ⟨hφx, hu⟩
  have hpI : p ∈ Icc l u := ⟨hp.1.le, hp.2.le.trans hx.2.le⟩
  have hqI : q ∈ Icc l u := ⟨hx.1.le.trans hq.1.le, hq.2.le⟩
  have hpq : p < q := hp.2.trans hq.1
  refine ⟨p, hp, q, hq, ?_, hp0, hq0, fun y hy ↦ ?_, ?_, ?_⟩
  · ext y
    simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy, hy0⟩ ↦
      hφ.eq_or_eq_of_apply_eq hpI hqI (Ioo_subset_Icc_self hy) hpq hp0 hq0 hy0, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨⟨hp.1, hp.2.trans hx.2⟩, hp0⟩, ⟨⟨hx.1.trans hq.1, hq.2⟩, hq0⟩]
  · -- By strict convexity `φ` lies below the chord from `p` to `q`, which is zero.
    have h := hφ.lt_on_openSegment hpI hqI hpq.ne (by rwa [openSegment_eq_Ioo hpq])
    rwa [hp0, hq0, max_self] at h
  · have h := hφ.lt_slope_of_hasDerivAt hpI hqI hpq (hd p hpI).hasDerivAt
    rwa [slope_def_field, hp0, hq0, sub_self, zero_div] at h
  · have h := hφ.slope_lt_of_hasDerivAt hpI hqI hpq (hd q hqI).hasDerivAt
    rwa [slope_def_field, hp0, hq0, sub_self, zero_div] at h

/-- **Convexity of the squared norm of a curve.** Let `f` be a curve in a real inner product space,
continuous on a convex set `D` of parameters and twice differentiable in its interior. If
`‖f'‖² + ⟪f, f''⟫ ≥ 0` there, for instance if `f'' = q • f` with `q ≥ 0`, then `‖f‖²` is convex
on `D`. -/
theorem Convex.convexOn_norm_sq_of_hasDerivWithinAt2_nonneg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → F}
    (hf : ContinuousOn f D)
    (hf' : ∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x)
    (hf'' : ∀ x ∈ interior D, HasDerivWithinAt f' (f'' x) (interior D) x)
    (h : ∀ x ∈ interior D, 0 ≤ ‖f' x‖ ^ 2 + ⟪f x, f'' x⟫_ℝ) :
    ConvexOn ℝ D fun x ↦ ‖f x‖ ^ 2 := by
  refine convexOn_of_hasDerivWithinAt2_nonneg hD (hf.norm.pow 2)
    (fun x hx ↦ (hf' x hx).norm_sq)
    (fun x hx ↦ ((hf' x hx).inner ℝ (hf'' x hx)).const_mul 2) fun x hx ↦ ?_
  rw [real_inner_self_eq_norm_sq]
  linarith [h x hx]

namespace TauCeti

/-- A function whose second derivative is continuous on `[a, b]` and nonnegative at `a`, and whose
third derivative is positive on `(a, b)`, is strictly convex on `[a, b]`. -/
theorem strictConvexOn_Icc_of_deriv3_pos {g : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (h2 : 0 ≤ deriv^[2] g a) (hc2 : ContinuousOn (deriv^[2] g) (Icc a b))
    (h3 : ∀ x ∈ Ioo a b, 0 < deriv^[3] g x) : StrictConvexOn ℝ (Icc a b) g := by
  have hmono : StrictMonoOn (deriv^[2] g) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc2 fun y hy => ?_
    rw [interior_Icc] at hy
    rw [← Function.iterate_succ_apply' deriv]
    exact h3 y hy
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) hc fun y hy => ?_
  rw [interior_Icc] at hy
  exact h2.trans_lt (hmono (left_mem_Icc.2 (hy.1.trans hy.2).le) (Ioo_subset_Icc_self hy) hy.1)

/-- There is a nonnegative convex function of class `C¹` which is positive on `(0, ∞)`, vanishes at
`0` together with its derivative, and has its derivative in `[0, 1]`. -/
theorem exists_convexOn_contDiff_deriv_mem_Icc :
    ∃ f : ℝ → ℝ, ConvexOn ℝ univ f ∧ ContDiff ℝ 1 f ∧ (∀ x, deriv f x ∈ Icc 0 1) ∧
      f 0 = 0 ∧ deriv f 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, 0 < x → 0 < f x := by
  obtain ⟨f, hf, hf_deriv, hf_zero, hf_pow⟩ :=
    exists_contDiff_deriv_eq_rpow 2 one_lt_two (K := 1 / 2) (by norm_num)
  have hderiv : deriv f = fun x ↦ 2 * min (max x 0) (1 / 2) := funext fun x ↦ by
    rw [(hf_deriv x).deriv, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hpos (x : ℝ) (hx : 0 < x) : 0 < f x :=
    (Real.rpow_pos_of_pos (lt_min (lt_max_of_lt_left hx) (by norm_num)) 2).trans_le (hf_pow x)
  refine ⟨f, Monotone.convexOn_univ_of_deriv (fun x ↦ (hf_deriv x).differentiableAt) ?_, hf,
    fun x ↦ ?_, hf_zero 0 le_rfl, by simp [hderiv], fun x ↦ ?_, hpos⟩
  · rw [hderiv]
    intro x y hxy
    dsimp only
    gcongr
  · rw [hderiv]
    constructor
    · positivity
    · linarith [min_le_right (max x 0) (1 / 2)]
  · rcases le_or_gt x 0 with hx | hx
    · exact (hf_zero x hx).ge
    · exact (hpos x hx).le

end TauCeti

/-- A function concave on a right neighborhood of `a` has a finite right derivative at `a` if
it is bounded above near `a` by a right-differentiable function with the same value. -/
theorem ConcaveOn.differentiableWithinAt_Ici_of_eventuallyLE {f g : ℝ → ℝ} {a D : ℝ}
    {s : Set ℝ} (hf : ConcaveOn ℝ s f) (hs : s ∈ 𝓝[≥] a)
    (hg : HasDerivWithinAt g D (Ici a) a)
    (hval : f a = g a) (hle : f ≤ᶠ[𝓝[>] a] g) : DifferentiableWithinAt ℝ f (Ici a) a := by
  have hb : ∀ᶠ x in 𝓝[>] a, x ∈ s ∧ slope f a x ≤ D + 1 := by
    filter_upwards [nhdsWithin_mono _ Ioi_subset_Ici_self hs,
      (hasDerivWithinAt_Ioi_iff_Ici.2 hg).eventually_slope_lt_of_eventually_le
        hval hle (lt_add_one D)] with x hx hbound
    exact ⟨hx, hbound.le⟩
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
  have hm : AntitoneOn (slope f a) (Ioo a b) :=
    (hf.antitoneOn_slope_gt (mem_of_mem_nhdsWithin self_mem_Ici hs)).mono
      fun x hx ↦ ⟨(hb hx).1, hx.1⟩
  have hd : HasDerivWithinAt f (sSup (slope f a '' Ioo a b)) (Ioi a) a := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    exact hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hab)
      ⟨D + 1, by rintro _ ⟨x, hx, rfl⟩; exact (hb hx).2⟩
  exact (hasDerivWithinAt_Ioi_iff_Ici.1 hd).differentiableWithinAt
