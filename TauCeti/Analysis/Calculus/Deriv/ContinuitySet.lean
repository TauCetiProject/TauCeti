/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.Analysis.Calculus.Deriv.AffineExtension
import TauCeti.Analysis.Calculus.Deriv.BaireOne
import TauCeti.Topology.Algebra.Group.Pointwise

/-!
# Sets of continuity points of derivatives

A set of real numbers is the set of points of continuity of the derivative of a differentiable
function `ℝ → ℝ` if and only if it is a dense `Gδ` set. The same holds on a compact interval
`[a, b]`, with derivatives, continuity and density relative to `[a, b]`.

## Main results

* `IsGδ.exists_setOf_continuousAt_deriv_eq`: every dense `Gδ` set `s ⊆ ℝ` is the set of
  continuity points of a bounded derivative, which moreover is discontinuous from the right and
  from the left at every point outside `s`.
* `TauCeti.exists_setOf_continuousAt_deriv_eq_iff`: the characterization on `ℝ`.
* `TauCeti.exists_deriv_continuity_set_iff`: the characterization on `[a, b]`.

## Method

Necessity is Baire's continuity theorem for derivatives,
`Differentiable.setOf_continuousAt_deriv_mem_residual`. For sufficiency, the complement of `s` is
a union of closed sets `Fₙ` with empty interior. For a closed set `F`, let `1 / r(x)` be half the
harmonic mean of the distances from `x` to the parts of `F` on its left and on its right (the
distance itself when one part is empty). The function `sin r / r ^ 2`, extended by `0` to `F`, is
bounded by the squared distance to each point of `F`, and has a derivative bounded by `3` that is
continuous off `F`. When `F` has empty interior, the derivative oscillates by at least `1 / 2`
on each side of each point of `F`. Let `gₙ` be this function for `F = Fₙ`. The series
`∑ₙ 16⁻ⁿ (gₙ(x) - gₙ(0))` has the required derivative; subtracting the values at `0` makes it
converge, since the `gₙ(0)` may be unbounded in `n`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter III, Theorems 2.1, p. 46, and 2.2, p. 47.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

namespace TauCeti

section Gap

variable {F : Set ℝ} {c x y z : ℝ}

/-- The reciprocal of the distance from `x` to the part of `F` in `(-∞, x]`; it is `0` when that
part is empty and when `x ∈ F`. -/
private noncomputable def leftRecip (F : Set ℝ) (x : ℝ) : ℝ := (infDist x (F ∩ Iic x))⁻¹

/-- The reciprocal of the distance from `x` to the part of `F` in `[x, ∞)`, written as a left
reciprocal of the reflected set. -/
private noncomputable def rightRecip (F : Set ℝ) (x : ℝ) : ℝ := leftRecip (-F) (-x)

private theorem leftRecip_nonneg : 0 ≤ leftRecip F x := inv_nonneg.2 infDist_nonneg

private theorem rightRecip_nonneg : 0 ≤ rightRecip F x := leftRecip_nonneg

private theorem leftRecip_of_mem (hx : x ∈ F) : leftRecip F x = 0 := by
  rw [leftRecip, infDist_zero_of_mem (mem_inter hx self_mem_Iic), inv_zero]

private theorem rightRecip_of_mem (hx : x ∈ F) : rightRecip F x = 0 :=
  leftRecip_of_mem (by simpa using hx)

private theorem leftRecip_of_forall_lt (h : ∀ z ∈ F, x < z) : leftRecip F x = 0 := by
  have : F ∩ Iic x = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦ (h z hz.1).not_ge hz.2
  rw [leftRecip, this, infDist_empty, inv_zero]

private theorem leftRecip_eq (hc : c ∈ F) (hcx : c ≤ x) (h : ∀ z ∈ F, z ≤ x → z ≤ c) :
    leftRecip F x = (x - c)⁻¹ := by
  have hd (z : ℝ) (hz : z ≤ x) : dist x z = x - z := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hz)]
  rw [leftRecip]
  congr 1
  refine le_antisymm ((infDist_le_dist_of_mem (mem_inter hc hcx)).trans_eq (hd c hcx))
    ((le_infDist (s := F ∩ Iic x) ⟨c, hc, hcx⟩).2 fun z hz ↦ ?_)
  rw [hd z hz.2]
  exact sub_le_sub_left (h z hz.1 hz.2) x

/-- Off `F`, either `F` has no point on the left of `x`, or it has a last one. -/
private theorem exists_last (hF : IsClosed F) (hx : x ∉ F) :
    (∀ z ∈ F, x < z) ∨ ∃ c ∈ F, c < x ∧ ∀ z ∈ F, z ≤ x → z ≤ c := by
  rcases (F ∩ Iic x).eq_empty_or_nonempty with h | h
  · exact .inl fun z hz ↦ lt_of_not_ge fun hzx ↦ h.subset ⟨hz, hzx⟩
  · have hc := (hF.inter isClosed_Iic).isGreatest_csSup h (bddAbove_Iic.mono inter_subset_right)
    exact .inr ⟨_, hc.1.1, hc.1.2.lt_of_ne fun h ↦ hx (h ▸ hc.1.1), fun z hz hzx ↦ hc.2 ⟨hz, hzx⟩⟩

private theorem hasDerivAt_leftRecip (hF : IsClosed F) (hx : x ∉ F) :
    HasDerivAt (leftRecip F) (-leftRecip F x ^ 2) x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hx
  have hnear {y z : ℝ} (hy : y ∈ ball x δ) (hz : z ∈ F) (hzy : z ≤ y) : z ≤ x := by
    by_contra! hxz
    refine hball ?_ hz
    rw [Real.ball_eq_Ioo] at hy ⊢
    exact ⟨by linarith, hzy.trans_lt hy.2⟩
  rcases exists_last hF hx with h | ⟨c, hc, hcx, hlast⟩
  · rw [leftRecip_of_forall_lt h, zero_pow two_ne_zero, neg_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x hδ] with y hy
    exact leftRecip_of_forall_lt fun z hz ↦ lt_of_not_ge fun hzy ↦
      (h z hz).not_ge (hnear hy hz hzy)
  · rw [leftRecip_eq hc hcx.le hlast, inv_pow]
    have hd := ((hasDerivAt_id' x).sub_const c).fun_inv (sub_ne_zero.2 hcx.ne')
    rw [neg_div, one_div] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x hδ, Ioi_mem_nhds hcx] with y hy hcy
    exact leftRecip_eq hc (le_of_lt hcy) fun z hz hzy ↦ hlast z hz (hnear hy hz hzy)

private theorem hasDerivAt_rightRecip (hF : IsClosed F) (hx : x ∉ F) :
    HasDerivAt (rightRecip F) (rightRecip F x ^ 2) x := by
  have hfun : rightRecip F = fun y ↦ leftRecip (-F) (0 - y) := funext fun y ↦ by
    rw [rightRecip, zero_sub]
  rw [hfun, ← neg_neg (leftRecip (-F) (0 - x) ^ 2)]
  exact (hasDerivAt_leftRecip hF.neg (by simpa using hx)).comp_const_sub 0 x

/-- Each point `z` of `F` bounds the reciprocal distance from `x ∉ F` to the left part from below;
for `z > x` the bound is negative. -/
private theorem inv_sub_le_leftRecip (hF : IsClosed F) (hx : x ∉ F) (hz : z ∈ F) :
    (x - z)⁻¹ ≤ leftRecip F x := by
  rcases lt_or_ge x z with hxz | hzx
  · exact (inv_nonpos.2 (sub_nonpos.2 hxz.le)).trans leftRecip_nonneg
  rcases exists_last hF hx with h | ⟨c, hc, hcx, hlast⟩
  · exact absurd (h z hz) hzx.not_gt
  · rw [leftRecip_eq hc hcx.le hlast]
    exact inv_anti₀ (sub_pos.2 hcx) (sub_le_sub_left (hlast z hz hzx) x)

/-- Along an interval free of points of `F` the reciprocal distance to the right part is at most
its value at the right end. -/
private theorem rightRecip_le (hF : IsClosed F) (hyx : y ≤ x) (h : ∀ z ∈ F, y ≤ z → x < z) :
    rightRecip F y ≤ rightRecip F x := by
  have hx : -x ∉ -F := fun hx ↦ (h x (by simpa using hx) hyx).false
  rcases exists_last hF.neg hx with h' | ⟨c, hc, hcx, hlast⟩
  · rw [rightRecip, leftRecip_of_forall_lt fun z hz ↦ ?_]
    · exact rightRecip_nonneg
    · have h1 := h' z hz
      by_contra! hzy
      linarith [h (-z) hz (by linarith)]
  · rw [rightRecip, rightRecip, leftRecip_eq hc hcx.le hlast,
      leftRecip_eq hc (hcx.le.trans (neg_le_neg hyx)) fun z hz hzy ↦
        hlast z hz (by linarith [h (-z) hz (by linarith)])]
    exact inv_anti₀ (by linarith) (by linarith)

/-- The phase: the sum of the two reciprocal distances. -/
private noncomputable def phase (F : Set ℝ) (x : ℝ) : ℝ := leftRecip F x + rightRecip F x

/-- The oscillating function attached to a closed set. -/
private noncomputable def osc (F : Set ℝ) (x : ℝ) : ℝ := Real.sin (phase F x) / phase F x ^ 2

/-- The derivative of `osc F`. -/
private noncomputable def oscDeriv (F : Set ℝ) (x : ℝ) : ℝ :=
  (rightRecip F x - leftRecip F x) / phase F x *
    (Real.cos (phase F x) - 2 * (Real.sin (phase F x) / phase F x))

private theorem phase_nonneg : 0 ≤ phase F x := add_nonneg leftRecip_nonneg rightRecip_nonneg

private theorem phase_of_mem (hx : x ∈ F) : phase F x = 0 := by
  rw [phase, leftRecip_of_mem hx, rightRecip_of_mem hx, add_zero]

private theorem rightRecip_neg : rightRecip (-F) (-x) = leftRecip F x := by
  rw [rightRecip, neg_neg, neg_neg]

private theorem oscDeriv_neg : oscDeriv (-F) (-x) = -oscDeriv F x := by
  have h : phase (-F) (-x) = phase F x := by
    rw [phase, phase, rightRecip_neg, add_comm, rightRecip]
  rw [oscDeriv, oscDeriv, h, rightRecip_neg, ← rightRecip, ← neg_sub, neg_div, neg_mul]

private theorem inv_abs_sub_le_phase (hF : IsClosed F) (hx : x ∉ F) (hz : z ∈ F) :
    |x - z|⁻¹ ≤ phase F x := by
  rcases le_total z x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (inv_sub_le_leftRecip hF hx hz).trans (le_add_of_nonneg_right rightRecip_nonneg)
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have := inv_sub_le_leftRecip hF.neg (x := -x) (z := -z) (by simpa using hx)
      (by simpa using hz)
    rw [neg_sub_neg, ← neg_sub x z] at this
    exact this.trans (le_add_of_nonneg_left leftRecip_nonneg)

private theorem phase_pos (hF : IsClosed F) (hx : x ∉ F) (hne : F.Nonempty) : 0 < phase F x := by
  obtain ⟨z, hz⟩ := hne
  have : x - z ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ hz)
  exact (by positivity : 0 < |x - z|⁻¹).trans_le (inv_abs_sub_le_phase hF hx hz)

private theorem abs_oscDeriv_le : |oscDeriv F x| ≤ 3 := by
  have h1 : |(rightRecip F x - leftRecip F x) / phase F x| ≤ 1 := by
    rw [abs_div, abs_of_nonneg phase_nonneg]
    refine div_le_one_of_le₀ ?_ phase_nonneg
    rw [phase, abs_le]
    constructor <;>
      linarith [leftRecip_nonneg (F := F) (x := x), rightRecip_nonneg (F := F) (x := x)]
  have h2 : |Real.sin (phase F x) / phase F x| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ Real.abs_sin_le_abs (abs_nonneg _)
  have h3 : |Real.cos (phase F x) - 2 * (Real.sin (phase F x) / phase F x)| ≤ 3 := by
    have hc := abs_le.1 (Real.abs_cos_le_one (phase F x))
    have hs := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith
  calc |oscDeriv F x| ≤ 1 * 3 := by
        rw [oscDeriv, abs_mul]
        exact mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
    _ = 3 := one_mul 3

private theorem abs_osc_le (hF : IsClosed F) (hz : z ∈ F) : |osc F x| ≤ |x - z| ^ 2 := by
  by_cases hx : x ∈ F
  · rw [osc, phase_of_mem hx, Real.sin_zero, zero_div, abs_zero]
    positivity
  have h0 : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 fun h ↦ hx (h ▸ hz))
  have hp := phase_pos hF hx ⟨z, hz⟩
  rw [osc, abs_div, abs_of_nonneg (sq_nonneg (phase F x))]
  calc |Real.sin (phase F x)| / phase F x ^ 2 ≤ 1 / phase F x ^ 2 := by
        gcongr
        exact Real.abs_sin_le_one _
    _ = (phase F x)⁻¹ ^ 2 := by rw [one_div, inv_pow]
    _ ≤ |x - z| ^ 2 := by
        gcongr
        exact inv_le_of_inv_le₀ h0 (inv_abs_sub_le_phase hF hx hz)

private theorem hasDerivAt_osc (hF : IsClosed F) (x : ℝ) :
    HasDerivAt (osc F) (oscDeriv F x) x := by
  by_cases hx : x ∈ F
  · rw [oscDeriv, phase_of_mem hx, div_zero, zero_mul]
    have hO : osc F =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 :=
      .of_norm_le fun y ↦ by simpa only [Real.norm_eq_abs] using abs_osc_le hF hx
    simpa using (hO.hasFDerivAt one_lt_two).hasDerivAt
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h0 : phase ∅ = fun _ ↦ 0 := by
      ext y
      simp [phase, leftRecip, rightRecip]
    have h1 : osc ∅ = fun _ ↦ 0 := by
      ext y
      simp [osc, h0]
    rw [oscDeriv, h0, h1, div_zero, zero_mul]
    exact hasDerivAt_const x 0
  have hp := (phase_pos hF hx hne).ne'
  have hd : HasDerivAt (phase F) (-leftRecip F x ^ 2 + rightRecip F x ^ 2) x :=
    (hasDerivAt_leftRecip hF hx).add (hasDerivAt_rightRecip hF hx)
  have hfac : -leftRecip F x ^ 2 + rightRecip F x ^ 2 =
      (rightRecip F x - leftRecip F x) * phase F x := by
    rw [phase]
    ring
  rw [hfac] at hd
  refine (hd.sin.fun_div (hd.fun_pow 2) (pow_ne_zero 2 hp)).congr_deriv ?_
  rw [oscDeriv]
  field_simp
  ring

private theorem continuousAt_oscDeriv (hF : IsClosed F) (hx : x ∉ F) :
    ContinuousAt (oscDeriv F) x := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h0 : oscDeriv ∅ = fun _ ↦ 0 := by
      ext y
      simp [oscDeriv, phase, leftRecip, rightRecip]
    rw [h0]
    exact continuousAt_const
  have hp := (phase_pos hF hx hne).ne'
  have hl := (hasDerivAt_leftRecip hF hx).continuousAt
  have hr := (hasDerivAt_rightRecip hF hx).continuousAt
  have hph : ContinuousAt (phase F) x := hl.add hr
  have hcos := Real.continuous_cos.continuousAt.comp hph
  have hsin := Real.continuous_sin.continuousAt.comp hph
  exact ((hr.sub hl).div hph hp).mul (hcos.sub ((hsin.div hph hp).const_mul 2))

/-- For points `z < x` with `z` in the closed set `F` and `x` outside it, `oscDeriv F` has absolute
value at least `1 / 2` somewhere in `(z, x]`. -/
private theorem exists_half_le_abs_oscDeriv (hF : IsClosed F) (hz : z ∈ F) (hx : x ∉ F)
    (hzx : z < x) : ∃ y ∈ Ioc z x, 1 / 2 ≤ |oscDeriv F y| := by
  -- the point is found in the gap `(c, x]` after the last point `c` of `F` before `x`
  obtain ⟨c, hc, hcx, hgap⟩ := (exists_last hF hx).resolve_left fun h ↦ (h z hz).not_gt hzx
  -- a multiple `2πk` of the period that exceeds the phase at `x`
  obtain ⟨k, hk⟩ := exists_nat_gt (phase F x + 4 * rightRecip F x)
  set T : ℝ := k * (2 * Real.pi)
  have hB := rightRecip_nonneg (F := F) (x := x)
  have hT : phase F x + 4 * rightRecip F x < T :=
    hk.trans_le (le_mul_of_one_le_right k.cast_nonneg (by linarith [Real.two_le_pi]))
  have hT0 : 0 < T := by linarith [phase_nonneg (F := F) (x := x)]
  -- near `c` the phase exceeds `T`
  set w : ℝ := c + min (x - c) T⁻¹
  have hcw : c < w := lt_add_of_pos_right c (lt_min (sub_pos.2 hcx) (inv_pos.2 hT0))
  have hwx : w ≤ x := by linarith [min_le_left (x - c) T⁻¹]
  have hleft {y : ℝ} (hy : y ∈ Icc w x) : leftRecip F y = (y - c)⁻¹ :=
    leftRecip_eq hc (hcw.trans_le hy.1).le fun z hz hzy ↦ hgap z hz (hzy.trans hy.2)
  have hnot {y : ℝ} (hy : y ∈ Icc w x) : y ∉ F := fun h ↦
    (hgap y h hy.2).not_gt (hcw.trans_le hy.1)
  have hTw : T ≤ phase F w := by
    refine le_trans ?_ (le_add_of_nonneg_right rightRecip_nonneg)
    rw [hleft ⟨le_rfl, hwx⟩]
    exact le_inv_of_le_inv₀ (sub_pos.2 hcw) (by linarith [min_le_right (x - c) T⁻¹])
  have hcont : ContinuousOn (phase F) (Icc w x) := fun y hy ↦
    ((hasDerivAt_leftRecip hF (hnot hy)).continuousAt.add
      (hasDerivAt_rightRecip hF (hnot hy)).continuousAt).continuousWithinAt
  obtain ⟨y, hy, hyT⟩ := intermediate_value_Icc' hwx hcont ⟨by linarith, hTw⟩
  refine ⟨y, ⟨(hgap z hz hzx.le).trans_lt (hcw.trans_le hy.1), hy.2⟩, ?_⟩
  have hyB : rightRecip F y ≤ rightRecip F x := rightRecip_le hF hy.2 fun z hz hyz ↦
    lt_of_not_ge fun hzx ↦ (hgap z hz hzx).not_gt ((hcw.trans_le hy.1).trans_le hyz)
  have hA : leftRecip F y = T - rightRecip F y := by rw [← hyT, phase, add_sub_cancel_right]
  have hsin : Real.sin T = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
  rw [oscDeriv, hyT, hsin, Real.cos_nat_mul_two_pi, zero_div, mul_zero, sub_zero, mul_one, hA,
    abs_div, abs_of_pos hT0, le_div_iff₀ hT0]
  refine le_trans ?_ (neg_le_abs _)
  linarith [phase_nonneg (F := F) (x := x)]

private theorem frequently_nhdsGT_half_le_abs_oscDeriv (hF : IsClosed F) (hint : interior F = ∅)
    (hz : z ∈ F) : ∃ᶠ y in 𝓝[>] z, 1 / 2 ≤ |oscDeriv F y| := by
  refine (nhdsGT_basis z).frequently_iff.2 fun u hu ↦ ?_
  obtain ⟨x, hxu, hxF⟩ := (interior_eq_empty_iff_dense_compl.1 hint).inter_open_nonempty _
    isOpen_Ioo (nonempty_Ioo.2 hu)
  obtain ⟨y, hy, hy2⟩ := exists_half_le_abs_oscDeriv hF hz hxF hxu.1
  exact ⟨y, ⟨hy.1, hy.2.trans_lt hxu.2⟩, hy2⟩

private theorem frequently_nhdsLT_half_le_abs_oscDeriv (hF : IsClosed F) (hint : interior F = ∅)
    (hz : z ∈ F) : ∃ᶠ y in 𝓝[<] z, 1 / 2 ≤ |oscDeriv F y| := by
  have hint' : interior (-F) = ∅ := by rw [interior_neg, hint, neg_empty]
  have h := frequently_nhdsGT_half_le_abs_oscDeriv hF.neg hint' (z := -z)
    (by simpa using hz)
  exact tendsto_neg_nhdsGT_neg.frequently <| h.mono fun y hy ↦ by
    rwa [← abs_neg, ← oscDeriv_neg, neg_neg]

end Gap

section Series

/-- The terms of the series with weights `16⁻ⁿ` are bounded by the terms of a geometric series. -/
private theorem norm_weight_mul_le {t : ℝ} (ht : |t| ≤ 3) (n : ℕ) :
    ‖(16⁻¹ : ℝ) ^ n * t‖ ≤ 16⁻¹ ^ n * 3 := by
  rw [norm_mul, norm_pow, norm_inv, Real.norm_ofNat, Real.norm_eq_abs]
  gcongr

/-- Let `v k` be functions bounded by `3`, where `v k y → v k x` along `l` for `k < n` and
`v n x = 0`, but `|v n| ≥ 1 / 2` frequently along `l`. Then the series of the `v k` with weights
`16⁻ᵏ` does not tend to its value at `x` along `l`. -/
private theorem not_tendsto_tsum_of_frequently {v : ℕ → ℝ → ℝ} {l : Filter ℝ} {n : ℕ} {x : ℝ}
    (hb : ∀ k y, |v k y| ≤ 3) (hlt : ∀ k < n, Tendsto (v k) l (𝓝 (v k x))) (h0 : v n x = 0)
    (hfreq : ∃ᶠ y in l, 1 / 2 ≤ |v n y|) :
    ¬ Tendsto (fun y ↦ ∑' k, (16⁻¹ : ℝ) ^ k * v k y) l (𝓝 (∑' k, (16⁻¹ : ℝ) ^ k * v k x)) := by
  intro hlim
  have hterm (k : ℕ) (y : ℝ) : ‖(16⁻¹ : ℝ) ^ k * v k y‖ ≤ 16⁻¹ ^ k * 3 :=
    norm_weight_mul_le (hb k y) k
  have hgeo : HasSum (fun k : ℕ ↦ (16⁻¹ : ℝ) ^ k) (16 / 15) := by
    convert hasSum_geometric_of_lt_one (r := (16⁻¹ : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hsum (y : ℝ) : Summable fun k ↦ (16⁻¹ : ℝ) ^ k * v k y :=
    .of_norm_bounded (hgeo.summable.mul_right 3) (hterm · y)
  -- the series after its first `n + 1` terms is small compared with the weight of the `n`-th term
  set q : ℝ := 16⁻¹ ^ n
  have hq : 0 < q := by positivity
  set R : ℝ → ℝ := fun y ↦ ∑' k, (16⁻¹ : ℝ) ^ (k + (n + 1)) * v (k + (n + 1)) y
  have hR (y : ℝ) : |R y| ≤ q / 5 := by
    have hs : HasSum (fun k : ℕ ↦ (16⁻¹ : ℝ) ^ (k + (n + 1)) * 3) (q / 5) := by
      convert hgeo.mul_right (q * 16⁻¹ * 3) using 1
      · ext k
        rw [pow_add, pow_succ]
        ring
      · ring
    exact tsum_of_norm_bounded hs fun k ↦ hterm _ y
  have hsplit (y : ℝ) : ∑' k, (16⁻¹ : ℝ) ^ k * v k y -
      ∑ k ∈ Finset.range n, (16⁻¹ : ℝ) ^ k * v k y = q * v n y + R y := by
    rw [← (hsum y).sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
    ring
  have hdiff := hlim.sub (tendsto_finsetSum (Finset.range n) fun k hk ↦
    (hlt k (Finset.mem_range.1 hk)).const_mul ((16⁻¹ : ℝ) ^ k))
  simp only [hsplit, h0, mul_zero, zero_add] at hdiff
  obtain ⟨y, hy, hy'⟩ := (hfreq.and_eventually
    (Metric.tendsto_nhds.1 hdiff (q / 10) (by positivity))).exists
  rw [Real.dist_eq] at hy'
  have h1 : q * (1 / 2) ≤ |q * v n y| := by
    rw [abs_mul, abs_of_pos hq]
    gcongr
  have h2 : |q * v n y| ≤ |q * v n y + R y - R x| + |R y| + |R x| := by
    calc |q * v n y| = |(q * v n y + R y - R x) - R y + R x| := by congr 1; ring
      _ ≤ |(q * v n y + R y - R x) - R y| + |R x| := abs_add_le _ _
      _ ≤ |q * v n y + R y - R x| + |R y| + |R x| := by gcongr; exact abs_sub _ _
  linarith [hR x, hR y]

end Series

/-- Every dense `Gδ` set `s` of real numbers is the set of continuity points of the derivative of
a differentiable function `f : ℝ → ℝ`. The derivative can be taken bounded, and discontinuous both
from the right and from the left at every point outside `s`. -/
theorem _root_.IsGδ.exists_setOf_continuousAt_deriv_eq {s : Set ℝ} (hs : IsGδ s) (hd : Dense s) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∃ C, ∀ x, |deriv f x| ≤ C) ∧
      {x | ContinuousAt (deriv f) x} = s ∧
      ∀ x ∉ s, ¬ ContinuousWithinAt (deriv f) (Ioi x) x ∧
        ¬ ContinuousWithinAt (deriv f) (Iio x) x := by
  obtain ⟨U, hUo, rfl⟩ := hs.eq_iInter_nat
  have hF (n : ℕ) : IsClosed (U n)ᶜ := (hUo n).isClosed_compl
  have hint (n : ℕ) : interior (U n)ᶜ = ∅ :=
    interior_eq_empty_iff_dense_compl.2 <| by
      simpa only [compl_compl] using hd.mono (iInter_subset U n)
  have hgeo : Summable fun n : ℕ ↦ (16⁻¹ : ℝ) ^ n * 3 :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right 3
  have hterm (n : ℕ) (y : ℝ) : ‖(16⁻¹ : ℝ) ^ n * oscDeriv (U n)ᶜ y‖ ≤ 16⁻¹ ^ n * 3 :=
    norm_weight_mul_le abs_oscDeriv_le n
  -- the terms are normalized to vanish at `0`, where the series then converges trivially
  have hderiv (x : ℝ) : HasDerivAt
      (fun y ↦ ∑' n, (16⁻¹ : ℝ) ^ n * (osc (U n)ᶜ y - osc (U n)ᶜ 0))
      (∑' n, (16⁻¹ : ℝ) ^ n * oscDeriv (U n)ᶜ x) x :=
    hasDerivAt_tsum hgeo (fun n y ↦ ((hasDerivAt_osc (hF n) y).sub_const _).const_mul _) hterm
      (y₀ := 0) (by simp) x
  have hnot {x : ℝ} (hx : x ∉ ⋂ n, U n) {l : Filter ℝ} (hl : l ≤ 𝓝 x)
      (hfreq : ∀ n, x ∈ (U n)ᶜ → ∃ᶠ y in l, 1 / 2 ≤ |oscDeriv (U n)ᶜ y|) :
      ¬ Tendsto (fun y ↦ ∑' n, (16⁻¹ : ℝ) ^ n * oscDeriv (U n)ᶜ y) l
        (𝓝 (∑' n, (16⁻¹ : ℝ) ^ n * oscDeriv (U n)ᶜ x)) := by
    classical
    have hex : ∃ n, x ∈ (U n)ᶜ := by simpa using hx
    refine not_tendsto_tsum_of_frequently (n := Nat.find hex) (fun _ _ ↦ abs_oscDeriv_le)
      (fun k hk ↦ (continuousAt_oscDeriv (hF k) (Nat.find_min hex hk)).tendsto.mono_left hl) ?_
      (hfreq _ (Nat.find_spec hex))
    rw [oscDeriv, phase_of_mem (Nat.find_spec hex), div_zero, zero_mul]
  have hside {x : ℝ} (hx : x ∉ ⋂ n, U n) :
      ¬ ContinuousWithinAt (fun y ↦ ∑' n, (16⁻¹ : ℝ) ^ n * oscDeriv (U n)ᶜ y) (Ioi x) x ∧
      ¬ ContinuousWithinAt (fun y ↦ ∑' n, (16⁻¹ : ℝ) ^ n * oscDeriv (U n)ᶜ y) (Iio x) x :=
    ⟨hnot hx nhdsWithin_le_nhds fun n ↦ frequently_nhdsGT_half_le_abs_oscDeriv (hF n) (hint n),
      hnot hx nhdsWithin_le_nhds fun n ↦ frequently_nhdsLT_half_le_abs_oscDeriv (hF n) (hint n)⟩
  refine ⟨_, fun x ↦ (hderiv x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hderiv x).deriv]
  refine ⟨⟨_, fun x ↦ tsum_of_norm_bounded hgeo.hasSum (hterm · x)⟩, ?_, fun x ↦ hside⟩
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · by_contra hxs
    exact (hside hxs).1 (ContinuousAt.continuousWithinAt hx)
  · refine tendsto_tsum_of_dominated_convergence hgeo (fun n ↦ ?_) (.of_forall fun y n ↦ hterm n y)
    exact (continuousAt_oscDeriv (hF n) (not_not.2 (mem_iInter.1 hx n))).tendsto.const_mul _

/-- A set of real numbers is the set of continuity points of the derivative of a differentiable
function `ℝ → ℝ` if and only if it is a dense `Gδ` set. -/
theorem exists_setOf_continuousAt_deriv_eq_iff {s : Set ℝ} :
    (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ {x | ContinuousAt (deriv f) x} = s) ↔
      IsGδ s ∧ Dense s := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨.setOfPred_continuousAt _,
      dense_of_mem_residual hf.setOf_continuousAt_deriv_mem_residual⟩
  · rintro ⟨hs, hd⟩
    obtain ⟨f, hf, -, hfs, -⟩ := hs.exists_setOf_continuousAt_deriv_eq hd
    exact ⟨f, hf, hfs⟩

/-- The points of continuity, relative to `[a, b]`, of a derivative on `[a, b]` form a `Gδ` set
which is dense in `[a, b]`. -/
private theorem subset_closure_and_isGδ_of_hasDerivWithinAt {a b : ℝ} {F f' : ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f' x) (Icc a b) x) :
    Icc a b ⊆ closure {x ∈ Icc a b | ContinuousWithinAt f' (Icc a b) x} ∧
      IsGδ {x ∈ Icc a b | ContinuousWithinAt f' (Icc a b) x} := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  -- extend `F` to a differentiable function on `ℝ`, with derivative `f'` after projection
  set G : ℝ → ℝ := fun y ↦
    F (projIcc a b hab y) + (y - projIcc a b hab y) • f' (projIcc a b hab y)
  have hG (x : ℝ) : HasDerivAt G (f' (projIcc a b hab x)) x :=
    hasDerivAt_comp_projIcc_add_sub_smul hab (hF x)
  have hiff : {x ∈ Icc a b | ContinuousWithinAt f' (Icc a b) x} =
      Icc a b ∩ {x | ContinuousAt (deriv G) x} := by
    rw [funext fun x ↦ (hG x).deriv]
    ext x
    refine and_congr_right fun hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hp : ContinuousAt (fun y ↦ (projIcc a b hab y : ℝ)) x :=
        (continuous_subtypeVal.comp continuous_projIcc).continuousAt
      have hpx : (projIcc a b hab x : ℝ) = x := by rw [projIcc_of_mem hab hx]
      rw [← hpx] at h
      exact h.tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall fun y ↦ (projIcc a b hab y).property⟩)
    · have h' : ContinuousAt (fun y ↦ f' (projIcc a b hab y)) x := h
      exact h'.continuousWithinAt.congr_of_mem
        (fun y hy ↦ by rw [projIcc_of_mem hab hy]) hx
  refine ⟨?_, hiff ▸ isClosed_Icc.isGδ.inter (.setOfPred_continuousAt _)⟩
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self]
    exact fun x hx ↦ subset_closure ⟨hx, by simp [mem_singleton_iff.1 hx]⟩
  have hdense : Dense {x | ContinuousAt (deriv G) x} := dense_of_mem_residual
    (Differentiable.setOf_continuousAt_deriv_mem_residual fun x ↦ (hG x).differentiableAt)
  rw [hiff, ← closure_Ioo hlt.ne]
  refine closure_minimal ?_ isClosed_closure
  exact (hdense.open_subset_closure_inter isOpen_Ioo).trans
    (closure_mono (inter_subset_inter_left _ (Ioo_subset_Icc_self.trans (closure_Ioo hlt.ne).ge)))

/-- A subset `A` of `[a, b]` is the set of points of `[a, b]` at which some derivative on `[a, b]`
is continuous relative to `[a, b]` if and only if `A` is a `Gδ` set and dense in `[a, b]`. For
`a < b` the derivatives at `a` and `b` are one-sided; the statement also holds for `b ≤ a`, where
`[a, b]` has at most one point. -/
theorem exists_deriv_continuity_set_iff {a b : ℝ} {A : Set ℝ} (hA : A ⊆ Icc a b) :
    (∃ F f' : ℝ → ℝ, (∀ x ∈ Icc a b, HasDerivWithinAt F (f' x) (Icc a b) x) ∧
        {x ∈ Icc a b | ContinuousWithinAt f' (Icc a b) x} = A) ↔
      Icc a b ⊆ closure A ∧ IsGδ A := by
  refine ⟨fun ⟨F, f', hF, hFA⟩ ↦ hFA ▸ subset_closure_and_isGδ_of_hasDerivWithinAt hF,
    fun ⟨hcl, hGδ⟩ ↦ ?_⟩
  -- add the exterior of `[a, b]`, to get a dense `Gδ` subset of `ℝ`
  have hd : Dense (A ∪ (Icc a b)ᶜ) := fun x ↦ by
    by_cases hx : x ∈ Icc a b
    · exact closure_mono subset_union_left (hcl hx)
    · exact subset_closure (.inr hx)
  obtain ⟨F, hF, -, hcont, hside⟩ :=
    (hGδ.union isClosed_Icc.isOpen_compl.isGδ).exists_setOf_continuousAt_deriv_eq hd
  refine ⟨F, deriv F, fun x _ ↦ (hF x).hasDerivAt.hasDerivWithinAt,
    Subset.antisymm (fun x ⟨hx, hxc⟩ ↦ ?_) fun x hx ↦ ⟨hA hx, ?_⟩⟩
  · by_contra hxA
    obtain ⟨hright, hleft⟩ := hside x (by simp [hxA, hx])
    rcases hx.2.lt_or_eq with hxb | rfl
    · exact hright (hxc.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hxb)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hx.1))))
    rcases hx.1.lt_or_eq with hax | rfl
    · exact hleft (hxc.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hax)
        Ioo_subset_Icc_self))
    · obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, hcl hx⟩
      have hya : y = a := by simpa using hA hy
      exact hxA (hya ▸ hy)
  · have : ContinuousAt (deriv F) x := hcont.ge (.inl hx)
    exact this.continuousWithinAt

end TauCeti
