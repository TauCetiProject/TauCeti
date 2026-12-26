/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import TauCeti.Analysis.Complex.VerticalStrip.AtImInfty
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Analysis.SpecialFunctions.Eulerian
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Complex shifts of meromorphic germs at a cusp

Let `g` be meromorphic at `0` in the cusp coordinate `q = Periodic.qParam h τ` of width `h > 0`,
and let `r` be a complex shift. The shifted pullback is
`complexShiftCuspPullback h r g τ = Periodic.qParam h (r * τ) * g (Periodic.qParam h τ)`.
All criteria in this file concern `Im τ → ∞` inside a closed vertical strip `a ≤ Re τ ≤ b`
with `a ≤ b`, recorded as the filter `atImInftyInStrip a b`. The strip need not be a period
strip: for example `a = -1/2`, `b = 1/2` covers Mathlib's fundamental domain.

If `meromorphicOrderAt g 0 = n₀`, then the shifted pullback is
* bounded exactly when `0 ≤ Re (n₀ + r)`;
* tends to zero exactly when `0 < Re (n₀ + r)`;
* when `Re (n₀ + r) = 0`, has a limit exactly when `n₀ + r = 0`, and the limit is then
  `meromorphicTrailingCoeffAt g 0`.

The zero germ (`meromorphicOrderAt g 0 = ⊤`) pulls back to an eventually zero function. The
coordinatewise versions for finite vectors of germs are stated with Mathlib's meromorphic order
and trailing coefficient.
-/

open scoped Topology Real
open Filter Function Set Asymptotics
open Complex hiding exp
open Complex.HadamardThreeLines (verticalClosedStrip)
open TauCeti.Complex.HadamardThreeLines
open TauCeti.Periodic (norm_qParam_mul qParam_add qParam_intCast_add_mul)

namespace TauCeti.UpperHalfPlane

public section

noncomputable section

/-- The cusp coordinate of width `h` tends to the punctured neighbourhood of `0` along
`atImInftyInStrip a b`. -/
theorem tendsto_qParam_atImInftyInStrip {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    Tendsto (Periodic.qParam h) (atImInftyInStrip a b) (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto hh).mono_left (atImInftyInStrip_le_comap_im a b)

/-- On the closed strip, the horizontal part of the exponent is bounded by
`|s.im| * max |a| |b|`. -/
private theorem neg_im_mul_re_le {a b : ℝ} {τ : ℂ} (hτ : τ ∈ verticalClosedStrip a b) (s : ℂ) :
    -(s.im * τ.re) ≤ |s.im| * max |a| |b| := by
  obtain ⟨ha, hb⟩ := hτ
  calc -(s.im * τ.re) ≤ |s.im * τ.re| := neg_le_abs _
    _ = |s.im| * |τ.re| := abs_mul _ _
    _ ≤ |s.im| * max |a| |b| := mul_le_mul_of_nonneg_left (abs_le_max_abs_abs ha hb) (abs_nonneg _)

/-- On the closed strip, the horizontal part of the scaled exponent is bounded. -/
private theorem horizontal_le {h : ℝ} (hh : 0 < h) {a b : ℝ} {τ : ℂ}
    (hτ : τ ∈ verticalClosedStrip a b) (s : ℂ) :
    -2 * π * (s.im * τ.re) / h ≤ 2 * π * (|s.im| * max |a| |b|) / h := by
  refine div_le_div_of_nonneg_right ?_ hh.le
  linarith [mul_le_mul_of_nonneg_left (neg_im_mul_re_le hτ s) (by positivity : (0 : ℝ) ≤ 2 * π)]

private theorem isBoundedUnder_exponent_iff {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (s : ℂ) :
    IsBoundedUnder (· ≤ ·) (atImInftyInStrip a b)
      (fun τ : ℂ ↦ -2 * π * (s.re * τ.im + s.im * τ.re) / h) ↔ 0 ≤ s.re := by
  refine ⟨fun hb ↦ ?_, fun hs ↦ ?_⟩
  · by_contra! hs
    have hc : 0 < -2 * π * s.re / h := div_pos (by nlinarith [Real.pi_pos]) hh
    refine not_isBoundedUnder_of_tendsto_atTop ?_
      ((tendsto_add_I_mul_atTop_atImInftyInStrip hab).isBoundedUnder_comp hb)
    refine (tendsto_atTop_add_const_right _ (-2 * π * (s.im * a) / h)
      (tendsto_id.const_mul_atTop hc)).congr fun y ↦ ?_
    simp only [id, Function.comp_apply, add_re, add_im, mul_im, mul_re, I_re, I_im, ofReal_re,
      ofReal_im]
    ring
  · refine isBoundedUnder_of_eventually_le (a := 2 * π * (|s.im| * max |a| |b|) / h) ?_
    filter_upwards [eventually_le_im_atImInftyInStrip a b 0,
      eventually_mem_verticalClosedStrip_atImInftyInStrip a b] with τ hτ hstrip
    have hside := horizontal_le hh hstrip s
    have hvert : -2 * π * (s.re * τ.im) / h ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, mul_nonneg hs hτ]) hh.le
    calc -2 * π * (s.re * τ.im + s.im * τ.re) / h
        = -2 * π * (s.re * τ.im) / h + -2 * π * (s.im * τ.re) / h := by ring
      _ ≤ 0 + 2 * π * (|s.im| * max |a| |b|) / h := add_le_add hvert hside
      _ = 2 * π * (|s.im| * max |a| |b|) / h := zero_add _

private theorem tendsto_exponent_atBot {h : ℝ} (hh : 0 < h) {a b : ℝ} {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun τ : ℂ ↦ -2 * π * (s.re * τ.im + s.im * τ.re) / h)
      (atImInftyInStrip a b) atBot := by
  have hc : -2 * π * s.re / h < 0 := div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh
  have him : Tendsto im (atImInftyInStrip a b) atTop :=
    tendsto_comap.mono_left (atImInftyInStrip_le_comap_im a b)
  have hside : ∀ᶠ τ in atImInftyInStrip a b,
      -2 * π * (s.im * τ.re) / h ≤ 2 * π * (|s.im| * max |a| |b|) / h := by
    filter_upwards [eventually_mem_verticalClosedStrip_atImInftyInStrip a b] with τ hτ
      using horizontal_le hh hτ s
  refine (tendsto_atBot_add_right_of_ge' _ _ (him.const_mul_atTop_of_neg hc) hside).congr
    fun τ ↦ ?_
  ring

/-- A shifted cusp monomial tends to zero inside the strip when the real part of its exponent is
positive. -/
theorem tendsto_qParam_mul_atImInftyInStrip {h : ℝ} (hh : 0 < h) {a b : ℝ} {s : ℂ}
    (hs : 0 < s.re) :
    Tendsto (fun τ ↦ Periodic.qParam h (s * τ)) (atImInftyInStrip a b) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_qParam_mul, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (tendsto_exponent_atBot hh hs)

/-- A shifted cusp monomial is bounded inside the strip exactly when the real part of its
exponent is nonnegative. -/
theorem boundedAtFilter_qParam_mul_iff {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b) (s : ℂ) :
    BoundedAtFilter (atImInftyInStrip a b) (fun τ ↦ Periodic.qParam h (s * τ)) ↔
      0 ≤ s.re := by
  rw [BoundedAtFilter, ← isBigO_norm_left, Pi.one_def]
  simp only [norm_qParam_mul]
  rw [Real.isBigO_exp_comp_one, isBoundedUnder_exponent_iff hh hab]

/-- A cusp monomial of positive real exponent dominates any polynomial strip growth. -/
theorem tendsto_qParam_smul_of_isBigO_im_pow
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {w : ℝ} (hw : 0 < w) {s : ℂ}
    (hs : 0 < s.re) {a b : ℝ} {k : ℕ} {F : ℂ → V}
    (hF : F =O[atImInftyInStrip a b] fun z ↦ z.im ^ k) :
    Tendsto (fun z ↦ Periodic.qParam w (s * z) • F z) (atImInftyInStrip a b) (𝓝 0) := by
  let ε : ℝ := s.re / 2
  have hε : 0 < ε := half_pos hs
  have hr : 0 < (s - (ε : ℂ)).re := by
    simp only [sub_re, ofReal_re, ε]
    linarith
  have hq := (tendsto_qParam_mul_atImInftyInStrip (a := a) (b := b) hw hr).isBigO_one ℝ
  have hrate : 0 < 2 * Real.pi * ε / w :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hε) hw
  have hheight : Tendsto Complex.im (atImInftyInStrip a b) atTop :=
    tendsto_comap.mono_left (atImInftyInStrip_le_comap_im a b)
  have hdecay : Tendsto (fun z : ℂ ↦ Real.exp (-(2 * Real.pi * ε / w) * z.im) *
      z.im ^ k) (atImInftyInStrip a b) (𝓝 0) := by
    have h :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) _ hrate).comp hheight
    simpa only [Function.comp_def, Real.rpow_natCast, mul_comm] using h
  have hqε : (fun z : ℂ ↦ Periodic.qParam w ((ε : ℂ) * z)) =O[atImInftyInStrip a b]
      fun z ↦ Real.exp (-(2 * Real.pi * ε / w) * z.im) := by
    apply IsBigO.of_bound 1
    apply Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, norm_qParam_mul,
      ofReal_re, ofReal_im, zero_mul, add_zero]
    apply le_of_eq
    congr 1
    ring
  have hprod := hq.mul hqε
  have hsplit (z : ℂ) : Periodic.qParam w (s * z) =
      Periodic.qParam w ((s - (ε : ℂ)) * z) * Periodic.qParam w ((ε : ℂ) * z) := by
    rw [← qParam_add, ← add_mul, sub_add_cancel]
  have hO : (fun z ↦ Periodic.qParam w (s * z) • F z) =O[atImInftyInStrip a b]
      fun z ↦ Real.exp (-(2 * Real.pi * ε / w) * z.im) * z.im ^ k := by
    simpa only [Pi.one_apply, one_mul, smul_eq_mul, ← hsplit] using hprod.smul hF
  exact hO.trans_tendsto hdecay

/-- The pullback of a germ `g` by the width-`h` cusp coordinate, multiplied by the complex
shift `Periodic.qParam h (r * τ) = exp (2 * π * I * r * τ / h)`. -/
def complexShiftCuspPullback (h : ℝ) (r : ℂ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  Periodic.qParam h (r * τ) * g (Periodic.qParam h τ)

@[simp] theorem complexShiftCuspPullback_apply (h : ℝ) (r : ℂ) (g : ℂ → ℂ) (τ : ℂ) :
    complexShiftCuspPullback h r g τ = Periodic.qParam h (r * τ) * g (Periodic.qParam h τ) :=
  (rfl)

/-- The complex-plane chain rule for the complex-shift cusp pullback. -/
theorem hasDerivAt_complexShiftCuspPullback (h : ℝ) (r : ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam h z)) :
    HasDerivAt (TauCeti.UpperHalfPlane.complexShiftCuspPullback h r g)
      (2 * Real.pi * I * Function.Periodic.qParam h (r * z) *
        TauCeti.shiftedEulerOp r g (Function.Periodic.qParam h z) / (h : ℂ)) z := by
  convert (TauCeti.Periodic.hasDerivAt_qParam_mul h r z).mul
    (hg.hasDerivAt.comp z (TauCeti.Periodic.hasDerivAt_qParam h z)) using 1
  · ext w
    simp only [TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply, Pi.mul_apply,
      Function.comp_apply]
  · simp only [Function.comp_apply, TauCeti.shiftedEulerOp_apply]
    ring

/-- A germ of infinite meromorphic order pulls back to an eventually zero function. -/
theorem complexShiftCuspPullback_eventuallyEq_zero {g : ℂ → ℂ}
    (hg : meromorphicOrderAt g 0 = ⊤) {h : ℝ} (hh : 0 < h) (a b : ℝ) (r : ℂ) :
    complexShiftCuspPullback h r g =ᶠ[atImInftyInStrip a b] 0 := by
  filter_upwards [(tendsto_qParam_atImInftyInStrip hh a b).eventually
    (meromorphicOrderAt_eq_top_iff.1 hg)] with τ hτ
  simp [hτ]

/-- A germ of infinite meromorphic order has shifted pullback tending to zero for every shift. -/
theorem tendsto_complexShiftCuspPullback_zero_of_meromorphicOrderAt_eq_top {g : ℂ → ℂ}
    (hg : meromorphicOrderAt g 0 = ⊤) {h : ℝ} (hh : 0 < h) (a b : ℝ) (r : ℂ) :
    Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip a b) (𝓝 0) :=
  tendsto_const_nhds.congr' (complexShiftCuspPullback_eventuallyEq_zero hg hh a b r).symm

/-- A germ of finite order `n₀` pulls back to a shifted monomial of exponent `n₀ + r` times a
function tending to the nonzero trailing coefficient. -/
private theorem exists_eventuallyEq_complexShiftCuspPullback {g : ℂ → ℂ}
    (hg : MeromorphicAt g 0) {n₀ : ℤ} (hn : meromorphicOrderAt g 0 = n₀) {h : ℝ}
    (hh : 0 < h) (a b : ℝ) (r : ℂ) :
    ∃ u : ℂ → ℂ, u 0 ≠ 0 ∧ meromorphicTrailingCoeffAt g 0 = u 0 ∧
      Tendsto (fun τ ↦ u (Periodic.qParam h τ)) (atImInftyInStrip a b) (𝓝 (u 0)) ∧
      complexShiftCuspPullback h r g =ᶠ[atImInftyInStrip a b]
        fun τ ↦ Periodic.qParam h (((n₀ : ℂ) + r) * τ) * u (Periodic.qParam h τ) := by
  obtain ⟨u, hu, hu0, hgu⟩ := (meromorphicOrderAt_eq_int_iff hg).1 hn
  have hq := tendsto_qParam_atImInftyInStrip hh a b
  refine ⟨u, hu0, hu.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hu0 hgu,
    hu.continuousAt.tendsto.comp (hq.mono_right nhdsWithin_le_nhds), ?_⟩
  filter_upwards [hq.eventually hgu] with τ hτ
  rw [complexShiftCuspPullback_apply, hτ, sub_zero, smul_eq_mul, qParam_intCast_add_mul, mul_assoc]

/-- **Boundedness criterion.** A germ of finite order `n₀` has bounded shifted pullback inside
the strip exactly when `0 ≤ Re (n₀ + r)`. -/
theorem boundedAtFilter_complexShiftCuspPullback_iff {g : ℂ → ℂ} (hg : MeromorphicAt g 0)
    {n₀ : ℤ} (hn : meromorphicOrderAt g 0 = n₀) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (r : ℂ) :
    BoundedAtFilter (atImInftyInStrip a b) (complexShiftCuspPullback h r g) ↔
      0 ≤ ((n₀ : ℂ) + r).re := by
  obtain ⟨u, hu0, -, hut, heq⟩ := exists_eventuallyEq_complexShiftCuspPullback hg hn hh a b r
  have hunit : (fun τ ↦ u (Periodic.qParam h τ)) =Θ[atImInftyInStrip a b] fun _ ↦ (1 : ℂ) :=
    (isTheta_of_div_tendsto_nhds_ne_zero (f := fun _ ↦ (1 : ℂ)) (by simpa using hut) hu0).symm
  have hm : (fun τ ↦ Periodic.qParam h (((n₀ : ℂ) + r) * τ) * u (Periodic.qParam h τ))
      =Θ[atImInftyInStrip a b] fun τ ↦ Periodic.qParam h (((n₀ : ℂ) + r) * τ) := by
    simpa using (isTheta_refl (fun τ ↦ Periodic.qParam h (((n₀ : ℂ) + r) * τ)) _).mul hunit
  rw [BoundedAtFilter, (heq.isTheta.trans hm).isBigO_congr_left]
  exact boundedAtFilter_qParam_mul_iff hh hab _

private theorem not_tendsto_complexShiftCuspPullback_zero {g : ℂ → ℂ} (hg : MeromorphicAt g 0)
    {n₀ : ℤ} (hn : meromorphicOrderAt g 0 = n₀) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (r : ℂ) (hre : ((n₀ : ℂ) + r).re = 0) :
    ¬Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip a b) (𝓝 0) := by
  obtain ⟨u, hu0, -, hut, heq⟩ := exists_eventuallyEq_complexShiftCuspPullback hg hn hh a b r
  intro hf
  have hpath := tendsto_add_I_mul_atTop_atImInftyInStrip hab
  set C : ℝ := Real.exp (-2 * π * (((n₀ : ℂ) + r).im * a) / h)
  have h1 : Tendsto (fun y : ℝ ↦ ‖complexShiftCuspPullback h r g (a + I * y)‖) atTop (𝓝 0) := by
    simpa using (hf.comp hpath).norm
  have h2 : Tendsto (fun y : ℝ ↦ ‖complexShiftCuspPullback h r g (a + I * y)‖) atTop
      (𝓝 (C * ‖u 0‖)) := by
    refine (tendsto_const_nhds.mul (hut.comp hpath).norm).congr' ?_
    filter_upwards [heq.comp_tendsto hpath] with y hy
    simp only [Function.comp_apply] at hy
    rw [hy, norm_mul, norm_qParam_mul, hre]
    simp [C]
  exact hu0 (norm_eq_zero.1 ((mul_eq_zero.1 (tendsto_nhds_unique h2 h1)).resolve_left
    (Real.exp_pos _).ne'))

/-- **Vanishing criterion.** A germ of finite order `n₀` has shifted pullback tending to zero
inside the strip exactly when `0 < Re (n₀ + r)`. -/
theorem tendsto_complexShiftCuspPullback_zero_iff {g : ℂ → ℂ} (hg : MeromorphicAt g 0)
    {n₀ : ℤ} (hn : meromorphicOrderAt g 0 = n₀) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (r : ℂ) :
    Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip a b) (𝓝 0) ↔
      0 < ((n₀ : ℂ) + r).re := by
  refine ⟨fun hf ↦ ?_, fun hs ↦ ?_⟩
  · refine ((boundedAtFilter_complexShiftCuspPullback_iff hg hn hh hab r).1
      (hf.isBigO_one ℝ)).lt_of_ne fun h0 ↦ ?_
    exact not_tendsto_complexShiftCuspPullback_zero hg hn hh hab r h0.symm hf
  · obtain ⟨u, -, -, hut, heq⟩ := exists_eventuallyEq_complexShiftCuspPullback hg hn hh a b r
    simpa using ((tendsto_qParam_mul_atImInftyInStrip hh hs).mul hut).congr' heq.symm

/-- When `n₀ + r = 0`, the shifted pullback of a germ of order `n₀` tends to its trailing
coefficient. -/
theorem tendsto_complexShiftCuspPullback_meromorphicTrailingCoeffAt {g : ℂ → ℂ}
    (hg : MeromorphicAt g 0) {n₀ : ℤ} (hn : meromorphicOrderAt g 0 = n₀) {h : ℝ}
    (hh : 0 < h) (a b : ℝ) (r : ℂ) (hs : (n₀ : ℂ) + r = 0) :
    Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip a b)
      (𝓝 (meromorphicTrailingCoeffAt g 0)) := by
  obtain ⟨u, -, hcoeff, hut, heq⟩ := exists_eventuallyEq_complexShiftCuspPullback hg hn hh a b r
  rw [hcoeff]
  refine hut.congr' (heq.trans (.of_forall fun τ ↦ ?_)).symm
  simp [hs, Periodic.qParam]

/-- For real `s.re = 0`, the shifted monomial at height `h / |s.im| * x` is a pure phase. -/
private theorem qParam_mul_I_mul_ofReal {h : ℝ} (hh : h ≠ 0) {s : ℂ} (hsre : s.re = 0)
    (x : ℝ) :
    Periodic.qParam h (s * (I * ((h / |s.im| * x : ℝ) : ℂ))) =
      Complex.exp (-(2 * π * I * ((s.im / |s.im| * x : ℝ) : ℂ))) := by
  have hreal : ∀ y : ℝ, s * (I * (y : ℂ)) = ((-(s.im * y) : ℝ) : ℂ) := fun y ↦
    Complex.ext (by simp [hsre]) (by simp [hsre])
  rw [hreal, Periodic.qParam]
  congr 1
  field_simp
  push_cast
  ring

/-- Shifting the height parameter by an integer does not change a phase `exp (2πi k x)` with
`k = ±1`. -/
private theorem exp_phase_add_nat {k : ℝ} (hk : k = 1 ∨ k = -1) (n : ℕ) (t : ℝ) :
    Complex.exp (-(2 * π * I * ((k * (n + t) : ℝ) : ℂ))) =
      Complex.exp (-(2 * π * I * ((k * t : ℝ) : ℂ))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℂ) = -(k * n) := by
    rcases hk with rfl | rfl
    exacts [⟨-n, by push_cast; ring⟩, ⟨n, by push_cast; ring⟩]
  rw [show -(2 * π * I * ((k * (n + t) : ℝ) : ℂ)) =
      m * (2 * π * I) + -(2 * π * I * ((k * t : ℝ) : ℂ)) by rw [hm]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **Finite-limit criterion.** If `Re (n₀ + r) = 0`, the shifted pullback of a germ of order
`n₀` has a limit inside the strip exactly when `n₀ + r = 0`. -/
theorem exists_tendsto_complexShiftCuspPullback_iff {g : ℂ → ℂ} (hg : MeromorphicAt g 0)
    {n₀ : ℤ} (hn : meromorphicOrderAt g 0 = n₀) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (r : ℂ) (hre : ((n₀ : ℂ) + r).re = 0) :
    (∃ L, Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip a b) (𝓝 L)) ↔
      (n₀ : ℂ) + r = 0 := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_,
    fun hs ↦ ⟨_, tendsto_complexShiftCuspPullback_meromorphicTrailingCoeffAt hg hn hh a b r hs⟩⟩
  by_contra hs
  obtain ⟨u, hu0, -, hut, heq⟩ := exists_eventuallyEq_complexShiftCuspPullback hg hn hh a b r
  set s : ℂ := (n₀ : ℂ) + r
  have hsim : s.im ≠ 0 := fun h0 ↦ hs (Complex.ext hre h0)
  have hc : 0 < h / |s.im| := div_pos hh (abs_pos.2 hsim)
  have hk : s.im / |s.im| = 1 ∨ s.im / |s.im| = -1 := by
    rcases hsim.lt_or_gt with hneg | hpos
    · right; rw [abs_of_neg hneg, div_neg, div_self hsim]
    · left; rw [abs_of_pos hpos, div_self hsim]
  -- Along the heights `h / |s.im| * (n + t)` above `a`, the pullback tends to the constant
  -- `Periodic.qParam h (s * a)` times a fixed phase times `u 0`.
  have hpath : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (a : ℂ) + I * ((h / |s.im| * (n + t) : ℝ) : ℂ))
      atTop (atImInftyInStrip a b) := fun t ↦
    (tendsto_add_I_mul_atTop_atImInftyInStrip hab).comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc)
  have hlim : ∀ t : ℝ, L = Periodic.qParam h (s * a) *
      Complex.exp (-(2 * π * I * ((s.im / |s.im| * t : ℝ) : ℂ))) * u 0 := by
    intro t
    refine tendsto_nhds_unique (hL.comp (hpath t)) ((tendsto_const_nhds.mul
      (hut.comp (hpath t))).congr' ?_)
    filter_upwards [heq.comp_tendsto (hpath t)] with n hn
    rw [hn]
    simp only [Function.comp_apply]
    rw [mul_add s, qParam_add (s * a), qParam_mul_I_mul_ofReal hh.ne' hre, exp_phase_add_nat hk]
  have h0 := hlim 0
  have h1 := hlim (1 / 2)
  rw [mul_zero, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  have hhalf : Complex.exp (-(2 * π * I * ((s.im / |s.im| * (1 / 2) : ℝ) : ℂ))) = -1 := by
    rcases hk with hk | hk <;> rw [hk] <;> push_cast
    · rw [show -(2 * π * I * (1 * (1 / 2))) = -(π * I) by ring, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
    · rw [show -(2 * π * I * (-1 * (1 / 2))) = π * I by ring, Complex.exp_pi_mul_I]
  rw [hhalf, mul_neg_one, neg_mul, ← h0] at h1
  exact hu0 ((mul_eq_zero.1 (h0.symm.trans (CharZero.eq_neg_self_iff.1 h1))).resolve_left
    (Periodic.qParam_ne_zero _))

/-- A purely oscillatory cusp factor times a nonzero vector can converge only at zero exponent. -/
theorem eq_zero_of_tendsto_qParam_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {w : ℝ} (hw : 0 < w)
    {a b : ℝ} (hab : a ≤ b) {s : ℂ} (hs : s.re = 0) {v L : V} (hv : v ≠ 0)
    (hL : Tendsto (fun z ↦ Periodic.qParam w (s * z) • v)
      (atImInftyInStrip a b) (𝓝 L)) : s = 0 := by
  let := neBot_atImInftyInStrip hab
  have he := isClosedEmbedding_smul_left (𝕜 := ℂ) hv
  have hmem : L ∈ Set.range (fun x : ℂ ↦ x • v) :=
    he.isClosed_range.mem_of_tendsto hL (Eventually.of_forall fun z ↦ ⟨_, rfl⟩)
  obtain ⟨l, rfl⟩ := hmem
  have ht : Tendsto (fun z ↦ Periodic.qParam w (s * z))
      (atImInftyInStrip a b) (𝓝 l) := he.tendsto_nhds_iff.2 hL
  have ho : meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) 0 = (0 : ℤ) := by
    simp [meromorphicOrderAt_const]
  have hlim : ∃ L, Tendsto (complexShiftCuspPullback w s (fun _ ↦ 1))
      (atImInftyInStrip a b) (𝓝 L) :=
    ⟨l, ht.congr fun z ↦ by simp [complexShiftCuspPullback_apply]⟩
  simpa using (exists_tendsto_complexShiftCuspPullback_iff
    analyticAt_const.meromorphicAt ho hw hab s (by simpa using hs)).1 hlim

/-- The coordinatewise shifted pullback `complexShiftCuspPullback h (r i) (g i)`. -/
def complexShiftCuspVector {ι : Type*} (h : ℝ) (r : ι → ℂ) (g : ι → ℂ → ℂ) (τ : ℂ) :
    ι → ℂ :=
  fun i ↦ complexShiftCuspPullback h (r i) (g i) τ

@[simp] theorem complexShiftCuspVector_apply {ι : Type*} (h : ℝ) (r : ι → ℂ) (g : ι → ℂ → ℂ)
    (τ : ℂ) (i : ι) :
    complexShiftCuspVector h r g τ i = complexShiftCuspPullback h (r i) (g i) τ :=
  (rfl)

/-- Reduces a coordinatewise order condition at a germ of finite order `n` to the condition at
`n`. -/
private theorem forall_meromorphicOrderAt_eq_iff {g : ℂ → ℂ} {n : ℤ}
    (hn : meromorphicOrderAt g 0 = n) {P : ℤ → Prop} :
    (∀ m : ℤ, meromorphicOrderAt g 0 = m → P m) ↔ P n :=
  ⟨fun H ↦ H n hn, fun H _ hm ↦ WithTop.coe_injective (hn.symm.trans hm) ▸ H⟩

private theorem forall_meromorphicOrderAt_eq_of_top {g : ℂ → ℂ}
    (hg : meromorphicOrderAt g 0 = ⊤) {P : ℤ → Prop} :
    ∀ m : ℤ, meromorphicOrderAt g 0 = m → P m :=
  fun _ hm ↦ (WithTop.top_ne_coe (hg.symm.trans hm)).elim

/-- A finite vector of meromorphic germs has bounded shifted pullback exactly when every
coordinate of finite order `n` satisfies `0 ≤ Re (n + r i)`. -/
theorem boundedAtFilter_complexShiftCuspVector_iff {ι : Type*} [Fintype ι] {g : ι → ℂ → ℂ}
    (hg : ∀ i, MeromorphicAt (g i) 0) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (r : ι → ℂ) :
    BoundedAtFilter (atImInftyInStrip a b) (complexShiftCuspVector h r g) ↔
      ∀ i, ∀ n : ℤ, meromorphicOrderAt (g i) 0 = n → 0 ≤ ((n : ℂ) + r i).re := by
  rw [BoundedAtFilter, isBigO_pi]
  refine forall_congr' fun i ↦ ?_
  by_cases htop : meromorphicOrderAt (g i) 0 = ⊤
  · exact iff_of_true ((tendsto_complexShiftCuspPullback_zero_of_meromorphicOrderAt_eq_top
      htop hh a b (r i)).isBigO_one ℝ) (forall_meromorphicOrderAt_eq_of_top htop)
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [forall_meromorphicOrderAt_eq_iff hn.symm]
    exact boundedAtFilter_complexShiftCuspPullback_iff (hg i) hn.symm hh hab (r i)

/-- A vector of meromorphic germs has shifted pullback tending to zero exactly when every
coordinate of finite order `n` satisfies `0 < Re (n + r i)`. -/
theorem tendsto_complexShiftCuspVector_zero_iff {ι : Type*} {g : ι → ℂ → ℂ}
    (hg : ∀ i, MeromorphicAt (g i) 0) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    (r : ι → ℂ) :
    Tendsto (complexShiftCuspVector h r g) (atImInftyInStrip a b) (𝓝 0) ↔
      ∀ i, ∀ n : ℤ, meromorphicOrderAt (g i) 0 = n → 0 < ((n : ℂ) + r i).re := by
  rw [tendsto_pi_nhds]
  refine forall_congr' fun i ↦ ?_
  by_cases htop : meromorphicOrderAt (g i) 0 = ⊤
  · exact iff_of_true (tendsto_complexShiftCuspPullback_zero_of_meromorphicOrderAt_eq_top
      htop hh a b (r i)) (forall_meromorphicOrderAt_eq_of_top htop)
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [forall_meromorphicOrderAt_eq_iff hn.symm]
    exact tendsto_complexShiftCuspPullback_zero_iff (hg i) hn.symm hh hab (r i)

/-- If every coordinate of finite order `n` satisfies `n + r i = 0`, the shifted vector tends
to the vector of trailing coefficients. -/
theorem tendsto_complexShiftCuspVector_meromorphicTrailingCoeffAt {ι : Type*}
    {g : ι → ℂ → ℂ} (hg : ∀ i, MeromorphicAt (g i) 0) {h : ℝ} (hh : 0 < h) (a b : ℝ)
    {r : ι → ℂ} (hs : ∀ i, ∀ n : ℤ, meromorphicOrderAt (g i) 0 = n → (n : ℂ) + r i = 0) :
    Tendsto (complexShiftCuspVector h r g) (atImInftyInStrip a b)
      (𝓝 fun i ↦ meromorphicTrailingCoeffAt (g i) 0) := by
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  simp only [complexShiftCuspVector_apply]
  by_cases htop : meromorphicOrderAt (g i) 0 = ⊤
  · rw [MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top htop]
    exact tendsto_complexShiftCuspPullback_zero_of_meromorphicOrderAt_eq_top htop hh a b (r i)
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    exact tendsto_complexShiftCuspPullback_meromorphicTrailingCoeffAt (hg i) hn.symm hh a b
      (r i) (hs i n hn.symm)

/-- If every coordinate of finite order `n` satisfies `Re (n + r i) = 0`, the shifted vector has
a limit exactly when every such coordinate satisfies `n + r i = 0`. -/
theorem exists_tendsto_complexShiftCuspVector_iff {ι : Type*} {g : ι → ℂ → ℂ}
    (hg : ∀ i, MeromorphicAt (g i) 0) {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b)
    {r : ι → ℂ}
    (hre : ∀ i, ∀ n : ℤ, meromorphicOrderAt (g i) 0 = n → ((n : ℂ) + r i).re = 0) :
    (∃ L, Tendsto (complexShiftCuspVector h r g) (atImInftyInStrip a b) (𝓝 L)) ↔
      ∀ i, ∀ n : ℤ, meromorphicOrderAt (g i) 0 = n → (n : ℂ) + r i = 0 := by
  refine ⟨fun ⟨L, hL⟩ i n hn ↦ ?_,
    fun hs ↦ ⟨_, tendsto_complexShiftCuspVector_meromorphicTrailingCoeffAt hg hh a b hs⟩⟩
  refine (exists_tendsto_complexShiftCuspPullback_iff (hg i) hn hh hab (r i) (hre i n hn)).1
    ⟨L i, ?_⟩
  exact tendsto_pi_nhds.1 hL i

/-- Under the hypotheses of `exists_tendsto_complexShiftCuspVector_iff`, any limit of the
shifted vector is the vector of trailing coefficients. -/
theorem eq_meromorphicTrailingCoeffAt_of_tendsto_complexShiftCuspVector {ι : Type*}
    {g : ι → ℂ → ℂ} (hg : ∀ i, MeromorphicAt (g i) 0) {h : ℝ} (hh : 0 < h) {a b : ℝ}
    (hab : a ≤ b) {r : ι → ℂ}
    (hre : ∀ i, ∀ n : ℤ, meromorphicOrderAt (g i) 0 = n → ((n : ℂ) + r i).re = 0) {L : ι → ℂ}
    (hL : Tendsto (complexShiftCuspVector h r g) (atImInftyInStrip a b) (𝓝 L)) :
    L = fun i ↦ meromorphicTrailingCoeffAt (g i) 0 :=
  have := neBot_atImInftyInStrip hab
  tendsto_nhds_unique hL (tendsto_complexShiftCuspVector_meromorphicTrailingCoeffAt hg hh a b
    ((exists_tendsto_complexShiftCuspVector_iff hg hh hab hre).1 ⟨L, hL⟩))

end

end

end TauCeti.UpperHalfPlane
