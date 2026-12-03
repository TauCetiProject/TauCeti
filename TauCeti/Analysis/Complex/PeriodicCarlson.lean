/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A periodic form of Carlson's theorem

A `1`-periodic entire function `f` that vanishes at `0` and grows at most like
`C (1 + |Im z|) ^ K e^{σ |Im z|}` with `σ < π` on the strip `0 ≤ Re z ≤ 1` vanishes identically.
Indeed `f` vanishes at every integer, so `f z = g z sin (π z)` with `g` entire; since
`‖sin (π z)‖ ≥ e^{π |Im z|} / 4` for `|Im z| ≥ 1`, the quotient `g` is bounded on the strip, and by
periodicity of `‖g‖` on all of `ℂ`. By Liouville's theorem `g` is constant, and the decay of
`g (i y)` as `y → ∞` makes the constant `0`. This is the form of Carlson's theorem
(compare G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.8.1) used to prove
summation identities such as Dougall's bilateral sum.

## Main results

* `Complex.exists_differentiable_eq_mul_sin_pi_mul`: an entire function vanishing at every integer
  is `g z * sin (π z)` with `g` entire.
* `Complex.exp_div_four_le_norm_sin_pi_mul`, `Complex.norm_div_sin_pi_mul_le`:
  `‖sin (π z)‖ ≥ e^{π |Im z|} / 4` for `|Im z| ≥ 1`.
* `Complex.le_of_periodic_of_le_on_strip`, `Complex.norm_le_of_eq_mul_sin_pi_mul`: bounds
  transferred from a strip by periodicity, and across the integers by continuity.
* `Complex.eq_zero_of_periodic_of_norm_le`: the periodic Carlson theorem for entire functions.
* `Complex.eqOn_zero_of_periodic_of_norm_le`: the same for a function holomorphic and `1`-periodic
  on the right half-plane.

The proof is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/Identities/CarlsonTools.lean` (`CarlsonTheorem.eq_zero_of_periodic_of_bound`),
with Carlson's general theorem replaced by the argument above.
-/

public section

open Filter Set Topology
open scoped Real

namespace Complex

/-- The zeros of `sin (π z)` are the integers. -/
theorem sin_pi_mul_eq_zero_iff {z : ℂ} : sin (π * z) = 0 ↔ ∃ n : ℤ, z = n := by
  rw [sin_eq_zero_iff]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ hπ (by rw [hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- An entire function that vanishes at every integer is divisible by `sin (π z)`: it equals
`g z * sin (π z)` for an entire function `g`. -/
theorem exists_differentiable_eq_mul_sin_pi_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ n : ℤ, f n = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = g z * sin (π * z) := by
  set s : ℂ → ℂ := fun z => sin (π * z) with hs_def
  have hs : Differentiable ℂ s := (differentiable_id.const_mul _).csin
  refine ⟨fun z => if s z = 0 then deriv f z / deriv s z else f z / s z, fun z₀ => ?_,
    fun z => ?_⟩
  · by_cases h₀ : s z₀ = 0
    · obtain ⟨n, rfl⟩ := sin_pi_mul_eq_zero_iff.1 h₀
      have hball : Metric.ball (n : ℂ) 1 ∈ 𝓝 (n : ℂ) := Metric.ball_mem_nhds _ one_pos
      -- the only zero of `s` in the unit ball around `n` is `n`
      have hne : ∀ z ∈ Metric.ball (n : ℂ) 1, z ≠ n → s z ≠ 0 := by
        intro z hz hzn hsz
        obtain ⟨m, rfl⟩ := sin_pi_mul_eq_zero_iff.1 hsz
        rw [Metric.mem_ball, dist_eq_norm, ← Int.cast_sub, norm_intCast] at hz
        have : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hz)
        exact hzn (by rw [sub_eq_zero.1 this])
      have hderiv : deriv s n = π * cos (π * n) := by
        have : HasDerivAt (fun z : ℂ => sin (π * z)) (cos (π * n) * (π * 1)) n :=
          ((hasDerivAt_id (n : ℂ)).const_mul (π : ℂ)).csin
        rw [hs_def, this.deriv]
        ring
      have hcos : cos (π * n) ≠ 0 := by
        intro hc
        have := cos_sq_add_sin_sq (π * (n : ℂ))
        rw [hc, show sin (π * (n : ℂ)) = s n from rfl, h₀] at this
        norm_num at this
      have hds : ∀ z ∈ Metric.ball (n : ℂ) 1, dslope s n z ≠ 0 := by
        intro z hz
        rcases eq_or_ne z n with rfl | hzn
        · rw [dslope_same, hderiv]
          exact mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hcos
        · rw [dslope_of_ne _ hzn, slope_def_field, h₀, sub_zero]
          exact div_ne_zero (hne z hz hzn) (sub_ne_zero.2 hzn)
      have hq : DifferentiableAt ℂ (fun z => dslope f n z / dslope s n z) n :=
        (((differentiableOn_dslope hball).2 hf.differentiableOn).differentiableAt hball).div
          (((differentiableOn_dslope hball).2 hs.differentiableOn).differentiableAt hball)
          (hds n (Metric.mem_ball_self one_pos))
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [hball] with z hz
      rcases eq_or_ne z n with rfl | hzn
      · simp only [h₀, ite_true, dslope_same]
      · simp only [hne z hz hzn, ite_false, dslope_of_ne _ hzn, slope_def_field, h n, h₀,
          sub_zero]
        field_simp [sub_ne_zero.2 hzn]
    · have hev : ∀ᶠ z in 𝓝 z₀, s z ≠ 0 := hs.continuous.continuousAt.eventually_ne h₀
      refine ((hf z₀).div (hs z₀) h₀).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      simp only [hz, ite_false, Pi.div_apply]
  · by_cases hz : s z = 0
    · obtain ⟨n, rfl⟩ := sin_pi_mul_eq_zero_iff.1 hz
      rw [h n, show sin (π * (n : ℂ)) = s n from rfl, hz, mul_zero]
    · simp only [hz, ite_false, show sin (π * z) = s z from rfl, div_mul_cancel₀ _ hz]

/-- Away from the real axis `sin (π z)` grows exponentially: `‖sin (π z)‖ ≥ e^{π |Im z|} / 4`
when `|Im z| ≥ 1`. -/
theorem exp_div_four_le_norm_sin_pi_mul {z : ℂ} (hz : 1 ≤ |z.im|) :
    Real.exp (π * |z.im|) / 4 ≤ ‖sin (π * z)‖ := by
  have h1 := abs_sinh_im_le_norm_cos ((π : ℂ) / 2 - π * z)
  rw [cos_pi_div_two_sub] at h1
  have him : ((π : ℂ) / 2 - π * z).im = -(π * z.im) := by simp
  rw [him, Real.sinh_neg, abs_neg, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos] at h1
  refine le_trans ?_ h1
  set t := π * |z.im|
  have ht : 1 ≤ t := by nlinarith [Real.two_le_pi]
  have he : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hinv : Real.exp (-t) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [Real.sinh_eq]
  linarith

/-- Dividing by `sin (π z)` gains a factor `4 e^{-π |Im z|}` when `|Im z| ≥ 1`. -/
theorem norm_div_sin_pi_mul_le {z : ℂ} (hz : 1 ≤ |z.im|) (w : ℂ) :
    ‖w / sin (π * z)‖ ≤ 4 * ‖w‖ * Real.exp (-(π * |z.im|)) := by
  have hsin := exp_div_four_le_norm_sin_pi_mul hz
  rw [norm_div, Real.exp_neg]
  calc ‖w‖ / ‖sin (π * z)‖ ≤ ‖w‖ / (Real.exp (π * |z.im|) / 4) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsin
    _ = _ := by field_simp

/-- The polynomially modulated exponential `(1 + t) ^ K e^{-b t}` tends to `0` as `t → ∞`,
for `0 < b`. -/
theorem tendsto_one_add_rpow_mul_exp_neg_mul_atTop_nhds_zero (K : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => (1 + t) ^ K * Real.exp (-(b * t))) atTop (𝓝 0) := by
  have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K b hb).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_id)).mul_const (Real.exp b)
  rw [zero_mul] at this
  refine this.congr fun t => ?_
  simp only [Function.comp, id, mul_assoc, ← Real.exp_add]
  ring_nf

/-- A `1`-periodic real function on `ℂ` that is bounded by `M` on the strip `0 ≤ Re z ≤ 1` is
bounded by `M` everywhere. -/
theorem le_of_periodic_of_le_on_strip {q : ℂ → ℝ} (hq : Function.Periodic q 1) {M : ℝ}
    (hM : ∀ z : ℂ, z.re ∈ Icc 0 1 → q z ≤ M) (z : ℂ) : q z ≤ M := by
  rw [← hq.sub_int_mul_eq ⌊z.re⌋]
  refine hM _ ?_
  simp only [mul_one, sub_re, intCast_re]
  exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩

/-- If `f z = g z * sin (π z)` with `g` continuous and `‖f z / sin (π z)‖ ≤ B` for all `z`, then
`‖g z‖ ≤ B` for all `z`: the bound holds off the integers, which are nowhere dense. -/
theorem norm_le_of_eq_mul_sin_pi_mul {f g : ℂ → ℂ} (hg : Continuous g)
    (hfg : ∀ z, f z = g z * sin (π * z)) {B : ℝ} (hB : ∀ z, ‖f z / sin (π * z)‖ ≤ B) (z : ℂ) :
    ‖g z‖ ≤ B := by
  have hclosed :=
    isClosed_le (continuous_norm.comp hg) (continuous_const : Continuous fun _ : ℂ => B)
  have hsub : integerComplement ⊆ {z | ‖g z‖ ≤ B} := fun z hz => by
    have hs : sin (π * z) ≠ 0 := fun h => by
      obtain ⟨n, rfl⟩ := sin_pi_mul_eq_zero_iff.1 h
      exact hz ⟨n, rfl⟩
    simpa [hfg z, mul_div_cancel_right₀ _ hs] using hB z
  exact hclosed.closure_subset_iff.2 hsub (dense_integerComplement.closure_eq ▸ mem_univ z)

/-- **Carlson's theorem for periodic entire functions.** A `1`-periodic entire function that
vanishes at `0` and satisfies `‖f z‖ ≤ C (1 + |Im z|) ^ K e^{σ |Im z|}` with `σ < π` on the strip
`0 ≤ Re z ≤ 1`, for `|Im z| ≥ T`, vanishes identically. -/
theorem eq_zero_of_periodic_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f 1) (h0 : f 0 = 0) {C K T σ : ℝ} (hσ : σ < π)
    (hb : ∀ z : ℂ, z.re ∈ Icc 0 1 → T ≤ |z.im| →
      ‖f z‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (σ * |z.im|)) : f = 0 := by
  obtain ⟨g, hg, hfg⟩ := exists_differentiable_eq_mul_sin_pi_mul hf
    fun n => by simpa using (hper.int_mul_eq n).trans h0
  set ρ : ℝ → ℝ := fun t => (1 + t) ^ K * Real.exp (-((π - σ) * t))
  have hdecay : Tendsto ρ atTop (𝓝 0) :=
    tendsto_one_add_rpow_mul_exp_neg_mul_atTop_nhds_zero K (by linarith)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hdecay.eventually (ge_mem_nhds one_pos))
  set T₂ := max (max T 1) T₁
  -- the quotient `f / sin (π ·)` on the strip, for large imaginary part
  have hfar : ∀ z : ℂ, z.re ∈ Icc 0 1 → T₂ ≤ |z.im| →
      ‖f z / sin (π * z)‖ ≤ 4 * |C| * ρ |z.im| := by
    intro z hz hT
    have hfz : ‖f z‖ ≤ |C| * (1 + |z.im|) ^ K * Real.exp (σ * |z.im|) :=
      (hb z hz ((le_max_left T 1).trans ((le_max_left _ _).trans hT))).trans
        (by gcongr; exact le_abs_self C)
    refine (norm_div_sin_pi_mul_le ((le_max_right T 1).trans ((le_max_left _ _).trans hT))
      _).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfz (by norm_num))
        (Real.exp_pos _).le).trans_eq ?_)
    simp only [ρ, mul_assoc, ← Real.exp_add]
    ring_nf
  obtain ⟨M, hM⟩ := (Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
      (Metric.isBounded_Icc (0 : ℝ) 1 |>.reProdIm (Metric.isBounded_Icc (-T₂) T₂))
    ).exists_bound_of_continuousOn hg.continuous.continuousOn
  -- `‖f / sin (π ·)‖` is `1`-periodic and bounded on the strip, hence everywhere
  have hbound : ∀ z, ‖f z / sin (π * z)‖ ≤ max (4 * |C|) M := by
    refine le_of_periodic_of_le_on_strip (fun z => by
      simp only [mul_add, mul_one, sin_add_pi, hper z, div_neg, norm_neg]) fun w hw => ?_
    rcases le_or_gt T₂ |w.im| with hT | hT
    · calc ‖f w / sin (π * w)‖ ≤ 4 * |C| * ρ |w.im| := hfar w hw hT
        _ ≤ 4 * |C| * 1 := by gcongr; exact hT₁ _ ((le_max_right _ _).trans hT)
        _ ≤ max (4 * |C|) M := by rw [mul_one]; exact le_max_left _ _
    · refine le_trans ?_ ((hM w ⟨hw, abs_le.1 hT.le⟩).trans (le_max_right _ _))
      by_cases hz : sin (π * w) = 0
      · simp [hz]
      · rw [hfg w, mul_div_cancel_right₀ _ hz]
  -- `g` is bounded, hence constant by Liouville's theorem
  have hgb := norm_le_of_eq_mul_sin_pi_mul hg.continuous hfg hbound
  have hconst : ∀ z, g z = g 0 := fun z => hg.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨_, by rintro _ ⟨w, rfl⟩; exact hgb w⟩) z 0
  -- the constant is `0`, by the decay of `g (i y)`
  have hg0 : ‖g 0‖ ≤ 0 := by
    refine ge_of_tendsto (by simpa using hdecay.const_mul (4 * |C|)) ?_
    filter_upwards [eventually_ge_atTop T₂] with y hy
    have hy1 : 1 ≤ y := (le_max_right T 1).trans ((le_max_left _ _).trans hy)
    have hyI : |((y : ℂ) * I).im| = y := by simp [abs_of_nonneg (zero_le_one.trans hy1)]
    have hs : sin (π * ((y : ℂ) * I)) ≠ 0 := norm_ne_zero_iff.1 (ne_of_gt (lt_of_lt_of_le
      (by positivity) (exp_div_four_le_norm_sin_pi_mul (by rw [hyI]; exact hy1))))
    have := hfar ((y : ℂ) * I) (by simp) (by rw [hyI]; exact hy)
    rwa [hfg, mul_div_cancel_right₀ _ hs, hconst, hyI] at this
  funext z
  rw [hfg z, hconst z, norm_le_zero_iff.1 hg0, zero_mul, Pi.zero_apply]

/-- A function that is `1`-periodic on the right half-plane takes the same value at `z + j` and
`z + k` for natural numbers `j, k` with both points in the half-plane. -/
theorem apply_add_natCast_eq_of_periodicOn_re_pos {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, 0 < z.re → f (z + 1) = f z) (z : ℂ) (j k : ℕ) (hj : 0 < (z + j).re)
    (hk : 0 < (z + k).re) : f (z + j) = f (z + k) := by
  have hnat : ∀ w : ℂ, 0 < w.re → ∀ i : ℕ, f (w + i) = f w := by
    intro w hw i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, ← add_assoc, hper _ (by rw [add_re, natCast_re]; positivity), ih]
  rcases le_total j k with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, ← add_assoc, hnat _ hj]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, ← add_assoc, hnat _ hk]

/-- **Carlson's theorem for functions periodic on the right half-plane.** A function holomorphic
on `0 < Re z`, `1`-periodic there, vanishing at `1`, and satisfying
`‖f z‖ ≤ C (1 + |Im z|) ^ K e^{σ |Im z|}` with `σ < π` on the strip `1 ≤ Re z ≤ 2` for
`|Im z| ≥ T`, vanishes on the right half-plane. -/
theorem eqOn_zero_of_periodic_of_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re})
    (hper : ∀ z : ℂ, 0 < z.re → f (z + 1) = f z) (h1 : f 1 = 0) {C K T σ : ℝ} (hσ : σ < π)
    (hb : ∀ z : ℂ, z.re ∈ Icc 1 2 → T ≤ |z.im| →
      ‖f z‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (σ * |z.im|)) :
    EqOn f 0 {z | 0 < z.re} := by
  have hshift := apply_add_natCast_eq_of_periodicOn_re_pos hper
  -- the periodic extension of `f` to the whole plane
  set N : ℂ → ℕ := fun z => ⌊|z.re|⌋₊ + 1
  have hN : ∀ z, 0 < (z + N z).re := fun z => by
    simp only [add_re, natCast_re, N, Nat.cast_add, Nat.cast_one, one_re]
    linarith [Nat.lt_floor_add_one |z.re|, neg_abs_le z.re]
  set F : ℂ → ℂ := fun z => f (z + N z)
  have hF : ∀ (z : ℂ) (k : ℕ), 0 < (z + k).re → F z = f (z + k) :=
    fun z k hk => hshift z _ _ (hN z) hk
  have hFd : Differentiable ℂ F := by
    intro z₀
    set k : ℕ := N z₀ + 1
    have h₀ : 0 < (z₀ + (k : ℂ)).re := by
      have := hN z₀
      rw [add_re, natCast_re] at this ⊢
      simp only [k]
      push_cast
      linarith
    have hev : ∀ᶠ z in 𝓝 z₀, 0 < (z + (k : ℂ)).re :=
      continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun z : ℂ => (z + (k : ℂ)).re).continuousAt h₀
    have hd : DifferentiableAt ℂ (fun z => f (z + k)) z₀ :=
      (hf.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h₀)).comp z₀
        (differentiableAt_id.add_const _)
    exact hd.congr_of_eventuallyEq (hev.mono fun z hz => hF z _ hz)
  have hFper : Function.Periodic F 1 := fun z => by
    have h₁ := hN z
    rw [hF (z + 1) (N z) (by simp only [add_re, one_re] at h₁ ⊢; linarith),
      hF z (N z + 1) (by push_cast; simp only [add_re, one_re] at h₁ ⊢; linarith)]
    push_cast
    ring_nf
  have hF0 : F 0 = 0 := by
    rw [hF 0 1 (by simp)]
    simpa using h1
  have hFb : ∀ z : ℂ, z.re ∈ Icc 0 1 → T ≤ |z.im| →
      ‖F z‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (σ * |z.im|) := by
    intro z hz hT
    rw [hF z 1 (by rw [add_re, natCast_re, Nat.cast_one]; linarith [hz.1])]
    simpa using hb (z + 1) ⟨by rw [add_re, one_re]; linarith [hz.1],
      by rw [add_re, one_re]; linarith [hz.2]⟩ (by simpa using hT)
  have hzero := eq_zero_of_periodic_of_norm_le hFd hFper hF0 hσ hFb
  intro z hz
  have := hF z 0 (by simpa using hz)
  rw [Nat.cast_zero, add_zero] at this
  rw [← this, hzero]

end Complex
