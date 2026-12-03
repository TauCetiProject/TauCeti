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
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A periodic form of Carlson's theorem

A `1`-periodic entire function `f` that vanishes at `0` and grows at most like
`C (1 + |Im z|) ^ K e^{σ |Im z|}` with `σ < 2π` on the strip `0 ≤ Re z ≤ 1` vanishes identically.
Indeed `f e^{2πiz}` is `1`-periodic and tends to `0` at `i∞`, so by its `q`-expansion
(`Function.Periodic.exp_decay_of_zero_at_inf`) it is `O(e^{-2π Im z})`, and `f` is bounded near
`i∞`; likewise near `-i∞`. By periodicity `f` is bounded on `ℂ`, so it is constant by
Liouville's theorem, and the constant is `f 0 = 0`. The bound `σ < 2π` is sharp, as `sin (2πz)`
shows. This is the form of Carlson's theorem (compare G. E. Andrews, R. Askey and R. Roy, *Special
Functions*, Theorem 2.8.1) used to prove summation identities such as Dougall's bilateral sum.

## Main results

* `Complex.le_of_periodic_of_le_on_strip`: bounds transferred from a strip by periodicity.
* `Complex.exists_norm_le_of_periodic_of_norm_le`: a `1`-periodic entire function of growth
  less than `e^{2π Im z}` at `i∞` is bounded near `i∞`.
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

/-- **Boundedness at `i∞`.** A `1`-periodic entire function satisfying
`‖f z‖ ≤ C (1 + Im z) ^ K e^{σ Im z}` with `σ < 2π` on the strip `0 ≤ Re z ≤ 1` for `Im z ≥ T`
is bounded on a half-plane `Im z ≥ T'`. -/
theorem exists_norm_le_of_periodic_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f 1) {C K T σ : ℝ} (hσ : σ < 2 * π)
    (hb : ∀ z : ℂ, z.re ∈ Icc 0 1 → T ≤ z.im →
      ‖f z‖ ≤ C * (1 + z.im) ^ K * Real.exp (σ * z.im)) :
    ∃ B T' : ℝ, ∀ z : ℂ, T' ≤ z.im → ‖f z‖ ≤ B := by
  -- `g = f e^{2πiz}` is `1`-periodic and tends to `0` at `i∞`
  set g : ℂ → ℂ := fun z => f z * exp (2 * π * I * z)
  have hnorm (z : ℂ) : ‖g z‖ = ‖f z‖ * Real.exp (-2 * π * z.im) := by
    simp [g, norm_exp]
  have hgper : Function.Periodic g 1 := fun z => by
    simp only [g, hper z, mul_add, mul_one, exp_add, exp_two_pi_mul_I]
  have hdecay := tendsto_one_add_rpow_mul_exp_neg_mul_atTop_nhds_zero K
    (b := 2 * π - σ) (by linarith)
  have hzero : Tendsto g (comap im atTop) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hdecay.comp tendsto_comap).const_mul |C|)
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (max T 0))] with z hz
    have hw := hgper.sub_int_mul_eq (n := ⌊z.re⌋) (x := z)
    have hre : (z - ⌊z.re⌋ * 1).re ∈ Icc 0 1 := by
      simp only [mul_one, sub_re, intCast_re]
      exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩
    have him : (z - ⌊z.re⌋ * 1).im = z.im := by simp
    rw [← hw, hnorm, him]
    have hfz := hb _ hre (him ▸ (le_max_left _ _).trans hz)
    rw [him] at hfz
    calc ‖f (z - ⌊z.re⌋ * 1)‖ * Real.exp (-2 * π * z.im)
        ≤ |C| * (1 + z.im) ^ K * Real.exp (σ * z.im) * Real.exp (-2 * π * z.im) := by
          refine mul_le_mul_of_nonneg_right (hfz.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
            (Real.rpow_nonneg (by linarith [(le_max_right T 0).trans hz]) K)) (Real.exp_pos _).le
      _ = |C| * ((fun t => (1 + t) ^ K * Real.exp (-((2 * π - σ) * t))) ∘ im) z := by
          simp only [Function.comp, mul_assoc, ← Real.exp_add]
          ring_nf
  -- by the `q`-expansion, `g = O(e^{-2π Im z})`, so `f` is bounded
  obtain ⟨c, hc⟩ := (hgper.exp_decay_of_zero_at_inf one_pos
    (Eventually.of_forall fun z => (hf z).mul (by fun_prop)) hzero).bound
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (eventually_comap.1 hc)
  refine ⟨c, T', fun z hz => ?_⟩
  have h := hT' _ hz z rfl
  rw [hnorm, div_one, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact le_of_mul_le_mul_right h (Real.exp_pos _)

/-- **Carlson's theorem for periodic entire functions.** A `1`-periodic entire function that
vanishes at `0` and satisfies `‖f z‖ ≤ C (1 + |Im z|) ^ K e^{σ |Im z|}` with `σ < 2π` on the
strip `0 ≤ Re z ≤ 1`, for `|Im z| ≥ T`, vanishes identically. -/
theorem eq_zero_of_periodic_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : Function.Periodic f 1) (h0 : f 0 = 0) {C K T σ : ℝ} (hσ : σ < 2 * π)
    (hb : ∀ z : ℂ, z.re ∈ Icc 0 1 → T ≤ |z.im| →
      ‖f z‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (σ * |z.im|)) : f = 0 := by
  -- `f` is bounded near `i∞` and, through `z ↦ f (-z)`, near `-i∞`
  obtain ⟨B₁, T₁, h₁⟩ := exists_norm_le_of_periodic_of_norm_le hf hper hσ (T := max T 0)
    fun z hz hT => by
      have hT0 : 0 ≤ z.im := (le_max_right _ _).trans hT
      simpa [abs_of_nonneg hT0] using
        hb z hz (by rw [abs_of_nonneg hT0]; exact (le_max_left _ _).trans hT)
  obtain ⟨B₂, T₂, h₂⟩ := exists_norm_le_of_periodic_of_norm_le (f := fun z => f (-z))
    (hf.comp differentiable_neg) (fun z => by
      simpa [show -(z + 1) = -z - 1 by ring] using hper.sub_eq (-z))
    hσ (T := max T 0) fun z hz hT => by
      have hT0 : 0 ≤ z.im := (le_max_right _ _).trans hT
      have hre : (1 - z).re ∈ Icc 0 1 := by
        simp only [sub_re, one_re]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have him : |(1 - z).im| = z.im := by simp [abs_of_nonneg hT0]
      have h := hb (1 - z) hre (him ▸ (le_max_left _ _).trans hT)
      rw [him, show 1 - z = -z + 1 by ring, hper] at h
      exact h
  -- on the rest of the strip `f` is bounded by compactness
  obtain ⟨M, hM⟩ := (Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
      (Metric.isBounded_Icc (0 : ℝ) 1 |>.reProdIm (Metric.isBounded_Icc (-T₂) T₁))
    ).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hbound : ∀ z, ‖f z‖ ≤ max (max B₁ B₂) M := by
    refine le_of_periodic_of_le_on_strip (fun z => by simp only [hper z]) fun w hw => ?_
    rcases le_or_gt T₁ w.im with h | h
    · exact (h₁ w h).trans ((le_max_left _ _).trans (le_max_left _ _))
    rcases le_or_gt T₂ (-w).im with h' | h'
    · simpa using (h₂ (-w) h').trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [neg_im] at h'
      exact (hM w ⟨hw, by linarith, h.le⟩).trans (le_max_right _ _)
  -- so `f` is constant by Liouville's theorem, and the constant is `f 0 = 0`
  funext z
  rw [hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
    ⟨_, by rintro _ ⟨w, rfl⟩; exact hbound w⟩) z 0, h0, Pi.zero_apply]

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
`‖f z‖ ≤ C (1 + |Im z|) ^ K e^{σ |Im z|}` with `σ < 2π` on the strip `1 ≤ Re z ≤ 2` for
`|Im z| ≥ T`, vanishes on the right half-plane. -/
theorem eqOn_zero_of_periodic_of_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re})
    (hper : ∀ z : ℂ, 0 < z.re → f (z + 1) = f z) (h1 : f 1 = 0) {C K T σ : ℝ}
    (hσ : σ < 2 * π)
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
