/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.SquaredBessel.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.Exponential
import TauCeti.MeasureTheory.Measure.WithDensity.Trim
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Probability.Process.Version

/-!
# The martingale problem for the squared Bessel law

Let `Z` be a process on the levels `h ≤ T` that is almost surely continuous, nonnegative and square
integrable, and starts at `x`. If `N h = Z h - x - δ h` and `N h ^ 2 - 4 ∫₀ʰ Z` are martingales
relative to the past of `Z`, then `Z` has the squared Bessel law of dimension `δ` from `x`. In other
words, the drift `δ` and the bracket `4 ∫ Z` of `Z` determine its law. This is how a process is
recognized as squared Bessel when no driving Brownian motion is at hand, for instance a Brownian
local time read as a function of the level.

The martingale property is stated without a filtration, as the vanishing of the integrals of the
increments against the bounded measurable functionals of the path up to their starting level. No
sign condition on `δ` or `x` is needed.

## Main results

* `TauCeti.Probability.isBESQLaw_of_martingaleProblem`: the martingale problem implies the squared
  Bessel law.
* `TauCeti.Probability.not_isBESQLaw_const_add_mul`: the deterministic process `x + δ h`, which has
  the right drift but no bracket, does not have the squared Bessel law.

## Proof outline

Fix a horizon `b`, a level `a ≤ b` and `λ > 0`. The function `φ r = λ / (1 + 2 λ (b - r))` solves
`φ' = 2 φ²`, and `ℓ r = -log (1 + 2 λ (b - r)) / 2` is a primitive of it. The Laplace identity on
`[a, b]` says that `w r = E[exp (-φ r Z r + δ ℓ r); S]` takes the same value at `a` and at `b`, for
every event `S` of the past of `a`. The proof shows that `w` has right derivative zero.

For a constant `c ≥ 0` the exponential local martingale of `N`
(`MeasureTheory.StronglyAdapted.tfae_locally_martingale_exp`) is bounded, because `Z ≥ 0`, hence is
a martingale. With `c = φ s` it rewrites `w s` as an expectation at a time `t > s`, and `w t - w s`
becomes the expectation of a difference of two exponentials at the same time. Along a continuous
path their exponents agree to first order as `t` decreases to `s`, by the choice of `φ` and `ℓ`, and
Doob's `L²` maximal inequality dominates the difference quotients. So no Itô formula with a
time-dependent function is needed.

## References

* Peter Mörters and Yuval Peres, *Brownian Motion*, Cambridge University Press, 2010, Chapter 6.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter XI, §1.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The characteristic of the Laplace exponent -/

/-- The function `r ↦ λ / (1 + 2 λ (b - r))` solves `φ' = 2 φ²`. -/
private theorem hasDerivAt_div {l b r : ℝ} (hr : 1 + 2 * l * (b - r) ≠ 0) :
    HasDerivAt (fun r ↦ l / (1 + 2 * l * (b - r))) (2 * (l / (1 + 2 * l * (b - r))) ^ 2) r := by
  have h : HasDerivAt (fun r ↦ 1 + 2 * l * (b - r)) (-(2 * l)) r := by
    simpa using (((hasDerivAt_id r).const_sub b).const_mul (2 * l)).const_add 1
  convert (hasDerivAt_const r l).div h hr using 1
  field_simp
  ring

/-- The function `r ↦ -log (1 + 2 λ (b - r)) / 2` is a primitive of `λ / (1 + 2 λ (b - r))`. -/
private theorem hasDerivAt_neg_log_div {l b r : ℝ} (hr : 1 + 2 * l * (b - r) ≠ 0) :
    HasDerivAt (fun r ↦ -(Real.log (1 + 2 * l * (b - r)) / 2)) (l / (1 + 2 * l * (b - r))) r := by
  have h : HasDerivAt (fun r ↦ 1 + 2 * l * (b - r)) (-(2 * l)) r := by
    simpa using (((hasDerivAt_id r).const_sub b).const_mul (2 * l)).const_add 1
  convert ((h.log hr).div_const 2).neg using 1
  field_simp

/-- The difference, divided by `t - s`, of the exponents `-φ t y t + δ ℓ t` and
`-φ s y t - 2 (φ s)² ∫ₛᵗ y + φ s δ (t - s) + δ ℓ s` along a path `y`. -/
private def exponentError (φ ℓ : ℝ → ℝ) (δ s : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(slope φ s t * y t) + 2 * φ s ^ 2 * slope (fun t ↦ ∫ r in s..t, y r) s t +
    δ * slope ℓ s t - φ s * δ

/-- If `φ' = 2 φ²` and `ℓ' = φ` at `s`, then the exponents compared by `exponentError` agree to
first order as `t` decreases to `s`. -/
private theorem tendsto_exponentError {φ ℓ y : ℝ → ℝ} {s : ℝ} (δ : ℝ)
    (hφ : HasDerivAt φ (2 * φ s ^ 2) s) (hℓ : HasDerivAt ℓ (φ s) s) (hy : Continuous y) :
    Tendsto (exponentError φ ℓ δ s y) (𝓝[>] s) (𝓝 0) := by
  have hsl {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' s) :
      Tendsto (slope f s) (𝓝[>] s) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono s fun _ ↦ ne_of_gt)
  have h1 := (hsl hφ).mul (hy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s)))
  have h2 := (hsl (hy.integral_hasStrictDerivAt s s).hasDerivAt).const_mul (2 * φ s ^ 2)
  have h3 := (hsl hℓ).const_mul δ
  have h4 := ((h1.neg.add h2).add h3).sub_const (φ s * δ)
  rwa [show -(2 * φ s ^ 2 * y s) + 2 * φ s ^ 2 * y s + δ * φ s - φ s * δ = 0 by ring] at h4

/-- A bound of `exponentError` along a path with values in `[0, d]`. -/
private theorem abs_exponentError_le {φ ℓ y : ℝ → ℝ} {δ s t d : ℝ} (hst : s < t)
    (hy : ∀ r, 0 ≤ y r) (hyd : ∀ r ≤ t, y r ≤ d) :
    |exponentError φ ℓ δ s y t| ≤
      |slope φ s t| * d + 2 * φ s ^ 2 * d + |δ| * |slope ℓ s t| + |φ s * δ| := by
  have ht0 : 0 < t - s := sub_pos.2 hst
  have hI : |slope (fun t ↦ ∫ r in s..t, y r) s t| ≤ d := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := d)
      (f := y) fun r hr ↦ by
        rw [uIoc_of_le hst.le] at hr
        rw [Real.norm_of_nonneg (hy r)]
        exact hyd r hr.2
    rw [Real.norm_eq_abs, abs_of_pos ht0] at this
    rwa [slope_def_field, intervalIntegral.integral_same, sub_zero, abs_div, abs_of_pos ht0,
      div_le_iff₀ ht0]
  refine (abs_sub _ _).trans (add_le_add_left ((abs_add_three _ _ _).trans ?_) _)
  rw [abs_neg, abs_mul, abs_mul (2 * φ s ^ 2), abs_mul δ, abs_of_nonneg (hy t),
    abs_of_nonneg (by positivity : 0 ≤ 2 * φ s ^ 2)]
  gcongr
  exact hyd t le_rfl

/-- The exponentials of the two exponents compared by `exponentError`, along a nonnegative path. -/
private theorem abs_exp_sub_exp_le_abs_exponentError {φ ℓ y : ℝ → ℝ} {δ s t b C : ℝ} (hst : s < t)
    (htb : t - s ≤ b) (hy : ∀ r, 0 ≤ y r) (hφs : 0 ≤ φ s) (hφt : 0 ≤ φ t) (hCs : δ * ℓ s ≤ C)
    (hCt : δ * ℓ t ≤ C) :
    |Real.exp (-(φ t * y t) + δ * ℓ t) - Real.exp (-(φ s * y t) -
        2 * φ s ^ 2 * (∫ r in s..t, y r) + φ s * δ * (t - s) + δ * ℓ s)| ≤
      Real.exp (C + |φ s * δ| * b) * |exponentError φ ℓ δ s y t| * (t - s) := by
  have ht0 : 0 < t - s := sub_pos.2 hst
  have h1 := mul_nonneg hφt (hy t)
  have h2 := mul_nonneg hφs (hy t)
  have h3 : 0 ≤ 2 * φ s ^ 2 * ∫ r in s..t, y r :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hst.le fun r _ ↦ hy r)
  have h4 : φ s * δ * (t - s) ≤ |φ s * δ| * b :=
    mul_le_mul (le_abs_self _) htb ht0.le (abs_nonneg _)
  have h5 : 0 ≤ |φ s * δ| * b := mul_nonneg (abs_nonneg _) (ht0.le.trans htb)
  have h6 : -(φ t * y t) + δ * ℓ t - (-(φ s * y t) - 2 * φ s ^ 2 * (∫ r in s..t, y r) +
      φ s * δ * (t - s) + δ * ℓ s) = (t - s) * exponentError φ ℓ δ s y t := by
    simp only [exponentError, slope_def_field, intervalIntegral.integral_same]
    field_simp
    ring
  refine (Real.abs_exp_sub_exp_le (M := C + |φ s * δ| * b) (by linarith) (by linarith)).trans_eq ?_
  rw [h6, abs_mul (t - s), abs_of_pos ht0]
  ring

/-! ### Solutions relative to a filtration -/

section Filtration

variable {F : Filtration ℝ≥0 mΩ} {δ x : ℝ} {b : ℝ≥0} {Y : ℝ≥0 → Ω → ℝ}

/-- The martingale problem on the horizon `b`, for a process `Y` whose paths are all continuous and
nonnegative: the compensated process `Y t - x - δ t` and its square minus `4 ∫₀ᵗ Y`, both stopped at
`b`, are martingales. -/
private structure IsStoppedSolution (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (δ x : ℝ) (b : ℝ≥0)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted F Y
  continuous : ∀ ω, Continuous (Y · ω)
  nonneg : ∀ t ω, 0 ≤ Y t ω
  martingale : Martingale (fun t ω ↦ Y (min t b) ω - x - δ * (min t b : ℝ≥0)) F P
  martingale_sq : Martingale (fun t ω ↦ (Y (min t b) ω - x - δ * (min t b : ℝ≥0)) ^ 2 -
    4 * ∫ s in (0 : ℝ)..(min t b : ℝ≥0), Y s.toNNReal ω) F P

/-- By Doob's `L²` maximal inequality, a process whose compensated version is a martingale, square
integrable at the horizon, is dominated by an integrable random variable up to the horizon. -/
private theorem exists_integrable_forall_le [IsFiniteMeasure P] (hYc : ∀ ω, Continuous (Y · ω))
    (hM : Martingale (fun t ω ↦ Y (min t b) ω - x - δ * (min t b : ℝ≥0)) F P)
    (hY2 : MemLp (Y b) 2 P) :
    ∃ D : Ω → ℝ, Integrable D P ∧ ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω := by
  set M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y (min t b) ω - x - δ * (min t b : ℝ≥0)
  have hMc (ω : Ω) : Continuous (M · ω) := by
    have := hYc ω
    fun_prop
  have hMb : MemLp (M b) 2 P := by
    simp only [M, min_self]
    exact (hY2.sub (memLp_const x)).sub (memLp_const (δ * b))
  have hS := (hM.memLp_toReal_iSup_eNorm (T := b)
    (.of_forall fun ω t _ ↦ (hMc ω).continuousWithinAt) (by norm_num) (by norm_num) hMb).integrable
    (by norm_num)
  refine ⟨fun ω ↦ (⨆ t ≤ b, ‖M t ω‖ₑ).toReal + (|x| + |δ| * b), hS.add (integrable_const _),
    fun ω t ht ↦ ?_⟩
  -- the path is bounded on the compact interval, so its supremum is finite
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := b)).exists_bound_of_continuousOn
    (hMc ω).continuousOn
  have hfin : ⨆ t ≤ b, ‖M t ω‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top
      (iSup₂_le fun s hs ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC s ⟨bot_le, hs⟩)
  have h1 : M t ω ≤ (⨆ t ≤ b, ‖M t ω‖ₑ).toReal := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono hfin (le_iSup₂ (f := fun s (_ : s ≤ b) ↦ ‖M s ω‖ₑ) t ht)
  have h2 : δ * t ≤ |δ| * b := by
    have : (t : ℝ) ≤ b := by exact_mod_cast ht
    exact mul_le_mul (le_abs_self δ) this t.coe_nonneg (abs_nonneg δ)
  simp only [M, min_eq_left ht] at h1
  linarith [le_abs_self x]

namespace IsStoppedSolution

/-- The path of a solution, read on the real line, is continuous. -/
private theorem continuous_toNNReal (h : IsStoppedSolution F P δ x b Y) (ω : Ω) :
    Continuous fun s : ℝ ↦ Y s.toNNReal ω :=
  (h.continuous ω).comp continuous_real_toNNReal

/-- The time integral of a solution, stopped at the horizon, is adapted. -/
private theorem adapted_integral (h : IsStoppedSolution F P δ x b Y) :
    StronglyAdapted F fun t ω ↦ 4 * ∫ s in (0 : ℝ)..(min t b : ℝ≥0), Y s.toNNReal ω := fun t ↦ by
  simpa [Pi.sub_def] using
    ((h.martingale.stronglyMeasurable t).pow 2).sub (h.martingale_sq.stronglyMeasurable t)

/-- The time integral of a solution is nondecreasing. -/
private theorem integral_mono (h : IsStoppedSolution F P δ x b Y) (ω : Ω) {s t : ℝ≥0}
    (hst : s ≤ t) : ∫ r in (0 : ℝ)..s, Y r.toNNReal ω ≤ ∫ r in (0 : ℝ)..t, Y r.toNNReal ω :=
  intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg (NNReal.coe_le_coe.2 hst)
    (.of_forall fun _ ↦ h.nonneg _ ω) ((h.continuous_toNNReal ω).intervalIntegrable _ _)

/-- The exponential martingale of a solution. It is a true martingale because `Y` and its time
integral are nonnegative, so that the exponential is bounded. -/
private theorem martingale_exp [IsFiniteMeasure P] (h : IsStoppedSolution F P δ x b Y) {c : ℝ}
    (hc : 0 ≤ c) :
    Martingale (fun t ω ↦ Real.exp (-c * (Y (min t b) ω - x - δ * (min t b : ℝ≥0)) -
      (-c) ^ 2 / 2 * (4 * ∫ s in (0 : ℝ)..(min t b : ℝ≥0), Y s.toNNReal ω))) F P := by
  have hMa := h.martingale.stronglyAdapted
  have hAa := h.adapted_integral
  have htfae := (hMa.tfae_locally_martingale_exp (P := P) hAa
    (.of_forall fun ω ↦ by have := h.continuous ω; fun_prop)
    (.of_forall fun ω ↦ by
      exact ((intervalIntegral.continuous_primitive
        (fun a b ↦ (h.continuous_toNNReal ω).intervalIntegrable a b) 0).comp
          (NNReal.continuous_coe.comp (continuous_id.min continuous_const))).const_mul 4)
    (.of_forall fun ω s t hst ↦ mul_le_mul_of_nonneg_left
      (h.integral_mono ω (min_le_min_right b hst)) (by norm_num))).out 1 3
  have hloc := htfae.1 ⟨.of_prop h.martingale, .of_prop h.martingale_sq⟩ (-c)
  refine StronglyAdapted.martingale_of_locally_martingale_of_bounded (fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (((hMa t).const_mul _).sub ((hAa t).const_mul _))) hloc
    fun _ ↦ ⟨Real.exp (c * (|x| + |δ| * b)), .of_forall fun ω t _ ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  have h0 := h.integral_mono ω (zero_le (a := min t b))
  rw [NNReal.coe_zero, intervalIntegral.integral_same] at h0
  have h1 : δ * (min t b : ℝ≥0) ≤ |δ| * b :=
    mul_le_mul (le_abs_self δ) (NNReal.coe_le_coe.2 (min_le_right t b)) (NNReal.coe_nonneg _)
      (abs_nonneg δ)
  have h2 : c * (x + δ * (min t b : ℝ≥0) - Y (min t b) ω) ≤ c * (|x| + |δ| * b) := by
    gcongr
    linarith [le_abs_self x, h.nonneg (min t b) ω]
  nlinarith [mul_nonneg (sq_nonneg c) h0]

/-- The Laplace functional of a solution over a time interval, corrected by the time integral of
the solution, against an event of the past. -/
private theorem setIntegral_exp_eq [IsFiniteMeasure P] (h : IsStoppedSolution F P δ x b Y) {c : ℝ}
    (hc : 0 ≤ c) {s t : ℝ≥0} (hst : s ≤ t) (htb : t ≤ b) {S : Set Ω} (hS : MeasurableSet[F s] S) :
    ∫ ω in S, Real.exp (-(c * Y t ω) - 2 * c ^ 2 * (∫ r in (s : ℝ)..t, Y r.toNNReal ω) +
      c * δ * (t - s)) ∂P = ∫ ω in S, Real.exp (-(c * Y s ω)) ∂P := by
  have hE := h.martingale_exp hc
  set E : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-c * (Y (min t b) ω - x - δ * (min t b : ℝ≥0)) -
      (-c) ^ 2 / 2 * (4 * ∫ s in (0 : ℝ)..(min t b : ℝ≥0), Y s.toNNReal ω))
  let W : Ω → ℝ := fun ω ↦ Real.exp (-(c * x) - c * δ * s +
    c ^ 2 / 2 * (4 * ∫ r in (0 : ℝ)..(min s b : ℝ≥0), Y r.toNNReal ω))
  have hW : StronglyMeasurable[F s] W := Real.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_const.add ((h.adapted_integral s).const_mul _))
  -- the multiplier `W` of the past turns the exponential martingale into the two integrands
  have hWt : W * E t = fun ω ↦ Real.exp (-(c * Y t ω) -
      2 * c ^ 2 * (∫ r in (s : ℝ)..t, Y r.toNNReal ω) + c * δ * (t - s)) := by
    ext ω
    simp only [W, E, Pi.mul_apply, min_eq_left htb, min_eq_left (hst.trans htb), ← Real.exp_add]
    rw [← intervalIntegral.integral_interval_sub_left
      ((h.continuous_toNNReal ω).intervalIntegrable 0 t)
      ((h.continuous_toNNReal ω).intervalIntegrable 0 s)]
    ring_nf
  have hWs : W * E s = fun ω ↦ Real.exp (-(c * Y s ω)) := by
    ext ω
    simp only [W, E, Pi.mul_apply, min_eq_left (hst.trans htb), ← Real.exp_add]
    ring_nf
  have hint : Integrable (W * E t) P := by
    refine .of_bound ((hW.mono (F.le s)).mul (hE.stronglyMeasurable t |>.mono (F.le t))
      ).aestronglyMeasurable (Real.exp (c * δ * (t - s))) (.of_forall fun ω ↦ ?_)
    rw [hWt, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have h1 := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.2 hst)
      fun r _ ↦ h.nonneg r.toNNReal ω
    nlinarith [mul_nonneg hc (h.nonneg t ω), mul_nonneg (sq_nonneg c) h1]
  rw [← hWt, ← hWs, ← setIntegral_condExp (F.le s) hint hS]
  refine setIntegral_congr_ae (F.le s S hS) ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hint (hE.integrable t),
    hE.condExp_ae_eq hst] with ω h1 h2 _
  rw [h1, Pi.mul_apply, Pi.mul_apply, h2]

/-- The time integral of a solution over an interval is measurable. -/
private theorem measurable_integral (h : IsStoppedSolution F P δ x b Y) (s t : ℝ) :
    Measurable fun ω ↦ ∫ r in s..t, Y r.toNNReal ω := by
  have hu : StronglyMeasurable (Function.uncurry fun (ω : Ω) (r : ℝ) ↦ Y r.toNNReal ω) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (r : ℝ) ω ↦ Y r.toNNReal ω) h.continuous_toNNReal
      fun r ↦ (h.adapted _).mono (F.le _)).comp_measurable measurable_swap
  exact (hu.integral_prod_right.sub hu.integral_prod_right).measurable

/-- The error of the exponents along the path of a solution is integrable. -/
private theorem integrable_exponentError (h : IsStoppedSolution F P δ x b Y)
    [IsFiniteMeasure P] {D : Ω → ℝ} (hD : Integrable D P) (hYD : ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω)
    (φ ℓ : ℝ → ℝ) {s t : ℝ} (ht : t ∈ Ioc s (b : ℝ)) :
    Integrable (fun ω ↦ exponentError φ ℓ δ s (fun r ↦ Y r.toNNReal ω) t) P := by
  refine Integrable.mono' ((((hD.const_mul |slope φ s t|).add (hD.const_mul (2 * φ s ^ 2))).add
    (integrable_const (|δ| * |slope ℓ s t|))).add (integrable_const |φ s * δ|)) ?_
    (.of_forall fun ω ↦ abs_exponentError_le ht.1 (fun _ ↦ h.nonneg _ ω)
      fun r hr ↦ hYD ω _ (Real.toNNReal_le_iff_le_coe.2 (hr.trans ht.2)))
  simp only [exponentError, slope_def_field, intervalIntegral.integral_same, sub_zero]
  have h1 : Measurable (Y t.toNNReal) := ((h.adapted _).mono (F.le _)).measurable
  have h2 := h.measurable_integral s t
  exact Measurable.aestronglyMeasurable (by fun_prop)

/-- The mean error of the exponents tends to zero, by dominated convergence. -/
private theorem tendsto_integral_abs_exponentError (h : IsStoppedSolution F P δ x b Y)
    [IsFiniteMeasure P] {D : Ω → ℝ} (hD : Integrable D P) (hYD : ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω)
    {φ ℓ : ℝ → ℝ} {s : ℝ} (hsb : s < b) (hφ : HasDerivAt φ (2 * φ s ^ 2) s)
    (hℓ : HasDerivAt ℓ (φ s) s) (S : Set Ω) :
    Tendsto (fun t ↦ ∫ ω in S, |exponentError φ ℓ δ s (fun r ↦ Y r.toNNReal ω) t| ∂P) (𝓝[>] s)
      (𝓝 0) := by
  have hsl {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' s) :
      ∀ᶠ t in 𝓝[>] s, |slope f s t| ≤ |f'| + 1 :=
    ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono s fun _ ↦ ne_of_gt)).abs
      |>.eventually_le_const (lt_add_one _)
  have hmem : ∀ᶠ t in 𝓝[>] s, t ∈ Ioc s (b : ℝ) := Ioc_mem_nhdsGT hsb
  have hD0 (ω : Ω) : 0 ≤ D ω := (h.nonneg 0 ω).trans (hYD ω 0 bot_le)
  rw [← integral_zero Ω ℝ (μ := P.restrict S)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ (|2 * φ s ^ 2| + 1) * D ω + 2 * φ s ^ 2 * D ω + |δ| * (|φ s| + 1) + |φ s * δ|)
    (hmem.mono fun t ht ↦ (h.integrable_exponentError hD hYD φ ℓ ht).abs.aestronglyMeasurable
      |>.restrict) ?_ ?_ (.of_forall fun ω ↦ ?_)
  · filter_upwards [hmem, hsl hφ, hsl hℓ] with t ht h1 h2
    refine .of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_exponentError_le ht.1 (fun _ ↦ h.nonneg _ ω)
      fun r hr ↦ hYD ω _ (Real.toNNReal_le_iff_le_coe.2 (hr.trans ht.2))).trans ?_
    gcongr
    exact hD0 ω
  · exact (((hD.const_mul _).add (hD.const_mul _)).add (integrable_const _)).add
      (integrable_const _) |>.integrableOn
  · simpa using (tendsto_exponentError δ hφ hℓ (h.continuous_toNNReal ω)).abs

/-- The exponential of an affine function of a solution, with nonpositive slope, is integrable. -/
private theorem integrable_exp (h : IsStoppedSolution F P δ x b Y) [IsFiniteMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (d : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (-(c * Y t ω) + d)) P := by
  have hYm : Measurable (Y t) := ((h.adapted t).mono (F.le t)).measurable
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (Real.exp d)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  linarith [mul_nonneg hc (h.nonneg t ω)]

/-- The difference quotient of the Laplace functional is controlled by the mean error of the
exponents. The exponential martingale moves the functional at `s` to the time `t`. -/
private theorem norm_slope_setIntegral_exp_le (h : IsStoppedSolution F P δ x b Y)
    [IsFiniteMeasure P] {D : Ω → ℝ} (hD : Integrable D P) (hYD : ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω)
    {a : ℝ≥0} {S : Set Ω} (hS : MeasurableSet[F a] S) {φ ℓ : ℝ → ℝ}
    (hφ0 : ∀ r ∈ Icc (a : ℝ) b, 0 ≤ φ r) {C : ℝ} (hC : ∀ r ∈ Icc (a : ℝ) b, δ * ℓ r ≤ C) {s t : ℝ}
    (has : a ≤ s) (ht : t ∈ Ioc s (b : ℝ)) :
    ‖slope (fun r ↦ ∫ ω in S, Real.exp (-(φ r * Y r.toNNReal ω) + δ * ℓ r) ∂P) s t‖ ≤
      Real.exp (C + |φ s * δ| * b) *
        ∫ ω in S, |exponentError φ ℓ δ s (fun r ↦ Y r.toNNReal ω) t| ∂P := by
  have hs0 : 0 ≤ s := a.coe_nonneg.trans has
  have ht0 : 0 < t - s := sub_pos.2 ht.1
  have hsm : s ∈ Icc (a : ℝ) b := ⟨has, ht.1.le.trans ht.2⟩
  have htm : t ∈ Icc (a : ℝ) b := ⟨has.trans ht.1.le, ht.2⟩
  let V (ω : Ω) : ℝ := Real.exp (-(φ s * Y t.toNNReal ω) -
    2 * φ s ^ 2 * (∫ r in s..t, Y r.toNNReal ω) + φ s * δ * (t - s) + δ * ℓ s)
  have hsV : ∫ ω in S, Real.exp (-(φ s * Y s.toNNReal ω) + δ * ℓ s) ∂P = ∫ ω in S, V ω ∂P := by
    have key := h.setIntegral_exp_eq (hφ0 s hsm) (Real.toNNReal_le_toNNReal ht.1.le)
      (Real.toNNReal_le_iff_le_coe.2 ht.2) (F.mono (NNReal.le_toNNReal_of_coe_le has) S hS)
    rw [Real.coe_toNNReal s hs0, Real.coe_toNNReal t (hs0.trans ht.1.le)] at key
    simp only [V, Real.exp_add _ (δ * ℓ s), integral_mul_const]
    rw [← key]
  have hle (ω : Ω) := abs_exp_sub_exp_le_abs_exponentError (y := fun r ↦ Y r.toNNReal ω) (δ := δ)
    (b := b) ht.1 (by linarith [ht.2]) (fun _ ↦ h.nonneg _ ω) (hφ0 s hsm) (hφ0 t htm) (hC s hsm)
    (hC t htm)
  have hR := ((h.integrable_exponentError hD hYD φ ℓ ht).abs.const_mul
    (Real.exp (C + |φ s * δ| * b))).mul_const (t - s)
  have hU := h.integrable_exp (hφ0 t htm) (δ * ℓ t) t.toNNReal
  have hV : Integrable V P := by
    have h1 : Measurable (Y t.toNNReal) := ((h.adapted _).mono (F.le _)).measurable
    have h2 := h.measurable_integral s t
    have hVm : Measurable V := by fun_prop
    simpa using hU.sub (hR.mono' (hU.aestronglyMeasurable.sub hVm.aestronglyMeasurable)
      (.of_forall hle))
  rw [slope_def_field, hsV, ← integral_sub hU.integrableOn hV.integrableOn, norm_div,
    Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0, ← integral_const_mul, ← integral_mul_const]
  exact norm_integral_le_of_norm_le hR.integrableOn (.of_forall hle)

/-- **The Laplace transition of a solution**, against an event of the past of `a`. -/
private theorem setIntegral_exp_neg_mul (h : IsStoppedSolution F P δ x b Y)
    [IsFiniteMeasure P] {D : Ω → ℝ} (hD : Integrable D P) (hYD : ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω)
    {a : ℝ≥0} (hab : a ≤ b) {S : Set Ω} (hS : MeasurableSet[F a] S) {l : ℝ} (hl : 0 < l) :
    ∫ ω in S, Real.exp (-(l * Y b ω)) ∂P = (1 + 2 * l * ((b : ℝ) - a)) ^ (-(δ / 2)) *
      ∫ ω in S, Real.exp (-(l / (1 + 2 * l * ((b : ℝ) - a)) * Y a ω)) ∂P := by
  let φ (r : ℝ) : ℝ := l / (1 + 2 * l * (b - r))
  let ℓ (r : ℝ) : ℝ := -(Real.log (1 + 2 * l * (b - r)) / 2)
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
  have hpos {r : ℝ} (hr : r ≤ b) : 0 < 1 + 2 * l * (b - r) := by
    linarith [mul_nonneg hl.le (sub_nonneg.2 hr)]
  have hφ {r : ℝ} (hr : r ≤ b) : HasDerivAt φ (2 * φ r ^ 2) r := hasDerivAt_div (hpos hr).ne'
  have hℓ {r : ℝ} (hr : r ≤ b) : HasDerivAt ℓ (φ r) r := hasDerivAt_neg_log_div (hpos hr).ne'
  have hφ0 : ∀ r ∈ Icc (a : ℝ) b, 0 ≤ φ r := fun r hr ↦ (div_pos hl (hpos hr.2)).le
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (a : ℝ)) (b := b)).exists_bound_of_continuousOn
    (f := fun r ↦ δ * ℓ r) fun r hr ↦ ((hℓ hr.2).const_mul δ).continuousAt.continuousWithinAt
  have hC' : ∀ r ∈ Icc (a : ℝ) b, δ * ℓ r ≤ C := fun r hr ↦ (le_abs_self _).trans (hC r hr)
  let w (r : ℝ) : ℝ := ∫ ω in S, Real.exp (-(φ r * Y r.toNNReal ω) + δ * ℓ r) ∂P
  have hw : ContinuousOn w (Icc a b) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ Real.exp C)
      (fun r hr ↦ (h.integrable_exp (hφ0 r hr) _ _).aestronglyMeasurable.restrict)
      (fun r hr ↦ .of_forall fun ω ↦ ?_) (integrable_const _) (.of_forall fun ω r hr ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      linarith [mul_nonneg (hφ0 r hr) (h.nonneg r.toNNReal ω), hC' r hr]
    · exact ((((hφ hr.2).continuousAt.mul (h.continuous_toNNReal ω).continuousAt).neg.add
        ((hℓ hr.2).const_mul δ).continuousAt).rexp).continuousWithinAt
  have hw' : ∀ r ∈ Ico (a : ℝ) b, HasDerivWithinAt w 0 (Ici r) r := fun r hr ↦ by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    refine squeeze_zero_norm' (Eventually.mono (Ioc_mem_nhdsGT hr.2) fun t ht ↦
      h.norm_slope_setIntegral_exp_le hD hYD hS hφ0 hC' hr.1 ht) ?_
    simpa using (h.tendsto_integral_abs_exponentError hD hYD hr.2 (hφ hr.2.le) (hℓ hr.2.le)
      S).const_mul (Real.exp (C + |φ r * δ| * b))
  have key := constant_of_has_deriv_right_zero hw hw' b (right_mem_Icc.2 hab')
  simp only [w, φ, ℓ, sub_self, mul_zero, add_zero, div_one, Real.log_one, zero_div, neg_zero,
    Real.toNNReal_coe, Real.exp_add _ (δ * _), integral_mul_const,
    Real.exp_zero, mul_one] at key
  rw [key, Real.rpow_def_of_pos (hpos hab'), mul_comm]
  ring_nf

/-- The Laplace transition of a solution, against a nonnegative random variable of the past. -/
private theorem lintegral_mul_exp_eq (h : IsStoppedSolution F P δ x b Y)
    [IsFiniteMeasure P] {D : Ω → ℝ} (hD : Integrable D P) (hYD : ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω)
    {a : ℝ≥0} (hab : a ≤ b) {g : Ω → ℝ≥0∞} (hg : Measurable[F a] g) {l : ℝ} (hl : 0 < l) :
    ∫⁻ ω, g ω * ENNReal.ofReal (Real.exp (-(l * Y b ω))) ∂P =
      ENNReal.ofReal ((1 + 2 * l * ((b : ℝ) - a)) ^ (-(δ / 2))) *
        ∫⁻ ω, g ω * ENNReal.ofReal (Real.exp (-(l / (1 + 2 * l * ((b : ℝ) - a)) * Y a ω))) ∂P := by
  have hb0 : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.2 (NNReal.coe_le_coe.2 hab)
  set k : ℝ := (1 + 2 * l * ((b : ℝ) - a)) ^ (-(δ / 2))
  set μ : ℝ := l / (1 + 2 * l * ((b : ℝ) - a))
  have hk : 0 ≤ k := by positivity
  have hμ : 0 ≤ μ := by positivity
  have hm (t : ℝ≥0) (c : ℝ) : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (-(c * Y t ω))) := by
    have : Measurable (Y t) := ((h.adapted t).mono (F.le t)).measurable
    fun_prop
  have hi (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) : Integrable (fun ω ↦ Real.exp (-(c * Y t ω))) P := by
    simpa using h.integrable_exp hc 0 t
  have hset (S : Set Ω) (hS : MeasurableSet[F a] S) :
      ∫⁻ ω in S, ENNReal.ofReal (Real.exp (-(l * Y b ω))) ∂P =
        ∫⁻ ω in S, ENNReal.ofReal k * ENNReal.ofReal (Real.exp (-(μ * Y a ω))) ∂P := by
    rw [lintegral_const_mul _ (hm a μ),
      ← ofReal_integral_eq_lintegral_ofReal (hi b hl.le).integrableOn
        (.of_forall fun _ ↦ Real.exp_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hi a hμ).integrableOn
        (.of_forall fun _ ↦ Real.exp_nonneg _),
      ← ENNReal.ofReal_mul hk, h.setIntegral_exp_neg_mul hD hYD hab hS hl]
  have hma := (hm a μ).const_mul (ENNReal.ofReal k)
  have hgm : Measurable fun ω ↦ g ω * ENNReal.ofReal (Real.exp (-(μ * Y a ω))) :=
    (hg.mono (F.le a) le_rfl).mul (hm a μ)
  rw [← lintegral_const_mul _ hgm]
  simp only [mul_left_comm (ENNReal.ofReal k)]
  exact le_antisymm
    (lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (F.le a) (hm b l).aemeasurable
      hma.aemeasurable hg fun S hS ↦ (hset S hS).le)
    (lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (F.le a) hma.aemeasurable
      (hm b l).aemeasurable hg fun S hS ↦ (hset S hS).ge)

end IsStoppedSolution

end Filtration

/-! ### From the martingale problem to a solution on one horizon -/

/-- A process that is almost surely continuous and nonnegative up to the horizon `b` has a version
all of whose paths are continuous and nonnegative. -/
private theorem exists_continuous_nonneg_version {Z : ℝ≥0 → Ω → ℝ} (b : ℝ≥0)
    (hZm : ∀ t ≤ b, AEStronglyMeasurable (Z t) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (Z · ω) (Iic b)) (hnonneg : ∀ t ≤ b, ∀ᵐ ω ∂P, 0 ≤ Z t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ t ω, 0 ≤ Y t ω) ∧ ∀ᵐ ω ∂P, ∀ t ≤ b, Y t ω = Z t ω := by
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z (min t b) ω := hcont.mono fun ω hω ↦
    hω.comp_continuous (by fun_prop) fun t ↦ min_le_right t b
  obtain ⟨Y, hYm, hYc, hYX⟩ := exists_stronglyMeasurable_continuous_indist
    (X := fun t ω ↦ Z (min t b) ω) (fun t ↦ hZm _ (min_le_right t b)) hXc
  have hind := indist_of_ae_continuous (X := fun t ω ↦ |Y t ω|)
    (.of_forall fun ω ↦ (hYc ω).abs) hXc fun t ↦ by
      filter_upwards [hYX, hnonneg _ (min_le_right t b)] with ω h1 h2
      rw [h1 t, abs_of_nonneg h2]
  refine ⟨fun t ω ↦ |Y t ω|, fun t ↦ (hYm t).norm, fun ω ↦ (hYc ω).abs, fun t ω ↦ abs_nonneg _,
    hind.mono fun ω hω t ht ↦ ?_⟩
  simpa only [min_eq_left ht] using hω t

/-- A process adapted to the natural filtration of `Y` and stopped at `b` is a martingale if its
increments up to `b` are orthogonal to the bounded functionals of the past of `Y`. -/
private theorem martingale_natural_of_integral_mul_eq_zero [IsFiniteMeasure P] {b : ℝ≥0}
    {Y N : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, StronglyMeasurable (Y t))
    (hN : StronglyAdapted (Filtration.natural Y hYm) N) (hNi : ∀ t, Integrable (N t) P)
    (hNb : ∀ t, N (min t b) = N t)
    (h : ∀ s t, s ≤ t → t ≤ b → ∀ G : (Iic s → ℝ) → ℝ, Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
      ∫ ω, (N t ω - N s ω) * G (fun c : Iic s ↦ Y c ω) ∂P = 0) :
    Martingale N (Filtration.natural Y hYm) P := by
  refine (hN.martingale_iff_setIntegral_eq hNi).2 fun s t hst A hA ↦ ?_
  rcases le_total b s with hbs | hsb
  · rw [← hNb t, ← hNb s, min_eq_right hbs, min_eq_right (hbs.trans hst)]
  have hAm := (Filtration.natural Y hYm).le s A hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have key := h s (min t b) (le_min hst hsb) (min_le_right t b) (B.indicator fun _ ↦ 1)
    (measurable_const.indicator hB) ⟨1, fun z ↦ by by_cases hz : z ∈ B <;> simp [hz]⟩
  rw [hNb] at key
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (hNi t).integrableOn (hNi s).integrableOn,
    ← integral_indicator hAm, ← key]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : (fun c : Iic s ↦ Y c ω) ∈ B <;> simp [indicator, hω]

/-- The time integral of a continuous adapted process, stopped at `b`, is adapted. -/
private theorem stronglyAdapted_integral_min {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hYa : StronglyAdapted F Y) (hYc : ∀ ω, Continuous (Y · ω)) (b : ℝ≥0) :
    StronglyAdapted F fun t ω ↦ ∫ r in (0 : ℝ)..(min t b : ℝ≥0), Y r.toNNReal ω := fun t ↦ by
  have := ((hYa.isStronglyProgressive_of_continuous hYc).integral_Ioc nnvolume 0).stronglyAdapted
    (min t b)
  simp only [setIntegral_Ioc_nnvolume _ (zero_le (a := min t b)), NNReal.coe_zero] at this
  exact this.mono (F.mono (min_le_left t b))

/-- The time integral up to `t ≤ b` of a nonnegative process dominated up to `b` by an integrable
random variable is integrable. -/
private theorem integrable_integral_of_forall_le {Y : ℝ≥0 → Ω → ℝ} {D : Ω → ℝ} {t b : ℝ≥0}
    (hY0 : ∀ t ω, 0 ≤ Y t ω) (hD : Integrable D P) (hYD : ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω) (htb : t ≤ b)
    (hm : AEStronglyMeasurable (fun ω ↦ ∫ r in (0 : ℝ)..t, Y r.toNNReal ω) P) :
    Integrable (fun ω ↦ ∫ r in (0 : ℝ)..t, Y r.toNNReal ω) P := by
  refine (hD.mul_const |(t : ℝ) - 0|).mono' hm (.of_forall fun ω ↦
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_)
  rw [uIoc_of_le t.coe_nonneg] at hr
  rw [Real.norm_of_nonneg (hY0 _ ω)]
  exact hYD ω _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans htb)

/-- The integral over `(s, t]` of a path that agrees up to `t` with a continuous one. -/
private theorem setIntegral_Ioc_eq_sub_of_eqOn {y z : ℝ≥0 → ℝ} (hy : Continuous y) {s t : ℝ≥0}
    (hst : s ≤ t) (hyz : ∀ r ≤ t, y r = z r) :
    ∫ r in Ioc s t, z r ∂nnvolume =
      (∫ r in (0 : ℝ)..t, y r.toNNReal) - ∫ r in (0 : ℝ)..s, y r.toNNReal := by
  have hyi : Continuous fun r : ℝ ↦ y r.toNNReal := hy.comp continuous_real_toNNReal
  rw [intervalIntegral.integral_interval_sub_left (hyi.intervalIntegrable _ _)
    (hyi.intervalIntegrable _ _), ← setIntegral_Ioc_nnvolume y hst]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ (hyz r hr.2).symm

/-- The martingale problem on the horizon `b`, against bounded functionals of the past, is solved up
to indistinguishability by a process in the sense of `IsStoppedSolution`, relative to its natural
filtration. This process is dominated on the horizon by an integrable random variable. -/
private theorem exists_isStoppedSolution [IsFiniteMeasure P] {δ x : ℝ} {b : ℝ≥0} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (Z · ω) (Iic b)) (hnonneg : ∀ t ≤ b, ∀ᵐ ω ∂P, 0 ≤ Z t ω)
    (hZ2 : ∀ t ≤ b, MemLp (Z t) 2 P)
    (hmart : ∀ s t : ℝ≥0, s ≤ t → t ≤ b → ∀ G : (Iic s → ℝ) → ℝ, Measurable G →
      (∃ C, ∀ z, |G z| ≤ C) →
        ∫ ω, (Z t ω - Z s ω - δ * ((t : ℝ) - s)) * G (fun c : Iic s ↦ Z c ω) ∂P = 0)
    (hmart_sq : ∀ s t : ℝ≥0, s ≤ t → t ≤ b → ∀ G : (Iic s → ℝ) → ℝ, Measurable G →
      (∃ C, ∀ z, |G z| ≤ C) →
        ∫ ω, ((Z t ω - x - δ * t) ^ 2 - (Z s ω - x - δ * s) ^ 2 -
          4 * ∫ r in Ioc s t, Z r ω ∂nnvolume) * G (fun c : Iic s ↦ Z c ω) ∂P = 0) :
    ∃ (Y : ℝ≥0 → Ω → ℝ) (hYm : ∀ t, StronglyMeasurable (Y t)),
      (∀ᵐ ω ∂P, ∀ t ≤ b, Y t ω = Z t ω) ∧
      IsStoppedSolution (Filtration.natural Y hYm) P δ x b Y ∧
      ∃ D : Ω → ℝ, Integrable D P ∧ ∀ ω, ∀ t ≤ b, Y t ω ≤ D ω := by
  obtain ⟨Y, hYm, hYc, hY0, hYZ⟩ := exists_continuous_nonneg_version b
    (fun t ht ↦ (hZ2 t ht).aestronglyMeasurable) hcont hnonneg
  set F := Filtration.natural Y hYm
  have hYa : StronglyAdapted F Y := Filtration.stronglyAdapted_natural hYm
  have hY2 (t : ℝ≥0) (ht : t ≤ b) : MemLp (Y t) 2 P :=
    (hZ2 t ht).ae_eq (hYZ.mono fun ω hω ↦ (hω t ht).symm)
  let M (t : ℝ≥0) (ω : Ω) : ℝ := Y (min t b) ω - x - δ * (min t b : ℝ≥0)
  let A (t : ℝ≥0) (ω : Ω) : ℝ := 4 * ∫ r in (0 : ℝ)..(min t b : ℝ≥0), Y r.toNNReal ω
  have hMa : StronglyAdapted F M := fun t ↦ (((hYa _).mono (F.mono (min_le_left t b))).sub
    stronglyMeasurable_const).sub stronglyMeasurable_const
  have hM2 (t : ℝ≥0) : MemLp (M t) 2 P :=
    ((hY2 _ (min_le_right t b)).sub (memLp_const x)).sub (memLp_const _)
  have hAa : StronglyAdapted F A := fun t ↦
    (stronglyAdapted_integral_min hYa hYc b t).const_mul 4
  have hM : Martingale M F P := by
    refine martingale_natural_of_integral_mul_eq_zero (b := b) hYm hMa
      (fun t ↦ (hM2 t).integrable (by norm_num))
      (fun t ↦ funext fun ω ↦ by simp [M]) fun s t hst htb G hG hGb ↦ ?_
    refine (integral_congr_ae (hYZ.mono fun ω hω ↦ ?_)).trans (hmart s t hst htb G hG hGb)
    have hpast : (fun c : Iic s ↦ Y c ω) = fun c : Iic s ↦ Z c ω :=
      funext fun c ↦ hω c (c.property.trans (hst.trans htb))
    simp only [M, min_eq_left htb, min_eq_left (hst.trans htb), hpast, hω t htb,
      hω s (hst.trans htb)]
    ring
  obtain ⟨D, hD, hYD⟩ := exists_integrable_forall_le hYc hM (hY2 b le_rfl)
  refine ⟨Y, hYm, hYZ, ⟨hYa, hYc, hY0, hM, ?_⟩, D, hD, hYD⟩
  have hAi (t : ℝ≥0) : Integrable (A t) P :=
    (integrable_integral_of_forall_le hY0 hD hYD (min_le_right t b)
      ((stronglyAdapted_integral_min hYa hYc b t).mono (F.le t)).aestronglyMeasurable).const_mul 4
  refine martingale_natural_of_integral_mul_eq_zero (b := b) hYm
    (fun t ↦ ((hMa t).pow 2).sub (hAa t)) (fun t ↦ (hM2 t).integrable_sq.sub (hAi t))
    (fun t ↦ by simp) fun s t hst htb G hG hGb ↦ ?_
  refine (integral_congr_ae (hYZ.mono fun ω hω ↦ ?_)).trans (hmart_sq s t hst htb G hG hGb)
  have hpast : (fun c : Iic s ↦ Y c ω) = fun c : Iic s ↦ Z c ω :=
    funext fun c ↦ hω c (c.property.trans (hst.trans htb))
  simp only [min_eq_left htb, min_eq_left (hst.trans htb), hpast, hω t htb, hω s (hst.trans htb),
    setIntegral_Ioc_eq_sub_of_eqOn (hYc ω) hst fun r hr ↦ hω r (hr.trans htb)]
  ring

public section

/-- **The martingale problem for the squared Bessel law.** Let `Z` be almost surely continuous on
the levels `h ≤ T`, with `Z h ≥ 0` almost surely and square integrable, and `Z 0 = x` almost
surely. Suppose that the increments up to `T` of `Z h - x - δ h` and of `(Z h - x - δ h) ^ 2 - 4
∫₀ʰ Z` have zero integral against every bounded measurable functional of the path up to their
starting level. Then `Z` has the squared Bessel law of dimension `δ` from `x`. -/
theorem isBESQLaw_of_martingaleProblem [IsFiniteMeasure P] {δ x : ℝ} {T : ℝ≥0∞} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun h ↦ Z h ω) {h : ℝ≥0 | (h : ℝ≥0∞) ≤ T})
    (hnonneg : ∀ h : ℝ≥0, (h : ℝ≥0∞) ≤ T → ∀ᵐ ω ∂P, 0 ≤ Z h ω) (hinit : ∀ᵐ ω ∂P, Z 0 ω = x)
    (hmemLp : ∀ h : ℝ≥0, (h : ℝ≥0∞) ≤ T → MemLp (Z h) 2 P)
    (hmart : ∀ a b : ℝ≥0, a ≤ b → (b : ℝ≥0∞) ≤ T → ∀ G : (Iic a → ℝ) → ℝ, Measurable G →
      (∃ C, ∀ z, |G z| ≤ C) →
        ∫ ω, (Z b ω - Z a ω - δ * ((b : ℝ) - a)) * G (fun c : Iic a ↦ Z c ω) ∂P = 0)
    (hmart_sq : ∀ a b : ℝ≥0, a ≤ b → (b : ℝ≥0∞) ≤ T → ∀ G : (Iic a → ℝ) → ℝ, Measurable G →
      (∃ C, ∀ z, |G z| ≤ C) →
        ∫ ω, ((Z b ω - x - δ * b) ^ 2 - (Z a ω - x - δ * a) ^ 2 -
          4 * ∫ s in Ioc a b, Z s ω ∂nnvolume) * G (fun c : Iic a ↦ Z c ω) ∂P = 0) :
    IsBESQLaw P δ x T Z where
  aemeasurable h hh := (hmemLp h hh).aestronglyMeasurable.aemeasurable
  ae_continuousOn := hcont
  ae_nonneg := hnonneg
  ae_eq_start := hinit
  lintegral_mul_exp a b hab hbT lam hlam G hG := by
    have hT {t : ℝ≥0} (ht : t ≤ b) : (t : ℝ≥0∞) ≤ T := (ENNReal.coe_le_coe.2 ht).trans hbT
    obtain ⟨Y, hYm, hYZ, hY, D, hD, hYD⟩ := exists_isStoppedSolution (b := b)
      (hcont.mono fun ω hω ↦ hω.mono fun _ ht ↦ hT ht) (fun t ht ↦ hnonneg t (hT ht))
      (fun t ht ↦ hmemLp t (hT ht)) (fun s t hst ht ↦ hmart s t hst (hT ht))
      fun s t hst ht ↦ hmart_sq s t hst (hT ht)
    have hGm : Measurable[Filtration.natural Y hYm a] fun ω ↦ G fun c : Iic a ↦ Y c ω := by
      rw [Filtration.natural_eq_comap]
      exact hG.comp (comap_measurable _)
    have hpast : ∀ᵐ ω ∂P, (fun c : Iic a ↦ Y c ω) = fun c : Iic a ↦ Z c ω :=
      hYZ.mono fun ω hω ↦ funext fun c ↦ hω c (c.property.trans hab)
    convert hY.lintegral_mul_exp_eq hD hYD hab hGm hlam using 1
    · refine lintegral_congr_ae ?_
      filter_upwards [hpast, hYZ] with ω h1 h2
      rw [h1, h2 b le_rfl]
    · congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hpast, hYZ] with ω h1 h2
      rw [h1, h2 a hab]

/-- For `x > 0` and `δ ≥ 0`, the deterministic process `x + δ h` does not have the squared Bessel
law of dimension `δ` from `x` on a nondegenerate horizon. It is nonnegative and continuous and
`x + δ h - x - δ h = 0` is a martingale, so the condition on the square in
`isBESQLaw_of_martingaleProblem` cannot be omitted. -/
theorem not_isBESQLaw_const_add_mul [IsProbabilityMeasure P] {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x)
    {T : ℝ≥0∞} (hT : 0 < T) : ¬ IsBESQLaw P δ x T fun h _ ↦ x + δ * h := by
  intro hZ
  obtain ⟨h, h0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  have key := hZ.lintegral_exp_neg_mul hT.le zero_le_one
  have h1 : 0 < 1 + 2 * 1 * (h : ℝ) := by positivity
  rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _)
    (by positivity), Real.rpow_def_of_pos h1, ← Real.exp_add, Real.exp_eq_exp] at key
  have h2 : 1 / (1 + 2 * 1 * (h : ℝ)) * x < x :=
    mul_lt_of_lt_one_left hx ((div_lt_one h1).2 (by linarith))
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 := mul_le_mul_of_nonneg_right h3 (div_nonneg hδ zero_le_two)
  linarith

end

end TauCeti.Probability
