/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The conformal profile for a surgery neck

The first two derivatives of the flat exponential profile yield a uniform threshold
for absorbing errors in the conformal curvature formulas on a nearly cylindrical neck.
The cutoff conformal exponent agrees with the profile through height two and vanishes
from height three onwards. For nonnegative amplitude it controls the squared-length scaling.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open scoped ContDiff

namespace TauCeti

/-- For `0 < q`, the neck conformal profile vanishes at nonpositive heights and equals
`C * ε * exp (-q / s)` at a positive height `s`. -/
def neckConformalProfile (C q ε s : ℝ) : ℝ :=
  C * ε * expNegInvGlue (s / q)

/-- The flat exponential neck profile is smooth across the zero height. -/
theorem contDiff_neckConformalProfile (C q ε : ℝ) :
    ContDiff ℝ ∞ (neckConformalProfile C q ε) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const q))

/-- The profile vanishes on the part of the neck retained without conformal change. -/
theorem neckConformalProfile_eq_zero {C q ε s : ℝ} (hq : 0 < q) (hs : s ≤ 0) :
    neckConformalProfile C q ε s = 0 := by
  rw [neckConformalProfile, expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hs hq.le), mul_zero]

/-- The profile at positive height is the scaled exponential `C * ε * exp (-q / s)`. -/
theorem neckConformalProfile_eq_exp {C q ε s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    neckConformalProfile C q ε s = C * ε * Real.exp (-q / s) := by
  have hsq : ¬ s / q ≤ 0 := not_le.mpr (div_pos hs hq)
  simp only [neckConformalProfile, expNegInvGlue, ite_eq_right hsq, inv_div]
  rw [neg_div]

/-- The conformal profile is positive at positive height for positive parameters. -/
theorem neckConformalProfile_pos {C q ε s : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hε : 0 < ε) (hs : 0 < s) :
    0 < neckConformalProfile C q ε s :=
  mul_pos (mul_pos hC hε) (expNegInvGlue.pos_of_pos (div_pos hs hq))

/-- A nonnegative profile amplitude gives a nonnegative value at every height. -/
theorem neckConformalProfile_nonneg {C q ε : ℝ} (hCε : 0 ≤ C * ε) (s : ℝ) :
    0 ≤ neckConformalProfile C q ε s :=
  mul_nonneg hCε (expNegInvGlue.nonneg _)

/-- At every height the conformal profile is bounded above by its nonnegative amplitude. -/
theorem neckConformalProfile_le_amplitude {C q ε s : ℝ} (hCε : 0 ≤ C * ε) :
    neckConformalProfile C q ε s ≤ C * ε :=
  mul_le_of_le_one_right hCε (expNegInvGlue.lt_one _).le

private theorem inv_div_pow_div_pow (s : ℝ) {q : ℝ} (hq : q ≠ 0) {m n : ℕ} (hmn : m ≤ n) :
    (s / q)⁻¹ ^ n / q ^ m = q ^ (n - m) / s ^ n := by
  rw [inv_div, div_pow, pow_sub₀ q hq hmn]
  ring

private theorem deriv_neckConformalProfile_comp (C q ε s : ℝ) :
    deriv (neckConformalProfile C q ε) s = C * ε / q * deriv expNegInvGlue (s / q) := by
  have h := ((expNegInvGlue.hasDerivAt (s / q)).comp s
    ((hasDerivAt_id s).div_const q)).const_mul (C * ε)
  calc
    deriv (neckConformalProfile C q ε) s =
        C * ε * ((s / q)⁻¹ ^ 2 * expNegInvGlue (s / q) * (1 / q)) := h.deriv
    _ = _ := by
      rw [(expNegInvGlue.hasDerivAt (s / q)).deriv]
      ring

/-- The derivative of the conformal profile is `q / s ^ 2` times its value. -/
theorem hasDerivAt_neckConformalProfile {C q ε : ℝ} (hq : 0 < q) (s : ℝ) :
    HasDerivAt (neckConformalProfile C q ε)
      (q / s ^ 2 * neckConformalProfile C q ε s) s := by
  have hdiff : DifferentiableAt ℝ (neckConformalProfile C q ε) s :=
    (contDiff_neckConformalProfile C q ε).differentiable (by simp) s
  convert hdiff.hasDerivAt using 1
  rw [deriv_neckConformalProfile_comp, (expNegInvGlue.hasDerivAt (s / q)).deriv]
  have hscale : (s / q)⁻¹ ^ 2 / q = q / s ^ 2 := by
    simpa using inv_div_pow_div_pow s hq.ne' (m := 1) (n := 2) (by decide)
  rw [← hscale, neckConformalProfile]
  ring

/-- The first derivative value, including the joining height zero. -/
theorem deriv_neckConformalProfile {C q ε : ℝ} (hq : 0 < q) (s : ℝ) :
    deriv (neckConformalProfile C q ε) s = q / s ^ 2 * neckConformalProfile C q ε s :=
  (hasDerivAt_neckConformalProfile hq s).deriv

/-- The derivative of the first derivative of the conformal profile. -/
theorem hasDerivAt_deriv_neckConformalProfile {C q ε : ℝ} (hq : 0 < q) (s : ℝ) :
    HasDerivAt (deriv (neckConformalProfile C q ε))
      ((q ^ 2 / s ^ 4 - 2 * q / s ^ 3) * neckConformalProfile C q ε s) s := by
  have heq : deriv (neckConformalProfile C q ε) =
      fun x ↦ C * ε / q * deriv expNegInvGlue (x / q) :=
    funext (deriv_neckConformalProfile_comp C q ε)
  have hdiff := (expNegInvGlue.contDiff : ContDiff ℝ 2 expNegInvGlue).differentiable_deriv_two
  have hcomp := ((hdiff (s / q)).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const q)).const_mul (C * ε / q)
  rw [heq]
  apply hcomp.congr_deriv
  rw [expNegInvGlue.deriv_deriv]
  have h3 : (s / q)⁻¹ ^ 3 / q ^ 2 = q / s ^ 3 := by
    simpa using inv_div_pow_div_pow s hq.ne' (m := 2) (n := 3) (by decide)
  have h4 : (s / q)⁻¹ ^ 4 / q ^ 2 = q ^ 2 / s ^ 4 := by
    simpa using inv_div_pow_div_pow s hq.ne' (m := 2) (n := 4) (by decide)
  rw [mul_div_assoc 2 q (s ^ 3), ← h3, ← h4, neckConformalProfile]
  ring

/-- The second derivative value, including the joining height zero. -/
theorem deriv_deriv_neckConformalProfile {C q ε : ℝ} (hq : 0 < q) (s : ℝ) :
    deriv (deriv (neckConformalProfile C q ε)) s =
      (q ^ 2 / s ^ 4 - 2 * q / s ^ 3) * neckConformalProfile C q ε s :=
  (hasDerivAt_deriv_neckConformalProfile hq s).deriv

private theorem neckConformalProfile_second_deriv_lower {C q ε s : ℝ}
    (hCε : 0 ≤ C * ε) (hq : 8 ≤ q) (hs : 0 < s) (hs2 : s ≤ 2) :
    q ^ 2 * neckConformalProfile C q ε s ≤
      2 * deriv (deriv (neckConformalProfile C q ε)) s * s ^ 4 := by
  have hq0 : 0 < q := by linarith only [hq]
  have hco : 0 ≤ q - 4 * s := by linarith only [hq, hs2]
  rw [deriv_deriv_neckConformalProfile hq0]
  field_simp [hs.ne']
  nlinarith only [mul_nonneg hco (neckConformalProfile_nonneg (q := q) hCε s)]

/-- The first two profile derivatives retain a positive common factor on
the transition, uniformly all the way towards height zero. -/
private theorem neckConformalProfile_first_deriv_bounds {C q ε s : ℝ}
    (hC : 0 < C) (hq : 8 ≤ q) (hε : 0 < ε)
    (hs : 0 < s) (hs2 : s ≤ 2) :
    let f := neckConformalProfile C q ε s
    let p := deriv (neckConformalProfile C q ε) s
    let t := deriv (deriv (neckConformalProfile C q ε)) s
    0 < f ∧ 0 ≤ p ∧ 0 < t ∧ q * p ≤ 8 * t ∧
      p ^ 2 ≤ 2 * C * ε * t ∧ q ^ 2 * f ≤ 32 * t := by
  let f := neckConformalProfile C q ε s
  let p := deriv (neckConformalProfile C q ε) s
  let t := deriv (deriv (neckConformalProfile C q ε)) s
  have hq0 : 0 < q := by linarith only [hq]
  have hf : 0 < f := neckConformalProfile_pos hC hq0 hε hs
  have hpf : p = q / s ^ 2 * f := deriv_neckConformalProfile hq0 s
  have hs4 : 0 < s ^ 4 := pow_pos hs _
  have hsquare : s ^ 2 ≤ 4 := by
    nlinarith only [mul_self_le_mul_self hs.le hs2]
  have hfourth : s ^ 4 ≤ 16 := by
    nlinarith only [mul_self_le_mul_self (sq_nonneg s) hsquare]
  have hp : 0 ≤ p := by rw [hpf]; positivity
  have htlower : q ^ 2 * f ≤ 2 * t * s ^ 4 :=
    neckConformalProfile_second_deriv_lower (mul_pos hC hε).le hq hs hs2
  have ht : 0 < t := by
    have hpos : 0 < 2 * t * s ^ 4 :=
      (mul_pos (sq_pos_of_pos hq0) hf).trans_le htlower
    have hpos' := (mul_pos_iff_of_pos_right hs4).mp hpos
    linarith only [hpos']
  have hp4 : q * p * s ^ 4 = q ^ 2 * f * s ^ 2 := by
    rw [hpf]
    field_simp [hs.ne']
  have hqp : q * p ≤ 8 * t := by
    apply (mul_le_mul_iff_of_pos_right hs4).mp
    rw [hp4]
    have h := mul_le_mul_of_nonneg_left hsquare (mul_nonneg (sq_nonneg q) hf.le)
    nlinarith only [h, htlower]
  have hfupper : f ≤ C * ε := neckConformalProfile_le_amplitude (mul_pos hC hε).le
  have hpsq4 : p ^ 2 * s ^ 4 = q ^ 2 * f ^ 2 := by
    rw [hpf]
    field_simp [hs.ne']
  have hpsq : p ^ 2 ≤ 2 * C * ε * t := by
    apply (mul_le_mul_iff_of_pos_right hs4).mp
    rw [hpsq4]
    have hf2 := mul_le_mul_of_nonneg_right hfupper hf.le
    have h1 := mul_le_mul_of_nonneg_left hf2 (sq_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left htlower (mul_pos hC hε).le
    nlinarith only [h1, h2]
  have hqf : q ^ 2 * f ≤ 32 * t := by
    have h := mul_le_mul_of_nonneg_left hfourth (by positivity : 0 ≤ 2 * t)
    exact htlower.trans (by nlinarith only [h])
  exact ⟨hf, hp, ht, hqp, hpsq, hqf⟩

private theorem neckConformalProfile_second_deriv_bounds {C q ε s : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hε : 0 < ε) (hs : 0 < s)
    (hqf : q ^ 2 * neckConformalProfile C q ε s ≤
      32 * deriv (deriv (neckConformalProfile C q ε)) s) :
    let t := deriv (deriv (neckConformalProfile C q ε)) s
    q ^ 2 * t ≤ 24 * C * ε ∧
      (1 ≤ s → C * q ^ 2 * Real.exp (-q) * ε ≤ 32 * t) := by
  let f := neckConformalProfile C q ε s
  let t := deriv (deriv (neckConformalProfile C q ε)) s
  have hf := neckConformalProfile_pos hC hq hε hs
  have hfexp : f = C * ε * Real.exp (-q / s) := neckConformalProfile_eq_exp hq hs
  have htu : t ≤ (q ^ 2 / s ^ 4) * f := by
    dsimp only [t]
    rw [deriv_deriv_neckConformalProfile hq]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hf.le
  have hqt : q ^ 2 * t ≤ 24 * C * ε := by
    have hexp := pow_mul_exp_neg_mul_le hq (inv_nonneg.mpr hs.le) 4
    rw [inv_pow, ← div_eq_mul_inv] at hexp
    norm_num [Nat.factorial] at hexp
    calc
      _ ≤ q ^ 2 * ((q ^ 2 / s ^ 4) * f) :=
        mul_le_mul_of_nonneg_left htu (sq_nonneg q)
      _ = (C * ε * q ^ 4) * ((s ^ 4)⁻¹ * Real.exp (-q / s)) := by
        rw [hfexp, div_eq_mul_inv]
        ring
      _ ≤ (C * ε * q ^ 4) * (24 / q ^ 4) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by field_simp [hq.ne']
  refine ⟨hqt, ?_⟩
  intro hs1
  have harg : -q ≤ -q / s := (le_div_iff₀ hs).mpr (by nlinarith only [hs1, hq])
  have hlow : C * ε * Real.exp (-q) ≤ f := by
    rw [hfexp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (mul_pos hC hε).le
  have h := (mul_le_mul_of_nonneg_left hlow (sq_nonneg q)).trans hqf
  nlinarith only [h]

private theorem neckConformalProfile_amplitude_bounds {K q C ε : ℝ}
    (hK : 0 < K) (hC : 0 < C)
    (he : ε ≤ min (q / (128 * K)) (min (1 / (32 * C)) (q ^ 2 / (256 * K)))) :
    K * ε ≤ q / 128 ∧ C * ε ≤ 1 / 32 ∧ K * ε ≤ q ^ 2 / 256 := by
  have scale {a b c : ℝ} (hc : 0 < c) (hε : ε ≤ a / (b * c)) : c * ε ≤ a / b := by
    rwa [mul_comm c ε, ← le_div_iff₀ hc, div_div]
  exact ⟨scale hK (he.trans (min_le_left _ _)),
    scale hC (he.trans ((min_le_right _ _).trans (min_le_left _ _))),
    scale hK (he.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

private theorem neckConformalProfile_strict_absorption {K q C ε t : ℝ}
    (hq : 0 < q) (hε : 0 < ε) (hgain : 128 * K * Real.exp q / q ^ 2 < C)
    (htransition : C * q ^ 2 * Real.exp (-q) * ε ≤ 32 * t) :
    K * ε < t / 4 := by
  have hlarge : 128 * K < C * q ^ 2 * Real.exp (-q) := by
    have h := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ (sq_pos_of_pos hq)).mp hgain) (Real.exp_pos (-q))
    calc
      128 * K = (128 * K * Real.exp q) * Real.exp (-q) := by
        rw [mul_assoc]
        simp [← Real.exp_add]
      _ < _ := h
  have h := (mul_lt_mul_of_pos_right hlarge hε).trans_le htransition
  nlinarith only [h]

/-- For positive `K`, `q ≥ 8`, and `C > 128 * K * exp q / q ^ 2`, sufficiently small positive
`ε` gives nonnegative profile value `f`, first derivative `p` and second derivative `t`
on `0 < s ≤ 2`. There `2 * (K * ε) * p + 2 * p ^ 2` is at most `t / 4` and strictly
below `1 / 8`, `2 * (K * ε) * f ≤ t / 4`, and `K * ε < t / 4` when `1 ≤ s`. -/
theorem exists_neckConformalProfile_absorption_threshold {K q C : ℝ}
    (hK : 0 < K) (hq : 8 ≤ q)
    (hgain : 128 * K * Real.exp q / q ^ 2 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ s : ℝ, 0 < s → s ≤ 2 →
      let f := neckConformalProfile C q ε s
      let p := deriv (neckConformalProfile C q ε) s
      let t := deriv (deriv (neckConformalProfile C q ε)) s
      0 ≤ f ∧ 0 ≤ p ∧ 0 ≤ t ∧
        2 * (K * ε) * p + 2 * p ^ 2 ≤ t / 4 ∧
        2 * (K * ε) * p + 2 * p ^ 2 < 1 / 8 ∧
        2 * (K * ε) * f ≤ t / 4 ∧
        (1 ≤ s → K * ε < t / 4) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hC : 0 < C := (by positivity : 0 < 128 * K * Real.exp q / q ^ 2).trans hgain
  let δ := min (q / (128 * K)) (min (1 / (32 * C)) (q ^ 2 / (256 * K)))
  have hd : 0 < δ := lt_min (div_pos hq0 (mul_pos (by norm_num) hK))
    (lt_min (one_div_pos.mpr (mul_pos (by norm_num) hC))
      (div_pos (sq_pos_of_pos hq0) (mul_pos (by norm_num) hK)))
  refine ⟨δ, hd, ?_⟩
  intro ε hε he s hs hs2
  obtain ⟨_, hp, ht, hqp, hpsq, hqf⟩ :=
    neckConformalProfile_first_deriv_bounds hC hq hε hs hs2
  obtain ⟨hqt, htransition⟩ := neckConformalProfile_second_deriv_bounds hC hq0 hε hs hqf
  let f := neckConformalProfile C q ε s
  let p := deriv (neckConformalProfile C q ε) s
  let t := deriv (deriv (neckConformalProfile C q ε)) s
  -- Read the three let-bound profile values as local constants for the inequalities below.
  change 0 ≤ f ∧ 0 ≤ p ∧ 0 ≤ t ∧
    2 * (K * ε) * p + 2 * p ^ 2 ≤ t / 4 ∧
    2 * (K * ε) * p + 2 * p ^ 2 < 1 / 8 ∧
    2 * (K * ε) * f ≤ t / 4 ∧ (1 ≤ s → K * ε < t / 4)
  have hf : 0 ≤ f := neckConformalProfile_nonneg (mul_pos hC hε).le s
  -- Compare each lower-order curvature term with a fraction of the second derivative.
  obtain ⟨hKe, hCe, hKqe⟩ := neckConformalProfile_amplitude_bounds hK hC he
  have hfirst : 2 * (K * ε) * p ≤ t / 8 := by
    have h := mul_le_mul_of_nonneg_right hKe hp
    nlinarith only [h, hqp]
  have hsecond : 2 * p ^ 2 ≤ t / 8 := by
    have h := mul_le_mul_of_nonneg_right hCe ht.le
    nlinarith only [h, hpsq]
  have herr : 2 * (K * ε) * p + 2 * p ^ 2 ≤ t / 4 := by
    linarith only [hfirst, hsecond]
  have hq2 : 64 ≤ q ^ 2 := by
    nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 8) hq]
  have hsmall : 2 * (K * ε) * p + 2 * p ^ 2 < 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hq2 ht.le
    nlinarith only [herr, h, hqt, hCe]
  have hamp : 2 * (K * ε) * f ≤ t / 4 := by
    have h := mul_le_mul_of_nonneg_right hKqe hf
    nlinarith only [h, hqf]
  exact ⟨hf, hp, ht.le, herr, hsmall, hamp,
    fun hs1 ↦ neckConformalProfile_strict_absorption hq0 hε hgain (htransition hs1)⟩

/-- The conformal exponent agrees with the neck profile through height two and is cut
off from height three onwards. -/
def neckMetricExponent (C q ε s : ℝ) : ℝ :=
  neckCutoff (-1) (s - 2) * neckConformalProfile C q ε s

/-- Compute the conformal exponent as the product of the cutoff and the neck profile. -/
theorem neckMetricExponent_def (C q ε s : ℝ) :
    neckMetricExponent C q ε s = neckCutoff (-1) (s - 2) * neckConformalProfile C q ε s :=
  (rfl)

/-- The conformal exponent is smooth on the whole height axis. -/
theorem contDiff_neckMetricExponent (C q ε : ℝ) : ContDiff ℝ ∞ (neckMetricExponent C q ε) :=
  ((contDiff_neckCutoff (-1)).comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_neckConformalProfile C q ε)

/-- Through height two, the multiplier of the conformal profile is one. -/
theorem neckMetricExponent_eq_neckConformalProfile {C q ε s : ℝ} (hs : s ≤ 2) :
    neckMetricExponent C q ε s = neckConformalProfile C q ε s := by
  rw [neckMetricExponent_def, neckCutoff_eq_one (by linarith : 0 ≤ -1 * (s - 2)), one_mul]

/-- For `0 < q`, the retained neck has zero conformal exponent. -/
theorem neckMetricExponent_eq_zero_of_nonpos {C q ε s : ℝ} (hq : 0 < q) (hs : s ≤ 0) :
    neckMetricExponent C q ε s = 0 := by
  rw [neckMetricExponent_eq_neckConformalProfile (hs.trans (by norm_num)),
    neckConformalProfile_eq_zero hq hs]

/-- Past the conformal cutoff the exponent vanishes. -/
theorem neckMetricExponent_eq_zero_of_three_le {C q ε s : ℝ} (hs : 3 ≤ s) :
    neckMetricExponent C q ε s = 0 := by
  rw [neckMetricExponent_def, neckCutoff_eq_zero (by linarith : 1 + -1 * (s - 2) ≤ 0), zero_mul]

/-- For nonnegative amplitude, the cutoff exponent stays between zero and the profile amplitude. -/
theorem neckMetricExponent_bounds {C q ε : ℝ} (hCε : 0 ≤ C * ε) (s : ℝ) :
    0 ≤ neckMetricExponent C q ε s ∧ neckMetricExponent C q ε s ≤ C * ε :=
  ⟨mul_nonneg (neckCutoff_nonneg _ _) (neckConformalProfile_nonneg hCε s),
    (mul_le_of_le_one_left (neckConformalProfile_nonneg hCε s)
      (neckCutoff_le_one _ _)).trans (neckConformalProfile_le_amplitude hCε)⟩

/-- For nonnegative amplitude the squared-length scaling lies between its minimum permitted
by the amplitude and one. -/
theorem exp_neg_two_mul_neckMetricExponent_bounds {C q ε : ℝ} (hCε : 0 ≤ C * ε) (s : ℝ) :
    Real.exp (-2 * (C * ε)) ≤ Real.exp (-2 * neckMetricExponent C q ε s) ∧
      Real.exp (-2 * neckMetricExponent C q ε s) ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := neckMetricExponent_bounds hCε s
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_one_iff.mpr (by linarith)⟩

end TauCeti
