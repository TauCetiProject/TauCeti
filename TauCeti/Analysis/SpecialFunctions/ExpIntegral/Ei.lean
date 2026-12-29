/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ein
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue

/-!
# The exponential integral `Ei`

For real `x ≠ 0` the exponential integral is `Ei(x) = γ + ln |x| − Ein(−x)` (DLMF 6.2.7), where
`Ein` is the entire function `TauCeti.expIntegralEin` and `γ` is Euler's constant. For `x > 0`
it is the principal value `⨍_{−∞}^x eᵗ/t dt` (DLMF 6.2.5), and for `x < 0` it is the ordinary
integral `∫_{−∞}^x eᵗ/t dt`, so that `Ei(−x) = −E₁(x)` for `x > 0` (DLMF 6.2.6). The value
`Ei(0) = γ` is junk: `Ei(x) → −∞` as `x → 0`.

DLMF's logarithmic integral `li(x) = Ei(ln x)` (DLMF 6.2.8) is Tau Ceti's unoffset logarithmic
integral `TauCeti.Real.li`, defined by its series; `TauCeti.Real.li_eq_expIntegralEi_log` is the
identity `li(x) = Ei(ln x)`, valid for every real `x` (junk values included). The derivative,
the limits, the principal value DLMF 6.2.8 and the relation to the offset logarithmic integral
`TauCeti.Real.logIntegral` are proved for `TauCeti.Real.li` in
`TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset` and
`TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue`; this file uses them for `Ei`
through `Ei(x) = li(eˣ)`.

## Main definitions

* `TauCeti.Real.expIntegralEi x`: `Ei(x)`.

## Main results

* `TauCeti.Real.li_eq_expIntegralEi_log`, `TauCeti.Real.expIntegralEi_eq_li_exp`:
  `li(x) = Ei(ln x)` and `Ei(x) = li(eˣ)` for every real `x`.
* `TauCeti.Real.expIntegralEi_eq_add_tsum`: the series `Ei(x) = γ + ln |x| + ∑_{n ≥ 1} xⁿ/(n n!)`
  for every real `x` (DLMF 6.6.1, stated there for `x > 0`; at `x = 0` both sides are the junk
  value `γ`).
* `TauCeti.Real.ofReal_expIntegralEi`, `TauCeti.Real.ofReal_expIntegralEi_neg`:
  `Ei(±x) = −Ein(∓x) + ln x + γ` (DLMF 6.2.7).
* `TauCeti.Real.ofReal_expIntegralEi_neg_eq_neg_expIntegralE_one`:
  `Ei(−x) = −E₁(x)` for `x > 0` (DLMF 6.2.6).
* `TauCeti.Real.hasDerivAt_expIntegralEi`: `Ei′(x) = eˣ/x` for `x ≠ 0`;
  `TauCeti.Real.strictAntiOn_expIntegralEi` and `TauCeti.Real.strictMonoOn_expIntegralEi`: `Ei`
  is strictly decreasing on `(−∞, 0)` and strictly increasing on `(0, ∞)`.
* `TauCeti.Real.tendsto_expIntegralEi_nhdsNE_zero`, `TauCeti.Real.tendsto_expIntegralEi_atBot`,
  `TauCeti.Real.tendsto_expIntegralEi_atTop`: `Ei(x) → −∞` as `x → 0`, `Ei(x) → 0` as
  `x → −∞` and `Ei(x) → +∞` as `x → +∞`; more precisely `Ei(x) − ln |x| → γ` as `x → 0`
  (`TauCeti.Real.tendsto_expIntegralEi_sub_log`).
* `TauCeti.Real.expIntegralEi_neg_of_neg`: `Ei(x) < 0` for `x < 0`;
  `TauCeti.Real.existsUnique_expIntegralEi_eq_zero`: `Ei` has exactly one positive zero.
* `TauCeti.Real.tendsto_expIntegralEi`, `TauCeti.Real.tendsto_expIntegralEi_Ici`: the two
  principal-value integrals DLMF 6.2.5, `Ei(x) = ⨍_{−∞}^x eᵗ/t dt = −⨍_{−x}^∞ e^{−t}/t dt`, as
  limits of the integrals over the complement of `(−ε, ε)`, for every `x ≠ 0`;
  `TauCeti.Real.integral_Iic_exp_div_eq_expIntegralEi`: `Ei(x) = ∫_{−∞}^x eᵗ/t dt` for `x < 0`,
  and `TauCeti.Real.integral_exp_div_eq_expIntegralEi_sub`: `∫ₐᵇ eᵗ/t dt = Ei(b) − Ei(a)` on
  intervals avoiding `0`.
* `TauCeti.Real.tendsto_expIntegralE_one_neg_add_mul_I`,
  `TauCeti.Real.tendsto_expIntegralE_one_neg_sub_mul_I`: `E₁(−x ± i0) = −Ei(x) ∓ πi` for `x > 0`
  (DLMF 6.5.1), as limits of `E₁(−x ± iy)` as `y → 0+`.
* `TauCeti.Real.ofReal_expIntegralEi_eq_expIntegralELog`:
  `Ei(x) = −(E₁(x e^{πi}) + E₁(x e^{−πi}))/2` for `x > 0` (DLMF 6.5.2), with `E₁` continued to
  the logarithmic plane.

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(i), §6.5 and §6.6,
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §3.2, p. 41.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (3.1.7), p. 32, and
  §3.4, pp. 37–38.
* R. Wong, *Asymptotic Approximations of Integrals*, SIAM, 2001, Ch. I, §5, pp. 28–30.
* N. M. Temme, *Special Functions*, Wiley, 1996, (7.25), p. 180.

The definition and the statements of DLMF 6.2.5–6.2.7 and 6.5.1–6.5.2 follow B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/ExpIntegrals/Basic/Functions.lean`, `DLMF/ExpIntegrals/AnalyticProperties.lean` and
`DLMF/ExpIntegrals/Continuation.lean`, adapted to the integral definition of `Ein`, the
generalized exponential integral and the unoffset logarithmic integral of Tau Ceti.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace TauCeti.Real

/-! ### Definition and the relation to `li` -/

/-- The exponential integral `Ei(x) = γ + ln |x| − Ein(−x)` for real `x ≠ 0` (DLMF 6.2.7), the
principal value `⨍_{−∞}^x eᵗ/t dt`. The value `Ei(0) = γ` is junk. -/
def expIntegralEi (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log |x| - (expIntegralEin (-x : ℂ)).re

/-- The defining formula of `TauCeti.Real.expIntegralEi`. -/
theorem expIntegralEi_def (x : ℝ) :
    expIntegralEi x =
      Real.eulerMascheroniConstant + Real.log |x| - (expIntegralEin (-x : ℂ)).re := (rfl)

/-- The junk value `Ei(0) = γ`. -/
@[simp]
theorem expIntegralEi_zero : expIntegralEi 0 = Real.eulerMascheroniConstant := by
  simp [expIntegralEi_def]

/-- DLMF's logarithmic integral is `li(x) = Ei(ln x)` (DLMF 6.2.8), for every real `x`; at `x = 1`
and for `x ≤ 0` both sides take the same junk values. -/
theorem li_eq_expIntegralEi_log (x : ℝ) : li x = expIntegralEi (Real.log x) := by
  -- the series of `li` is the series of `−Ein(−ln x)` (DLMF 6.6.4)
  have hs : HasSum (fun n : ℕ ↦ Real.log x ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)))
      (-(expIntegralEin (-(Real.log x) : ℂ)).re) := by
    rw [← Complex.hasSum_ofReal, Complex.ofReal_neg, ← Complex.ofReal_neg (Real.log x),
      ofReal_re_expIntegralEin, Complex.ofReal_neg]
    convert (hasSum_expIntegralEin (-(Real.log x) : ℂ)).neg using 1
    funext k
    have h1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    push_cast
    rw [neg_pow (Real.log x : ℂ), pow_succ (-1 : ℂ)]
    linear_combination (-(Real.log x : ℂ) ^ (k + 1) / ((k + 1)! * (k + 1))) * h1
  rw [li_def, hs.tsum_eq, expIntegralEi_def, Real.log_abs]
  ring

/-- `Ei(x) = li(eˣ)` for every real `x`. -/
theorem expIntegralEi_eq_li_exp (x : ℝ) : expIntegralEi x = li (Real.exp x) := by
  rw [li_eq_expIntegralEi_log, Real.log_exp]

/-- **DLMF 6.6.1**, stated there for `x > 0`: `Ei(x) = γ + ln |x| + ∑_{n ≥ 1} xⁿ/(n n!)` for every
real `x`, written with `n = k + 1`; at `x = 0` both sides take the junk value `γ`. -/
theorem expIntegralEi_eq_add_tsum (x : ℝ) :
    expIntegralEi x = Real.eulerMascheroniConstant + Real.log |x| +
      ∑' n : ℕ, x ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) := by
  rw [expIntegralEi_eq_li_exp, li_eq_add_log_abs, Real.log_exp]

/-! ### Relations to `Ein` and `E₁` -/

/-- **DLMF 6.2.7**, upper sign: `Ei(x) = −Ein(−x) + ln x + γ`. This holds for every real `x`, with
Mathlib's convention `Real.log x = Real.log |x|`. -/
theorem ofReal_expIntegralEi (x : ℝ) :
    (expIntegralEi x : ℂ) =
      -expIntegralEin (-x : ℂ) + Real.log x + Real.eulerMascheroniConstant := by
  rw [expIntegralEi_def, Real.log_abs]
  push_cast
  rw [← Complex.ofReal_neg x, ofReal_re_expIntegralEin, Complex.ofReal_neg]
  ring

/-- **DLMF 6.2.7**, lower sign: `Ei(−x) = −Ein(x) + ln x + γ`. This holds for every real `x`, with
Mathlib's convention `Real.log x = Real.log |x|`. -/
theorem ofReal_expIntegralEi_neg (x : ℝ) :
    (expIntegralEi (-x) : ℂ) =
      -expIntegralEin x + Real.log x + Real.eulerMascheroniConstant := by
  rw [ofReal_expIntegralEi, Complex.ofReal_neg, neg_neg, Real.log_neg_eq_log]

/-- **DLMF 6.2.6**: `Ei(−x) = −E₁(x)` for `x > 0`. -/
theorem ofReal_expIntegralEi_neg_eq_neg_expIntegralE_one {x : ℝ} (hx : 0 < x) :
    (expIntegralEi (-x) : ℂ) = -expIntegralE 1 x := by
  rw [ofReal_expIntegralEi_neg, expIntegralE_one (Complex.ofReal_mem_slitPlane.2 hx),
    Complex.ofReal_log hx.le]
  ring

/-! ### Derivative and monotonicity -/

/-- `Ei′(x) = eˣ/x` for `x ≠ 0`. -/
theorem hasDerivAt_expIntegralEi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expIntegralEi (Real.exp x / x) x := by
  rw [funext expIntegralEi_eq_li_exp]
  exact hasDerivAt_li_exp hx

/-- `Ei` is differentiable at every `x ≠ 0`. -/
theorem differentiableAt_expIntegralEi {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ expIntegralEi x :=
  (hasDerivAt_expIntegralEi hx).differentiableAt

/-- `Ei` is continuous on `(−∞, 0) ∪ (0, ∞)`. -/
theorem continuousOn_expIntegralEi : ContinuousOn expIntegralEi {0}ᶜ := fun _ hx ↦
  (hasDerivAt_expIntegralEi hx).continuousAt.continuousWithinAt

/-- `Ei` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_expIntegralEi : StrictMonoOn expIntegralEi (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_expIntegralEi.mono fun x hx ↦ (ne_of_gt hx)) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_expIntegralEi (ne_of_gt hx)).deriv]
  exact div_pos (Real.exp_pos x) hx

/-- `Ei` is strictly decreasing on `(−∞, 0)`. -/
theorem strictAntiOn_expIntegralEi : StrictAntiOn expIntegralEi (Iio 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio 0)
    (continuousOn_expIntegralEi.mono fun x hx ↦ (ne_of_lt hx)) fun x hx ↦ ?_
  rw [interior_Iio] at hx
  rw [(hasDerivAt_expIntegralEi (ne_of_lt hx)).deriv]
  exact div_neg_of_pos_of_neg (Real.exp_pos x) hx

/-! ### Limits -/

/-- `Ei(x) − ln |x| → γ` as `x → 0`: the logarithmic singularity of `Ei` at the origin. -/
theorem tendsto_expIntegralEi_sub_log :
    Tendsto (fun x ↦ expIntegralEi x - Real.log |x|) (𝓝 0)
      (𝓝 Real.eulerMascheroniConstant) := by
  have hc : Continuous fun x : ℝ ↦ (expIntegralEin (-x : ℂ)).re :=
    Complex.continuous_re.comp
      (differentiable_expIntegralEin.continuous.comp Complex.continuous_ofReal.neg)
  have h := (hc.tendsto 0).const_sub Real.eulerMascheroniConstant
  simp only [Complex.ofReal_zero, neg_zero, expIntegralEin_zero, Complex.zero_re, sub_zero] at h
  refine h.congr fun x ↦ ?_
  rw [expIntegralEi_def]
  ring

/-- `Ei(x) → −∞` as `x → 0`, from either side. -/
theorem tendsto_expIntegralEi_nhdsNE_zero : Tendsto expIntegralEi (𝓝[≠] 0) atBot := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log |x|) (𝓝[≠] 0) atBot := by
    simpa only [Real.log_abs] using Real.tendsto_log_nhdsNE_zero
  refine ((tendsto_expIntegralEi_sub_log.mono_left nhdsWithin_le_nhds).add_atBot hlog).congr
    fun x ↦ ?_
  rw [sub_add_cancel]

/-- `Ei′(x) = eˣ/x` for every `x`; at `x = 0`, where `Ei` is not differentiable, both sides take
the junk value `0`. -/
@[simp]
theorem deriv_expIntegralEi (x : ℝ) : deriv expIntegralEi x = Real.exp x / x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine (deriv_zero_of_not_differentiableAt fun h ↦ ?_).trans (div_zero _).symm
    exact not_tendsto_nhds_of_tendsto_atBot tendsto_expIntegralEi_nhdsNE_zero _
      (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · exact (hasDerivAt_expIntegralEi hx).deriv

/-- `Ei(x) → 0` as `x → −∞`. -/
theorem tendsto_expIntegralEi_atBot : Tendsto expIntegralEi atBot (𝓝 0) := by
  rw [funext expIntegralEi_eq_li_exp]
  exact tendsto_li_exp_atBot

/-- `Ei(x) → +∞` as `x → +∞`. -/
theorem tendsto_expIntegralEi_atTop : Tendsto expIntegralEi atTop atTop := by
  rw [funext expIntegralEi_eq_li_exp]
  exact tendsto_li_atTop.comp Real.tendsto_exp_atTop

/-! ### Sign and the positive zero -/

/-- `Ei(x) < 0` for `x < 0`. -/
theorem expIntegralEi_neg_of_neg {x : ℝ} (hx : x < 0) : expIntegralEi x < 0 := by
  rw [expIntegralEi_eq_li_exp]
  exact li_neg (Real.exp_pos x) (Real.exp_lt_one_iff.mpr hx)

/-- `Ei` has exactly one positive zero, the logarithm of the zero of `li` on `(1, ∞)`. -/
theorem existsUnique_expIntegralEi_eq_zero : ∃! x : ℝ, 0 < x ∧ expIntegralEi x = 0 := by
  obtain ⟨μ, ⟨hμ, hμ0⟩, huniq⟩ := existsUnique_li_eq_zero
  refine ⟨Real.log μ, ⟨Real.log_pos hμ, by rw [← li_eq_expIntegralEi_log, hμ0]⟩, fun y hy ↦ ?_⟩
  rw [← huniq (Real.exp y) ⟨Real.one_lt_exp_iff.mpr hy.1, by rw [← expIntegralEi_eq_li_exp, hy.2]⟩,
    Real.log_exp]

/-! ### The principal-value integrals DLMF 6.2.5 -/

/-- On an interval avoiding `0`, `∫ₐᵇ eᵗ/t dt = Ei(b) − Ei(a)`. -/
theorem integral_exp_div_eq_expIntegralEi_sub {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) :
    ∫ t in a..b, Real.exp t / t = expIntegralEi b - expIntegralEi a := by
  rw [expIntegralEi_eq_li_exp, expIntegralEi_eq_li_exp]
  exact integral_exp_div_eq_li_exp_sub h0

/-- For `x < 0`, `Ei(x) = ∫_{−∞}^x eᵗ/t dt`, an absolutely convergent integral. -/
theorem integral_Iic_exp_div_eq_expIntegralEi {x : ℝ} (hx : x < 0) :
    ∫ t in Iic x, Real.exp t / t = expIntegralEi x := by
  rw [expIntegralEi_eq_li_exp]
  exact integral_Iic_exp_div_eq_li_exp hx

/-- **DLMF 6.2.5**, second integral: `Ei(x) = ⨍_{−∞}^x eᵗ/t dt` for `x ≠ 0`, as the limit as
`ε → 0+` of the integrals over `(−∞, x] \ (−ε, ε)`. For `x < 0` these integrals are eventually
the ordinary integral `∫_{−∞}^x eᵗ/t dt`. -/
theorem tendsto_expIntegralEi {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Iic x \ Ioo (-ε) ε, Real.exp t / t) (𝓝[>] 0)
      (𝓝 (expIntegralEi x)) := by
  rcases hx.lt_or_gt with hneg | hpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hneg)] with ε hε
    rw [sdiff_eq_left.2 (Set.disjoint_left.2 fun t h1 h2 ↦ by
      linarith [mem_Iic.1 h1, h2.1, hε.2]), integral_Iic_exp_div_eq_expIntegralEi hneg]
  -- for `0 < ε < x` the integral is `Ei(−ε) + Ei(x) − Ei(ε)`, and `Ei(−ε) − Ei(ε) → 0`
  have hsub : Tendsto (fun ε : ℝ ↦ expIntegralEi (-ε) - expIntegralEi ε) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_expIntegralEi_sub_log.comp (continuous_neg.tendsto' 0 0 neg_zero)).sub
      tendsto_expIntegralEi_sub_log
    rw [sub_self] at h
    refine h.congr fun ε ↦ ?_
    simp only [Function.comp_apply, abs_neg]
    ring
  have h := (hsub.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_add (expIntegralEi x)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  have hS : Iic x \ Ioo (-ε) ε = Iic (-ε) ∪ Icc ε x := by
    ext t
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioo, not_and_or, not_lt, mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h1⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨by linarith [hε.1], Or.inl h1⟩
      · exact ⟨h2, Or.inr h1⟩
  have hdisj : Disjoint (Iic (-ε)) (Icc ε x) :=
    Set.disjoint_left.2 fun t h1 h2 ↦ by linarith [mem_Iic.1 h1, h2.1, hε.1]
  have hcont : ContinuousOn (fun t ↦ Real.exp t / t) (Icc ε x) :=
    Real.continuous_exp.continuousOn.div continuousOn_id fun t ht ↦ (hε.1.trans_le ht.1).ne'
  have hIcc : ∫ t in Icc ε x, Real.exp t / t = expIntegralEi x - expIntegralEi ε := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε.2.le,
      integral_exp_div_eq_expIntegralEi_sub fun h0 ↦ ?_]
    rw [uIcc_of_le hε.2.le] at h0
    exact absurd h0.1 (not_le.2 hε.1)
  rw [hS, setIntegral_union hdisj measurableSet_Icc
    (integrableOn_exp_div_Iic_iff.2 (neg_lt_zero.2 hε.1)) hcont.integrableOn_Icc,
    integral_Iic_exp_div_eq_expIntegralEi (neg_lt_zero.2 hε.1), hIcc]
  ring

/-- **DLMF 6.2.5**, first integral: `Ei(x) = −⨍_{−x}^∞ e^{−t}/t dt` for `x ≠ 0`, as the limit as
`ε → 0+` of the integrals over `[−x, ∞) \ (−ε, ε)`. -/
theorem tendsto_expIntegralEi_Ici {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ -∫ t in Ici (-x) \ Ioo (-ε) ε, Real.exp (-t) / t) (𝓝[>] 0)
      (𝓝 (expIntegralEi x)) := by
  refine (tendsto_expIntegralEi hx).congr fun ε ↦ ?_
  -- the substitution `t ↦ −t`
  have hpre : Neg.neg ⁻¹' (Iic x \ Ioo (-ε) ε) = Ici (-x) \ Ioo (-ε) ε := by
    ext t
    simp only [mem_preimage, Set.mem_sdiff, mem_Iic, mem_Ici, mem_Ioo, neg_le, neg_lt_neg_iff,
      neg_lt]
    tauto
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦ Real.exp t / t) (Iic x \ Ioo (-ε) ε)
  rw [hpre] at h
  rw [← h, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_Ici.diff measurableSet_Ioo) fun t _ ↦ ?_
  rw [div_neg]

/-! ### `E₁` on the negative real axis: DLMF 6.5.1–6.5.2 -/

/-- **DLMF 6.5.1**, upper branch: `E₁(e^{ln x + πi}) = −Ei(x) − πi` for `x > 0`. -/
theorem expIntegralELog_one_log_add_pi_mul_I {x : ℝ} (hx : 0 < x) :
    expIntegralELog 1 (Real.log x + π * I) = -(expIntegralEi x : ℂ) - π * I := by
  rw [expIntegralELog_one_add_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hx,
    ofReal_expIntegralEi]
  ring

/-- **DLMF 6.5.1**, lower branch: `E₁(e^{ln x − πi}) = −Ei(x) + πi` for `x > 0`. -/
theorem expIntegralELog_one_log_sub_pi_mul_I {x : ℝ} (hx : 0 < x) :
    expIntegralELog 1 (Real.log x - π * I) = -(expIntegralEi x : ℂ) + π * I := by
  rw [expIntegralELog_one_sub_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hx,
    ofReal_expIntegralEi]
  ring

/-- **DLMF 6.5.1**, upper sign: `E₁(−x + iy) → −Ei(x) − πi` as `y → 0+`, for `x > 0`. -/
theorem tendsto_expIntegralE_one_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ expIntegralE 1 (-x + y * I)) (𝓝[>] 0)
      (𝓝 (-(expIntegralEi x : ℂ) - π * I)) := by
  simpa only [expIntegralE_one_left, ← expIntegralELog_one_left,
    expIntegralELog_one_log_add_pi_mul_I hx] using
    tendsto_upperIncompleteGamma_neg_add_mul_I 0 hx

/-- **DLMF 6.5.1**, lower sign: `E₁(−x − iy) → −Ei(x) + πi` as `y → 0+`, for `x > 0`. -/
theorem tendsto_expIntegralE_one_neg_sub_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ expIntegralE 1 (-x - y * I)) (𝓝[>] 0)
      (𝓝 (-(expIntegralEi x : ℂ) + π * I)) := by
  simpa only [expIntegralE_one_left, ← expIntegralELog_one_left,
    expIntegralELog_one_log_sub_pi_mul_I hx] using
    tendsto_upperIncompleteGamma_neg_sub_mul_I 0 hx

/-- **DLMF 6.5.2**: `Ei(x) = −(E₁(x e^{πi}) + E₁(x e^{−πi}))/2` for `x > 0`, with `E₁` continued to
the logarithmic plane by `TauCeti.expIntegralELog 1`. -/
theorem ofReal_expIntegralEi_eq_expIntegralELog {x : ℝ} (hx : 0 < x) :
    (expIntegralEi x : ℂ) =
      -(expIntegralELog 1 (Real.log x + π * I) + expIntegralELog 1 (Real.log x - π * I)) / 2 := by
  rw [expIntegralELog_one_log_add_pi_mul_I hx, expIntegralELog_one_log_sub_pi_mul_I hx]
  ring

end TauCeti.Real
