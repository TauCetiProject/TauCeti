/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ein
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import TauCeti.Analysis.SpecialFunctions.Exp.ExpIntegralSeries
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue

/-!
# The exponential integral `Ei`

The exponential integral of a real variable is `Ei(x) = γ + ln |x| − Ein(−x)` (DLMF 6.2.7), where
`Ein` is the entire function `TauCeti.expIntegralEin` and `γ` is Euler's constant. For `x > 0` it
is the Cauchy principal value `⨍_{−∞}^x eᵗ/t dt` (DLMF 6.2.5), and for `x < 0` it is
`Ei(x) = −E₁(−x)` (DLMF 6.2.6), with `E₁ = TauCeti.expIntegralE 1`. On the negative real axis,
where `E₁` has its cut, `Ei` is minus the average of the two boundary values of `E₁`, which differ
from `−Ei` by `∓πi` (DLMF 6.5.1).

The logarithmic integral `li(x) = Ei(ln x)` (DLMF 6.2.8) is Tau Ceti's unoffset logarithmic
integral `TauCeti.Real.li`, defined by the same series; `TauCeti.Real.li_eq_expIntegralEi_log`
identifies the two, so the principal-value representation of `li` and its relation to the offset
logarithmic integral `TauCeti.Real.logIntegral` apply to `Ei ∘ ln`. Conversely `Ei = li ∘ exp`,
which transfers the derivative and the limits of `li` to `Ei`.

## Main definitions

* `TauCeti.Real.expIntegralEi x`: `Ei(x) = γ + ln |x| − Ein(−x)`. At `x = 0`, where `Ei` has a
  logarithmic singularity, it takes the junk value `γ`.

## Main results

* `TauCeti.Real.expIntegralEi_eq_add_tsum`: the series `Ei(x) = γ + ln |x| + ∑_{n ≥ 1} xⁿ/(n n!)`
  (DLMF 6.6.2).
* `TauCeti.Real.ofReal_expIntegralEi`: `Ei(x) = −Ein(−x) + ln |x| + γ` in `ℂ` (DLMF 6.2.7).
* `TauCeti.Real.ofReal_expIntegralEi_neg`: `Ei(−x) = −E₁(x)` for `x > 0` (DLMF 6.2.6).
* `TauCeti.Real.expIntegralEi_eq_li_exp`, `TauCeti.Real.li_eq_expIntegralEi_log`: `Ei = li ∘ exp`
  and `li = Ei ∘ ln` (DLMF 6.2.8).
* `TauCeti.Real.hasDerivAt_expIntegralEi`: `Ei′(x) = eˣ/x` for `x ≠ 0`.
* `TauCeti.Real.strictMonoOn_expIntegralEi`, `TauCeti.Real.strictAntiOn_expIntegralEi`: `Ei` is
  strictly increasing on `(0, ∞)` and strictly decreasing on `(−∞, 0)`.
* `TauCeti.Real.tendsto_expIntegralEi_nhdsNE_zero`, `TauCeti.Real.tendsto_expIntegralEi_atBot`,
  `TauCeti.Real.tendsto_expIntegralEi_atTop`: `Ei(x) → −∞` as `x → 0`, `Ei(x) → 0` as `x → −∞`
  and `Ei(x) → +∞` as `x → +∞`.
* `TauCeti.Real.tendsto_setIntegral_exp_div_expIntegralEi`,
  `TauCeti.Real.tendsto_neg_setIntegral_exp_neg_div_expIntegralEi`: the two principal-value
  integrals of DLMF 6.2.5.
* `TauCeti.Real.tendsto_expIntegralE_one_neg_add_mul_I`,
  `TauCeti.Real.tendsto_expIntegralE_one_neg_sub_mul_I`: the boundary values
  `E₁(−x ± i0) = −Ei(x) ∓ πi` for `x > 0` (DLMF 6.5.1), with their average
  `TauCeti.Real.tendsto_expIntegralE_one_neg_add_mul_I_add_neg_sub_mul_I_div_two` (DLMF 6.5.2).

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(i), §6.5 and §6.6,
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §3.2, p. 41.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (3.1.7), p. 32.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open _root_.Real
open scoped Nat Topology

namespace TauCeti.Real

/-- The **exponential integral** `Ei(x) = γ + ln |x| − Ein(−x)` of a real variable
(DLMF 6.2.7), where `Ein = TauCeti.expIntegralEin` is real on the real axis. For `x > 0` this is
the principal value `⨍_{−∞}^x eᵗ/t dt` (DLMF 6.2.5), and for `x < 0` it is `−E₁(−x)`
(DLMF 6.2.6). At `x = 0` it takes the junk value `γ`. -/
def expIntegralEi (x : ℝ) : ℝ :=
  eulerMascheroniConstant + log |x| - (expIntegralEin (-x : ℂ)).re

/-- The defining formula of `TauCeti.Real.expIntegralEi`. -/
theorem expIntegralEi_def (x : ℝ) :
    expIntegralEi x = eulerMascheroniConstant + log |x| - (expIntegralEin (-x : ℂ)).re := (rfl)

/-- `Ei(0)` takes the junk value `γ`. -/
@[simp]
theorem expIntegralEi_zero : expIntegralEi 0 = eulerMascheroniConstant := by
  simp [expIntegralEi_def]

/-- **DLMF 6.2.7**: `Ei(x) = −Ein(−x) + ln |x| + γ`, as an identity in `ℂ`. DLMF states it for
`x > 0`; it holds for every `x`, with the junk value at `x = 0`. -/
theorem ofReal_expIntegralEi (x : ℝ) :
    (expIntegralEi x : ℂ) = -expIntegralEin (-x : ℂ) + log |x| + eulerMascheroniConstant := by
  have him : (expIntegralEin (-x : ℂ)).im = 0 := by
    rw [← Complex.ofReal_neg, expIntegralEin_ofReal_im]
  apply Complex.ext
  · simp only [expIntegralEi_def, Complex.ofReal_re, Complex.add_re, Complex.neg_re]
    ring
  · simp [him]

/-- **DLMF 6.2.6**: `Ei(−x) = −E₁(x)` for `x > 0`. -/
theorem ofReal_expIntegralEi_neg {x : ℝ} (hx : 0 < x) :
    (expIntegralEi (-x) : ℂ) = -expIntegralE 1 x := by
  rw [ofReal_expIntegralEi, expIntegralE_one (Complex.ofReal_mem_slitPlane.2 hx), abs_neg,
    abs_of_pos hx, ← Complex.ofReal_log hx.le, Complex.ofReal_neg, neg_neg]
  ring

/-- **DLMF 6.6.2**: `Ei(x) = γ + ln |x| + ∑_{n ≥ 1} xⁿ/(n n!)` for every `x`, written with
`n = k + 1`. -/
theorem expIntegralEi_eq_add_tsum (x : ℝ) :
    expIntegralEi x = eulerMascheroniConstant + log |x| +
      ∑' n : ℕ, x ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) := by
  have h : HasSum (fun n : ℕ ↦ -(x ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ))))
      (expIntegralEin (-x : ℂ)).re := by
    convert Complex.hasSum_re (hasSum_expIntegralEin (-x : ℂ)) using 1
    funext n
    rw [pow_succ (-(x : ℂ)), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
    norm_cast
    push_cast
    ring
  rw [expIntegralEi_def, ← h.tsum_eq, tsum_neg, sub_neg_eq_add]

/-! ### `Ei` and the logarithmic integral -/

/-- **DLMF 6.2.8**: the logarithmic integral is `li(x) = Ei(ln x)`. This holds for every `x`,
including the junk values of both sides at `x ≤ 0` and `x = 1`. -/
theorem li_eq_expIntegralEi_log (x : ℝ) : li x = expIntegralEi (log x) := by
  rw [li_eq_add_log_abs, expIntegralEi_eq_add_tsum]

/-- `Ei(x) = li(eˣ)` for every `x`. -/
theorem expIntegralEi_eq_li_exp (x : ℝ) : expIntegralEi x = li (exp x) := by
  rw [li_eq_expIntegralEi_log, log_exp]

/-! ### Derivative and monotonicity -/

/-- `Ei′(x) = eˣ/x` for `x ≠ 0`. -/
theorem hasDerivAt_expIntegralEi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expIntegralEi (exp x / x) x :=
  (hasDerivAt_li_exp hx).congr_of_eventuallyEq (.of_forall expIntegralEi_eq_li_exp)

/-- `Ei′(x) = eˣ/x` for `x ≠ 0`. -/
theorem deriv_expIntegralEi {x : ℝ} (hx : x ≠ 0) : deriv expIntegralEi x = exp x / x :=
  (hasDerivAt_expIntegralEi hx).deriv

/-- `Ei` is differentiable away from `0`. -/
theorem differentiableOn_expIntegralEi : DifferentiableOn ℝ expIntegralEi {0}ᶜ := fun _ hx ↦
  (hasDerivAt_expIntegralEi hx).differentiableAt.differentiableWithinAt

/-- `Ei` is continuous away from `0`, so on `(−∞, 0)` and on `(0, ∞)`. -/
theorem continuousOn_expIntegralEi : ContinuousOn expIntegralEi {0}ᶜ :=
  differentiableOn_expIntegralEi.continuousOn

/-- `Ei` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_expIntegralEi : StrictMonoOn expIntegralEi (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_expIntegralEi.mono fun x hx ↦ ne_of_gt hx) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_expIntegralEi (ne_of_gt hx)]
  exact div_pos (exp_pos x) hx

/-- `Ei` is strictly decreasing on `(−∞, 0)`. -/
theorem strictAntiOn_expIntegralEi : StrictAntiOn expIntegralEi (Iio 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio 0)
    (continuousOn_expIntegralEi.mono fun x hx ↦ ne_of_lt hx) fun x hx ↦ ?_
  rw [interior_Iio] at hx
  rw [deriv_expIntegralEi (ne_of_lt hx)]
  exact div_neg_of_pos_of_neg (exp_pos x) hx

/-! ### Limits -/

/-- `Ei(x) → −∞` as `x → 0`, from either side. -/
theorem tendsto_expIntegralEi_nhdsNE_zero : Tendsto expIntegralEi (𝓝[≠] 0) atBot := by
  have hser : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, x ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_tsum_pow_div_mul_factorial.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ((tendsto_atBot_add_const_left _ eulerMascheroniConstant
    tendsto_log_nhdsNE_zero).atBot_add hser).congr fun x ↦ ?_
  rw [expIntegralEi_eq_add_tsum, log_abs]

/-- `Ei(x) → 0` as `x → −∞`. -/
theorem tendsto_expIntegralEi_atBot : Tendsto expIntegralEi atBot (𝓝 0) :=
  tendsto_li_exp_atBot.congr fun x ↦ (expIntegralEi_eq_li_exp x).symm

/-- `Ei(x) → +∞` as `x → +∞`. -/
theorem tendsto_expIntegralEi_atTop : Tendsto expIntegralEi atTop atTop :=
  (tendsto_li_atTop.comp tendsto_exp_atTop).congr fun x ↦ (expIntegralEi_eq_li_exp x).symm

/-! ### Integral representations -/

/-- On an interval avoiding `0`, `∫ₐᵇ eᵗ/t dt = Ei(b) − Ei(a)`. -/
theorem integral_exp_div_eq_expIntegralEi_sub {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) :
    ∫ t in a..b, exp t / t = expIntegralEi b - expIntegralEi a := by
  rw [expIntegralEi_eq_li_exp, expIntegralEi_eq_li_exp]
  exact integral_exp_div_eq_li_exp_sub h0

/-- For `x < 0`, `Ei(x) = ∫_{−∞}^x eᵗ/t dt`, an absolutely convergent integral. -/
theorem integral_Iic_exp_div_eq_expIntegralEi {x : ℝ} (hx : x < 0) :
    ∫ t in Iic x, exp t / t = expIntegralEi x := by
  rw [expIntegralEi_eq_li_exp]
  exact integral_Iic_exp_div_eq_li_exp hx

/-- The logarithmic singularities of `Ei(−ε)` and `Ei(ε)` cancel: `Ei(−ε) − Ei(ε) → 0` as
`ε → 0`. -/
private theorem tendsto_expIntegralEi_neg_sub_expIntegralEi :
    Tendsto (fun ε : ℝ ↦ expIntegralEi (-ε) - expIntegralEi ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous fun ε : ℝ ↦
      (∑' n : ℕ, (-ε) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ))) -
        ∑' n : ℕ, ε ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) := by
    exact (continuous_tsum_pow_div_mul_factorial.comp continuous_neg).sub
      continuous_tsum_pow_div_mul_factorial
  have h := hc.tendsto 0
  simp only [neg_zero, sub_self] at h
  refine h.congr fun ε ↦ ?_
  rw [expIntegralEi_eq_add_tsum, expIntegralEi_eq_add_tsum, abs_neg]
  ring

/-- **DLMF 6.2.5**, second form: for `x > 0`, `Ei(x)` is the principal value
`⨍_{−∞}^x eᵗ/t dt`, the limit as `ε → 0+` of the integral over `(−∞, x] \ (−ε, ε)`. For `x < 0`
the excised interval is eventually disjoint from `(−∞, x]`, and the integral is
`TauCeti.Real.integral_Iic_exp_div_eq_expIntegralEi`. -/
theorem tendsto_setIntegral_exp_div_expIntegralEi {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Iic x \ Ioo (-ε) ε, exp t / t) (𝓝[>] 0)
      (𝓝 (expIntegralEi x)) := by
  rcases hx.lt_or_gt with hx | hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hx)] with ε ⟨_, hεx⟩
    rw [sdiff_eq_left.2 (Set.disjoint_left.2 fun t htx ht ↦ by linarith [ht.1, mem_Iic.1 htx]),
      integral_Iic_exp_div_eq_expIntegralEi hx]
  have hlim : Tendsto (fun ε : ℝ ↦ expIntegralEi x + (expIntegralEi (-ε) - expIntegralEi ε))
      (𝓝[>] 0) (𝓝 (expIntegralEi x)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_expIntegralEi_neg_sub_expIntegralEi.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with ε ⟨hε0, hεx⟩
  have hset : Iic x \ Ioo (-ε) ε = Iic (-ε) ∪ Icc ε x := by
    ext t
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioo, not_and, not_lt, mem_union, mem_Icc]
    constructor
    · rintro ⟨htx, ht⟩
      by_cases h : -ε < t
      · exact Or.inr ⟨ht h, htx⟩
      · exact Or.inl (not_lt.1 h)
    · rintro (ht | ⟨ht, htx⟩)
      · exact ⟨by linarith, fun h ↦ absurd h (not_lt.2 ht)⟩
      · exact ⟨htx, fun _ ↦ ht⟩
  have hdisj : Disjoint (Iic (-ε)) (Icc ε x) :=
    Set.disjoint_left.2 fun t ht ht' ↦ by
      simp only [mem_Iic, mem_Icc] at ht ht'
      linarith [ht'.1]
  have h0 : (0 : ℝ) ∉ uIcc ε x := by
    rw [uIcc_of_le hεx.le]
    exact fun h ↦ by linarith [h.1]
  have hcont : ContinuousOn (fun t : ℝ ↦ exp t / t) (Icc ε x) := fun t ht ↦
    (continuous_exp.continuousAt.div continuousAt_id (hε0.trans_le ht.1).ne').continuousWithinAt
  rw [hset, setIntegral_union hdisj measurableSet_Icc
      (integrableOn_exp_div_Iic (neg_lt_zero.2 hε0)) (hcont.integrableOn_compact isCompact_Icc),
    integral_Iic_exp_div_eq_expIntegralEi (neg_lt_zero.2 hε0), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hεx.le, integral_exp_div_eq_expIntegralEi_sub h0]
  ring

/-- **DLMF 6.2.5**, first form: for `x > 0`, `Ei(x)` is the negative of the principal value
`⨍_{−x}^∞ e^{−t}/t dt`, the limit as `ε → 0+` of the integral over `[−x, ∞) \ (−ε, ε)`. As in
`TauCeti.Real.tendsto_setIntegral_exp_div_expIntegralEi`, the limit also holds for `x < 0`. -/
theorem tendsto_neg_setIntegral_exp_neg_div_expIntegralEi {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ -∫ t in Ici (-x) \ Ioo (-ε) ε, exp (-t) / t) (𝓝[>] 0)
      (𝓝 (expIntegralEi x)) := by
  refine (tendsto_setIntegral_exp_div_expIntegralEi hx).congr fun ε ↦ ?_
  have hemb : MeasurableEmbedding fun t : ℝ ↦ -t :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h := hemb.setIntegral_map (μ := volume) (fun t : ℝ ↦ exp t / t) (Iic x \ Ioo (-ε) ε)
  rw [Measure.map_neg_eq_self] at h
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' (Iic x \ Ioo (-ε) ε) = Ici (-x) \ Ioo (-ε) ε := by
    ext t
    simp only [mem_preimage, Set.mem_sdiff, mem_Iic, mem_Ici, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, fun h3 ↦ h2 ⟨by linarith [h3.2], by linarith [h3.1]⟩⟩
  rw [h, hpre, ← integral_neg]
  refine setIntegral_congr_fun ((measurableSet_Ici).diff measurableSet_Ioo) fun t _ ↦ ?_
  rw [div_neg]

/-! ### Boundary values of `E₁` on the negative real axis -/

/-- **DLMF 6.5.1**, upper sign: for `x > 0`, `E₁(−x + iy) → −Ei(x) − πi` as `y → 0+`. -/
theorem tendsto_expIntegralE_one_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ expIntegralE 1 (-x + y * Complex.I)) (𝓝[>] 0)
      (𝓝 (-expIntegralEi x - π * Complex.I)) := by
  have hpath : Tendsto (fun y : ℝ ↦ (-x : ℂ) + y * Complex.I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun y : ℝ ↦ (-x : ℂ) + y * Complex.I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simpa using hy.le
  have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := -x) (by simpa using hx) (by simp)).comp hpath
  have hEin := (differentiable_expIntegralEin.continuous.tendsto _).comp
    (hpath.mono_right nhdsWithin_le_nhds)
  have hlim := (hEin.sub hlog).sub_const (eulerMascheroniConstant : ℂ)
  convert hlim.congr' ?_ using 2
  · rw [ofReal_expIntegralEi, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    ring
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hs : (-x : ℂ) + y * Complex.I ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hy.ne'))
    exact (expIntegralE_one hs).symm

/-- **DLMF 6.5.1**, lower sign: for `x > 0`, `E₁(−x − iy) → −Ei(x) + πi` as `y → 0+`, the
conjugate of the upper sign. -/
theorem tendsto_expIntegralE_one_neg_sub_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ expIntegralE 1 (-x - y * Complex.I)) (𝓝[>] 0)
      (𝓝 (-expIntegralEi x + π * Complex.I)) := by
  convert (Complex.continuous_conj.tendsto _).comp (tendsto_expIntegralE_one_neg_add_mul_I hx)
    using 2 with y
  · rw [Function.comp_apply, ← expIntegralE_one_conj]
    simp [sub_eq_add_neg]
  · simp

/-- **DLMF 6.5.2**: for `x > 0`, `Ei(x)` is minus the average of the boundary values of `E₁` from
above and below the cut at `−x`: `(E₁(−x + iy) + E₁(−x − iy))/2 → −Ei(x)` as `y → 0+`. -/
theorem tendsto_expIntegralE_one_neg_add_mul_I_add_neg_sub_mul_I_div_two {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦
        (expIntegralE 1 (-x + y * Complex.I) + expIntegralE 1 (-x - y * Complex.I)) / 2)
      (𝓝[>] 0) (𝓝 (-expIntegralEi x)) := by
  convert ((tendsto_expIntegralE_one_neg_add_mul_I hx).add
    (tendsto_expIntegralE_one_neg_sub_mul_I hx)).div_const 2 using 2
  ring

end TauCeti.Real
