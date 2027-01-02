/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Asymptotics.SuperexponentialDecay
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Translates of superexponentially decaying functions in `L²(0, ∞)`

For a superexponentially decaying function `f : ℝ → ℝ` every translate `x ↦ f (x + t)` is
square-integrable on `(0, ∞)`. This file studies the curve `t ↦ f(· + t)` in the Hilbert space
`L²(0, ∞)`, `TauCeti.tailTranslate`. An integral operator with a kernel of the form
`∫₀^∞ f (x + t) f (y + t) dt`, such as the Airy kernel, is an integral of rank-one operators along
this curve, and the differential equation of `f` becomes one for the curve.

## Main definitions

* `TauCeti.tailTranslate f t`: the class of `x ↦ f (x + t)` in `L²(0, ∞)`.

## Main results

* `TauCeti.tailTranslate_of_memLp`, `TauCeti.tailTranslate_of_not_memLp`: `tailTranslate f t` is
  the class of `x ↦ f (x + t)` if this function is square-integrable on `(0, ∞)`, and `0` otherwise.
* `TauCeti.SuperexponentialDecay.inner_tailTranslate_tailTranslate`,
  `MeasureTheory.MemLp.inner_tailTranslate_tailTranslate_eq_integral_Ioi`: the inner product of two
  translates is `∫₀^∞ f (x + s) g (x + t) dx`, which is `∫ₜ^∞ f g` for `s = t`.
* `Measurable.inner_tailTranslate_tailTranslate`: for measurable `f` and `g` the inner product of
  the translates by `s` and `t` is a measurable function of `(s, t)`.
* `TauCeti.SuperexponentialDecay.tailTranslate`: the curve `t ↦ f(· + t)` in `L²(0, ∞)` decays
  superexponentially. In particular it is continuous, is square-integrable on every half-line and
  tends to `0` at `∞`.
* `TauCeti.SuperexponentialDecay.hasDerivAt_tailTranslate`: the curve `t ↦ f(· + t)` has derivative
  `t ↦ f'(· + t)` in `L²(0, ∞)`; `hasDerivAt_tailTranslate_integral_Ioi` in the same namespace is
  its form for the tail integral `x ↦ ∫ₓ^∞ f`, with derivative `t ↦ -f(· + t)`.
* `TauCeti.SuperexponentialDecay.inner_tailTranslate_add_inner_tailTranslate`: integration by parts
  in the inner product of two translates; `inner_tailTranslate_integral_Ioi_add` in the same
  namespace is its form for tail integrals.
* `TauCeti.tailTranslate_comp_add_const`, `TauCeti.tailTranslate_const_mul`,
  `TauCeti.tailTranslate_neg`, `MeasureTheory.MemLp.tailTranslate_sub`: the curve of a translate, of
  a multiple, of the negative and of a difference.
* `TauCeti.norm_tailTranslate_le_of_norm_le_mul_exp`,
  `TauCeti.tendsto_tailTranslate_of_norm_le_mul_exp`: a bound on `‖tailTranslate f t‖` if
  `‖f x‖ ≤ C e^{-ax}` for almost every `x > t`, where `0 < a`, and dominated convergence for almost
  everywhere strongly measurable functions with such a norm bound.
* `TauCeti.SuperexponentialDecay.integral_Ioi_tailTranslate`: the integral of the curve over
  `(s, ∞)` is the translate by `s` of `x ↦ ∫ₓ^∞ f`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {f f' g : ℝ → ℝ} {t : ℝ}

open Classical in
/-- The translate `x ↦ f (x + t)` as an element of `L²(0, ∞)`; it is `0` when the translate is not
square-integrable on `(0, ∞)`. -/
noncomputable def tailTranslate (f : ℝ → ℝ) (t : ℝ) : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  if h : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0)) then h.toLp _ else 0

/-- If `x ↦ f (x + t)` is square-integrable on `(0, ∞)`, then `tailTranslate f t` is its class. -/
theorem tailTranslate_of_memLp (h : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0))) :
    tailTranslate f t = h.toLp _ :=
  dite_eq_left h

/-- If `x ↦ f (x + t)` is not square-integrable on `(0, ∞)`, then `tailTranslate f t` is `0`. -/
@[simp]
theorem tailTranslate_of_not_memLp
    (h : ¬MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0))) : tailTranslate f t = 0 :=
  dite_eq_right h

/-- Translating the function `f` by `b` translates its curve in `L²(0, ∞)` by `b`. -/
@[simp]
theorem tailTranslate_comp_add_const (f : ℝ → ℝ) (b t : ℝ) :
    tailTranslate (fun x ↦ f (x + b)) t = tailTranslate f (t + b) := by
  have h : (fun x ↦ f (x + t + b)) = fun x ↦ f (x + (t + b)) := funext fun x ↦ by rw [add_assoc]
  by_cases hm : MemLp (fun x ↦ f (x + t + b)) 2 (volume.restrict (Ioi 0))
  · rw [tailTranslate_of_memLp hm, tailTranslate_of_memLp (h ▸ hm)]
    exact MemLp.toLp_congr _ _ (.of_forall (congr_fun h))
  · rw [tailTranslate_of_not_memLp hm, tailTranslate_of_not_memLp (h ▸ hm)]

/-- The translate of a multiple is the multiple of the translate. -/
@[simp]
theorem tailTranslate_const_mul (f : ℝ → ℝ) (c t : ℝ) :
    tailTranslate (fun x ↦ c * f x) t = c • tailTranslate f t := by
  by_cases hf : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0))
  · rw [tailTranslate_of_memLp hf, tailTranslate_of_memLp (hf.const_mul c)]
    exact hf.toLp_const_smul c
  rcases eq_or_ne c 0 with rfl | hc
  · rw [tailTranslate_of_memLp (by simp), zero_smul]
    exact (MemLp.toLp_congr _ MemLp.zero (.of_forall fun x ↦ zero_mul _)).trans (MemLp.toLp_zero _)
  · rw [tailTranslate_of_not_memLp hf, smul_zero, tailTranslate_of_not_memLp fun h ↦
      hf (by simpa [hc] using h.const_mul c⁻¹)]

/-- The translate of the negative of a function is the negative of its translate. -/
@[simp]
theorem tailTranslate_neg (f : ℝ → ℝ) (t : ℝ) :
    tailTranslate (fun x ↦ -f x) t = -tailTranslate f t := by
  simpa only [neg_one_mul, neg_one_smul] using tailTranslate_const_mul f (-1) t

/-- The translate of a difference of functions whose translates are square-integrable. -/
theorem _root_.MeasureTheory.MemLp.tailTranslate_sub (hf : MemLp (fun x ↦ f (x + t)) 2
    (volume.restrict (Ioi 0))) (hg : MemLp (fun x ↦ g (x + t)) 2 (volume.restrict (Ioi 0))) :
    tailTranslate (fun x ↦ f x - g x) t = tailTranslate f t - tailTranslate g t := by
  rw [tailTranslate_of_memLp (hf.sub hg), tailTranslate_of_memLp hf, tailTranslate_of_memLp hg]
  exact hf.toLp_sub hg

/-- The inner product of two square-integrable translates by the same `t` is the integral of `f g`
over `(t, ∞)`. -/
theorem _root_.MeasureTheory.MemLp.inner_tailTranslate_tailTranslate_eq_integral_Ioi
    (hf : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0)))
    (hg : MemLp (fun x ↦ g (x + t)) 2 (volume.restrict (Ioi 0))) :
    ⟪tailTranslate f t, tailTranslate g t⟫ = ∫ x in Ioi t, f x * g x := by
  rw [tailTranslate_of_memLp hf, tailTranslate_of_memLp hg, L2.toLp_inner_of_ae_eq hf hg.coeFn_toLp,
    ← zero_add t, ← integral_comp_add_right_Ioi (fun x ↦ f x * g x), zero_add]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- For measurable `f` and `g` the inner product of the translate of `f` by `s` and the translate of
`g` by `t` is a measurable function of `(s, t)`. The translates need not be square-integrable: for
those which are not, `tailTranslate` is `0`. -/
theorem _root_.Measurable.inner_tailTranslate_tailTranslate (hf : Measurable f)
    (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ ↦ ⟪tailTranslate f p.1, tailTranslate g p.2⟫ := by
  have hS {u : ℝ → ℝ} (hu : Measurable u) :
      MeasurableSet {t | MemLp (fun x ↦ u (x + t)) 2 (volume.restrict (Ioi 0))} := by
    have h (t : ℝ) := memLp_two_iff_integrable_sq (μ := volume.restrict (Ioi 0))
      (f := fun x ↦ u (x + t)) (hu.comp (measurable_add_const t)).aestronglyMeasurable
    simp only [h]
    exact measurableSet_integrable (Measurable.stronglyMeasurable (by fun_prop))
  -- The inner product is a parametrized integral where both translates are square-integrable, and
  -- `0` elsewhere.
  have h : (fun p : ℝ × ℝ ↦ ⟪tailTranslate f p.1, tailTranslate g p.2⟫) =
      ({t | MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0))} ×ˢ
        {t | MemLp (fun x ↦ g (x + t)) 2 (volume.restrict (Ioi 0))}).indicator
          fun p ↦ ∫ x in Ioi 0, f (x + p.1) * g (x + p.2) := by
    funext p
    by_cases hp : MemLp (fun x ↦ f (x + p.1)) 2 (volume.restrict (Ioi 0))
    · by_cases hq : MemLp (fun x ↦ g (x + p.2)) 2 (volume.restrict (Ioi 0))
      · rw [indicator_of_mem (mk_mem_prod hp hq), tailTranslate_of_memLp hp,
          tailTranslate_of_memLp hq, L2.toLp_inner_of_ae_eq hp hq.coeFn_toLp]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      · rw [indicator_of_notMem fun h ↦ hq (mem_prod.1 h).2, tailTranslate_of_not_memLp hq,
          inner_zero_right]
    · rw [indicator_of_notMem fun h ↦ hp (mem_prod.1 h).1, tailTranslate_of_not_memLp hp,
        inner_zero_left]
  rw [h]
  exact (StronglyMeasurable.integral_prod_right'
    (f := fun q : (ℝ × ℝ) × ℝ ↦ f (q.2 + q.1.1) * g (q.2 + q.1.2))
    (Measurable.stronglyMeasurable (by fun_prop))).measurable.indicator ((hS hf).prod (hS hg))

/-- If `|f x| ≤ C e^{-ax}` for almost every `x > t`, where `0 < a`, then the translate of `f` by `t`
has norm at most `C e^{-at} / √(2a)`, the norm of the translate of the bound. No regularity of `f`
is needed. -/
theorem norm_tailTranslate_le_of_norm_le_mul_exp {C a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ x ∂volume.restrict (Ioi t), ‖f x‖ ≤ C * Real.exp (-(a * x))) :
    ‖tailTranslate f t‖ ≤ C / √(2 * a) * Real.exp (-(a * t)) := by
  have hexp (x : ℝ) : Real.exp (-(a * x)) ^ 2 = Real.exp (-(2 * a * x)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hC : 0 ≤ C := by
    have : NeBot (ae (volume.restrict (Ioi t))) := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx⟩ := h.exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) (Real.exp_pos _)
  by_cases hf : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0))
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [← real_inner_self_eq_norm_sq, hf.inner_tailTranslate_tailTranslate_eq_integral_Ioi hf,
      mul_pow, div_pow, Real.sq_sqrt (by positivity), hexp]
    refine (Real.le_norm_self _).trans
      (norm_integral_Ioi_le_of_norm_le_mul_exp (mul_pos two_pos ha) ?_)
    filter_upwards [h] with x hx
    rw [← sq, norm_pow, ← hexp, ← mul_pow]
    gcongr
  · rw [tailTranslate_of_not_memLp hf, norm_zero]
    positivity

/-- **Dominated convergence for translates with an exponential majorant.** Let `l` be a countably
generated filter and `0 < a`. If, eventually along `l`, `F n` is a.e. strongly measurable on
`(t, ∞)` with `‖F n x‖ ≤ C e^{-ax}` for a.e. `x > t`, and if `F n x` tends to `f x` along `l` for
a.e. `x > t`, then the translates of `F n` by `t` tend in `L²(0, ∞)` to that of `f`. -/
theorem tendsto_tailTranslate_of_norm_le_mul_exp {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → ℝ → ℝ} {C a : ℝ} (ha : 0 < a)
    (hF : ∀ᶠ n in l, AEStronglyMeasurable (F n) (volume.restrict (Ioi t)))
    (h : ∀ᶠ n in l, ∀ᵐ x ∂volume.restrict (Ioi t), ‖F n x‖ ≤ C * Real.exp (-(a * x)))
    (hlim : ∀ᵐ x ∂volume.restrict (Ioi t), Tendsto (F · x) l (𝓝 (f x))) :
    Tendsto (fun n ↦ tailTranslate (F n) t) l (𝓝 (tailTranslate f t)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hmp : MeasurePreserving (· + t) (volume.restrict (Ioi 0)) (volume.restrict (Ioi t)) := by
    simpa using (measurePreserving_add_right volume t).restrict_preimage
      (measurableSet_Ioi (a := t))
  have hb : MemLp (fun x ↦ C * Real.exp (-(a * (x + t)))) 2 (volume.restrict (Ioi 0)) := by
    simpa only [neg_mul, Function.comp_def] using
      ((memLp_exp_neg_mul_Ioi ha t 2 two_ne_zero).const_mul C).comp_measurePreserving hmp
  have hF' : ∀ᶠ n in l, MemLp (fun x ↦ F n (x + t)) 2 (volume.restrict (Ioi 0)) :=
    (hF.and h).mono fun n hn ↦ hb.mono' (hn.1.comp_measurePreserving hmp)
      (hmp.quasiMeasurePreserving.ae hn.2)
  have hlim' := tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.ofNat_ne_top
    (hF'.mono fun n hn ↦ hn.aestronglyMeasurable) hb.eNorm (h.mono fun n hn ↦
      (hmp.quasiMeasurePreserving.ae hn).mono fun x hx ↦
        eNorm_le_iff_norm_le.2 (hx.trans (le_abs_self _))) (hmp.quasiMeasurePreserving.ae hlim)
  -- The errors eventually have finite norm, so the limit is square-integrable.
  obtain ⟨n, hn, hn'⟩ := (hF'.and (hlim'.eventually_lt_const ENNReal.zero_lt_top)).exists
  have hf : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0)) := by
    simpa using hn.sub ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn')
  refine tendsto_iff_edist_tendsto_0.2 (hlim'.congr' (hF'.mono fun n hn ↦ ?_))
  simp only [tailTranslate_of_memLp hn, tailTranslate_of_memLp hf, Lp.edist_toLp_toLp]

namespace SuperexponentialDecay

/-- The translate of a superexponentially decaying function is the class of `x ↦ f (x + t)`. -/
theorem tailTranslate_eq_toLp (hf : SuperexponentialDecay f) (t : ℝ) :
    tailTranslate f t = ((hf.comp_add_const t).memLp 0 two_ne_zero).toLp _ :=
  tailTranslate_of_memLp _

/-- The translate of a superexponentially decaying function is `x ↦ f (x + t)` almost
everywhere. -/
theorem coeFn_tailTranslate (hf : SuperexponentialDecay f) (t : ℝ) :
    tailTranslate f t =ᵐ[volume.restrict (Ioi 0)] fun x ↦ f (x + t) := by
  rw [hf.tailTranslate_eq_toLp]
  exact MemLp.coeFn_toLp _

/-- Pairing with a translate integrates against it. -/
theorem inner_tailTranslate (hf : SuperexponentialDecay f) (t : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪tailTranslate f t, h⟫ = ∫ x in Ioi 0, f (x + t) * h x := by
  rw [hf.tailTranslate_eq_toLp, L2.toLp_inner_of_ae_eq _ .rfl]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The inner product of two translates. -/
theorem inner_tailTranslate_tailTranslate (hf : SuperexponentialDecay f)
    (hg : SuperexponentialDecay g) (s t : ℝ) :
    ⟪tailTranslate f s, tailTranslate g t⟫ = ∫ x in Ioi 0, f (x + s) * g (x + t) := by
  rw [hf.inner_tailTranslate]
  exact integral_congr_ae ((hg.coeFn_tailTranslate t).mono fun x hx ↦ by simp only [hx])

/-- On a half-line `t ≥ s` the translates `x ↦ f (x + t)` have a common square-integrable majorant
on `(0, ∞)`, up to the factor `e^{-kt}`. -/
private theorem exists_memLp_forall_norm_comp_add_le (hf : SuperexponentialDecay f) (k s : ℝ) :
    ∃ b : ℝ → ℝ, MemLp b 2 (volume.restrict (Ioi 0)) ∧
      ∀ t, s ≤ t → ∀ x ∈ Ioi (0 : ℝ), ‖f (x + t)‖ ≤ Real.exp (-(k * t)) * b x := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_norm_le (|k| + 1) s
  refine ⟨fun x ↦ C * Real.exp (-((|k| + 1 - k) * s)) * Real.exp (-1 * x),
    (memLp_exp_neg_mul_Ioi one_pos 0 2 two_ne_zero).const_mul _, fun t ht x hx ↦ ?_⟩
  have hx0 : 0 < x := hx
  have hk : 0 ≤ |k| + 1 - k := by linarith [le_abs_self k]
  calc ‖f (x + t)‖ ≤ C * Real.exp (-((|k| + 1) * (x + t))) := hC (x + t) (by linarith)
    _ ≤ C * Real.exp (-(k * t) + (-((|k| + 1 - k) * s) + -1 * x)) := by
        gcongr
        nlinarith [mul_nonneg hk (sub_nonneg.2 ht), mul_nonneg (abs_nonneg k) hx0.le]
    _ = _ := by
        rw [Real.exp_add, Real.exp_add]
        ring

/-- The curve `t ↦ f(· + t)` in `L²(0, ∞)` is continuous if `f` decays superexponentially. -/
theorem continuous_tailTranslate (hf : SuperexponentialDecay f) : Continuous (tailTranslate f) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨b, hb, hle⟩ := hf.exists_memLp_forall_norm_comp_add_le 0 (t - 1)
  rw [ContinuousAt, funext hf.tailTranslate_eq_toLp, Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.ofNat_ne_top
    (.of_forall fun u ↦ (hf.comp_add_const u).continuous.aestronglyMeasurable) hb.eNorm ?_
    (.of_forall fun x ↦ (hf.continuous.tendsto _).comp (tendsto_const_nhds.add tendsto_id))
  filter_upwards [Ici_mem_nhds (sub_one_lt t)] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact eNorm_le_iff_norm_le.2 (((hle u hu x hx).trans_eq (by simp)).trans (le_abs_self _))

/-- The curve `t ↦ f(· + t)` in `L²(0, ∞)` of the translates of a superexponentially decaying
function decays superexponentially. -/
protected theorem tailTranslate (hf : SuperexponentialDecay f) :
    SuperexponentialDecay (tailTranslate f) := by
  refine .intro hf.continuous_tailTranslate fun k ↦ ?_
  obtain ⟨b, hb, hle⟩ := hf.exists_memLp_forall_norm_comp_add_le k 0
  refine .of_bound ‖hb.toLp b‖ ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
  rw [mul_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf.coeFn_tailTranslate t, hb.coeFn_toLp, ae_restrict_mem measurableSet_Ioi]
    with x h1 h2 hx
  rw [h1, h2, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (hle t ht x hx).trans ?_
  gcongr
  exact le_abs_self _

/-- **Translation of a `C¹` function is differentiable in `L²(0, ∞)`.** If `f` and its derivative
`f'` decay superexponentially, then the curve `t ↦ f(· + t)` in `L²(0, ∞)` has derivative
`f'(· + t)`. -/
theorem hasDerivAt_tailTranslate (hf : SuperexponentialDecay f) (hf' : SuperexponentialDecay f')
    (h : ∀ x, HasDerivAt f (f' x) x) (t : ℝ) :
    HasDerivAt (tailTranslate f) (tailTranslate f' t) t := by
  have hmem (u : ℝ) := (hf.comp_add_const u).memLp 0 two_ne_zero
  obtain ⟨b, hb, hle⟩ := hf'.exists_memLp_forall_norm_comp_add_le 0 (t - 1)
  have hslope : slope (tailTranslate f) t = fun u ↦
      (((hmem u).sub (hmem t)).const_smul (u - t)⁻¹).toLp _ := by
    ext1 u
    rw [slope_def_module, hf.tailTranslate_eq_toLp, hf.tailTranslate_eq_toLp,
      MemLp.toLp_const_smul _ ((hmem u).sub (hmem t)), MemLp.toLp_sub]
  rw [hasDerivAt_iff_tendsto_slope, hf'.tailTranslate_eq_toLp, hslope,
    Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  -- The difference quotients of `f` converge pointwise, and by the mean value inequality the
  -- majorant of the translates of `f'` dominates them.
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.ofNat_ne_top
    (.of_forall fun u ↦ (((hmem u).sub (hmem t)).const_smul _).aestronglyMeasurable) hb.eNorm ?_
    (.of_forall fun x ↦ ((h (x + t)).comp_const_add x t).tendsto_slope)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (sub_one_lt t))] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hle' (v : ℝ) (hv : v ∈ Ici (t - 1)) : ‖f' (x + v)‖ ≤ b x :=
    (hle v hv x hx).trans_eq (by simp)
  have hmv := (convex_Ici (t - 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ ↦ ((h (x + v)).comp_const_add x v).hasDerivWithinAt) hle' (sub_one_lt t).le hu
  refine eNorm_le_iff_norm_le.2 (le_trans ?_ (le_abs_self (b x)))
  rw [Pi.smul_apply, Pi.sub_apply, norm_smul, norm_inv]
  exact inv_mul_le_of_le_mul₀ (norm_nonneg _) ((norm_nonneg _).trans (hle' t (sub_one_lt t).le))
    (hmv.trans_eq (mul_comm _ _))

/-- If `f` decays superexponentially, then the curve in `L²(0, ∞)` of the translates of its tail
integral `x ↦ ∫ₓ^∞ f` has derivative `-f(· + t)`. -/
theorem hasDerivAt_tailTranslate_integral_Ioi (hf : SuperexponentialDecay f) (t : ℝ) :
    HasDerivAt (TauCeti.tailTranslate fun x ↦ ∫ y in Ioi x, f y) (-TauCeti.tailTranslate f t) t :=
  (hf.integral_Ioi.hasDerivAt_tailTranslate hf.neg hf.hasDerivAt_integral_Ioi t).congr_deriv
    (tailTranslate_neg f t)

/-- **Integration by parts for translates.** If `f`, `g` and their derivatives `f'`, `g'` decay
superexponentially, then `∫₀^∞ (f'(x + s) g(x + t) + f(x + s) g'(x + t)) dx = -f(s) g(t)`. -/
theorem inner_tailTranslate_add_inner_tailTranslate {g' : ℝ → ℝ} (hf : SuperexponentialDecay f)
    (hf' : SuperexponentialDecay f') (hg : SuperexponentialDecay g)
    (hg' : SuperexponentialDecay g') (hfd : ∀ x, HasDerivAt f (f' x) x)
    (hgd : ∀ x, HasDerivAt g (g' x) x) (s t : ℝ) :
    ⟪TauCeti.tailTranslate f' s, TauCeti.tailTranslate g t⟫ +
      ⟪TauCeti.tailTranslate f s, TauCeti.tailTranslate g' t⟫ = -(f s * g t) := by
  have h₁ := ((hf'.comp_add_const s).mul (hg.comp_add_const t)).integrableOn_Ioi 0
  have h₂ := ((hf.comp_add_const s).mul (hg'.comp_add_const t)).integrableOn_Ioi 0
  rw [hf'.inner_tailTranslate_tailTranslate hg, hf.inner_tailTranslate_tailTranslate hg',
    ← integral_add h₁ h₂]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ ((hfd (x + s)).comp_add_const x s).fun_mul ((hgd (x + t)).comp_add_const x t))
    (h₁.add h₂) ((hf.comp_add_const s).mul (hg.comp_add_const t)).tendsto_zero
  simpa only [zero_add, zero_sub] using h

/-- **Integration by parts for the translates of tail integrals.** For superexponentially decaying
`f` and `g` with the tail integrals `F(s) = ∫ₛ^∞ f` and `G(s) = ∫ₛ^∞ g`,
`∫₀^∞ (F(x + s) g(x + t) + f(x + s) G(x + t)) dx = F(s) G(t)`. -/
theorem inner_tailTranslate_integral_Ioi_add (hf : SuperexponentialDecay f)
    (hg : SuperexponentialDecay g) (s t : ℝ) :
    ⟪TauCeti.tailTranslate (fun u ↦ ∫ x in Ioi u, f x) s, TauCeti.tailTranslate g t⟫ +
      ⟪TauCeti.tailTranslate f s, TauCeti.tailTranslate (fun u ↦ ∫ x in Ioi u, g x) t⟫ =
        (∫ x in Ioi s, f x) * ∫ x in Ioi t, g x := by
  have h := hf.integral_Ioi.inner_tailTranslate_add_inner_tailTranslate hf.neg hg.integral_Ioi
    hg.neg hf.hasDerivAt_integral_Ioi hg.hasDerivAt_integral_Ioi s t
  rw [tailTranslate_neg, tailTranslate_neg, inner_neg_left, inner_neg_right] at h
  linarith

/-- For a superexponentially decaying `f`, the integral of the curve `t ↦ f(· + t)` over `(s, ∞)` is
the translate by `s` of the tail integral `x ↦ ∫ₓ^∞ f`. -/
theorem integral_Ioi_tailTranslate (hf : SuperexponentialDecay f) (s : ℝ) : ∫ t in Ioi s,
    TauCeti.tailTranslate f t = TauCeti.tailTranslate (fun x ↦ ∫ y in Ioi x, f y) s := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s)
    (fun t _ ↦ hf.hasDerivAt_tailTranslate_integral_Ioi t)
    (hf.tailTranslate.neg.integrableOn_Ioi s) hf.integral_Ioi.tailTranslate.tendsto_zero
  rwa [integral_neg, zero_sub, neg_inj] at h

end SuperexponentialDecay

end TauCeti
