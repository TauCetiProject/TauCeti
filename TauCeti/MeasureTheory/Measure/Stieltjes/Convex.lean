/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# A convexity inequality for Stieltjes measures

Let `a` and `b` be monotone right-continuous functions on a linear order, and let `n = a - b`. If
`f` is a convex function of class `C¹`, then for `s ≤ t`

`f (n t) - f (n s) ≤ ∫_{(s, t]} f' (n u) da(u) - ∫_{(s, t]} f' (n u) db(u)`,

where `da` and `db` are the Stieltjes measures of `a` and `b`
(`ConvexOn.sub_le_setIntegral_deriv_stieltjesMeasureOfMono`). On an index without gaps, such as
`ℝ≥0`, and for continuous `a` and `b`, this is the chain rule, with equality. In general there is an
error at each jump of `n` and at each gap of the index across which `n` changes: the integrand is
the derivative of `f` at the value *after* the change, and convexity gives
`f y - f x ≤ f' y * (y - x)`. The integrand is thus a function of the present value of `n` only. An
exact chain rule would also involve the left limits of `n` and, on an index with gaps, its values
at predecessors.

If `f` is moreover nonnegative and nondecreasing, the inequality can be written with nonnegative
integrals (`ConvexOn.ofReal_add_setLIntegral_deriv_stieltjesMeasureOfMono_le`):

`f (n t) + ∫⁻_{(s, t]} f' (n u) db(u) ≤ f (n s) + ∫⁻_{(s, t]} f' (n u) da(u)`.

The inequality holds on every index on which `TauCeti.stieltjesMeasureOfMono` has its usual masses.
In particular, the index may have gaps: on `ℕ`, the inequality is the sum of the inequalities
`f (n (k + 1)) - f (n k) ≤ f' (n (k + 1)) * (n (k + 1) - n k)`.

## Implementation

The inequality is first proved up to an error of `ε` times the total variation mass of `(s, t]`, by
considering the infimum `c` of the times at which it fails. It holds at `c`, because the mass of
`(v, c)` tends to `0` as `v` increases to `c` (and is `0` if `v` is the predecessor of `c`). It then
holds on the right of `c`, because `f' ∘ n` is right-continuous and thus varies by at most `ε` on
`(c, w]` for `w` close to `c`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Topology

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [CompactIccSpace R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] {a b h : R → ℝ} {s t : R}

/-- Freezing the integrand at the right endpoint of `(v, w]`: the error is at most the integral of
the oscillation, against both Stieltjes measures. -/
private lemma mul_sub_le_setIntegral_add (ha : Monotone a) (ha_rc : IsRightContinuous a)
    (hb : Monotone b) (hb_rc : IsRightContinuous b) {v w : R} (hvw : v ≤ w)
    (hha : IntegrableOn h (Ioc v w) (stieltjesMeasureOfMono a))
    (hhb : IntegrableOn h (Ioc v w) (stieltjesMeasureOfMono b)) :
    h w * ((a w - b w) - (a v - b v)) ≤
      ((∫ u in Ioc v w, h u ∂stieltjesMeasureOfMono a)
        - ∫ u in Ioc v w, h u ∂stieltjesMeasureOfMono b)
      + ((∫ u in Ioc v w, |h u - h w| ∂stieltjesMeasureOfMono a)
        + ∫ u in Ioc v w, |h u - h w| ∂stieltjesMeasureOfMono b) := by
  have key {c : R → ℝ} (hc : Monotone c) (hc_rc : IsRightContinuous c)
      (hhc : IntegrableOn h (Ioc v w) (stieltjesMeasureOfMono c)) :
      |(∫ u in Ioc v w, h u ∂stieltjesMeasureOfMono c) - h w * (c w - c v)|
        ≤ ∫ u in Ioc v w, |h u - h w| ∂stieltjesMeasureOfMono c := by
    have hmass := hc.stieltjesMeasureOfMono_Ioc hc_rc v w
    have hconst : IntegrableOn (fun _ ↦ h w) (Ioc v w) (stieltjesMeasureOfMono c) :=
      integrableOn_const (by simp [hmass])
    have : h w * (c w - c v) = ∫ _ in Ioc v w, h w ∂stieltjesMeasureOfMono c := by
      rw [setIntegral_const, measureReal_def, hmass,
        ENNReal.toReal_ofReal (sub_nonneg.2 (hc hvw)), smul_eq_mul, mul_comm]
    rw [this, ← integral_sub hhc hconst]
    exact abs_integral_le_integral_abs
  have h₁ := abs_le.1 (key ha ha_rc hha)
  have h₂ := abs_le.1 (key hb hb_rc hhb)
  linarith [h₁.1, h₂.2]

/-- For `s < t` and `δ > 0` there is `v ∈ [s, t)` such that the two oscillation integrals of
`mul_sub_le_setIntegral_add` over `(v, t]` have sum less than `δ`. -/
private lemma exists_setIntegral_abs_sub_lt (ha : Monotone a) (ha_rc : IsRightContinuous a)
    (hb : Monotone b) (hb_rc : IsRightContinuous b) (hst : s < t)
    (hha : IntegrableOn h (Ioc s t) (stieltjesMeasureOfMono a))
    (hhb : IntegrableOn h (Ioc s t) (stieltjesMeasureOfMono b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ Ico s t, (∫ u in Ioc v t, |h u - h t| ∂stieltjesMeasureOfMono a)
        + ∫ u in Ioc v t, |h u - h t| ∂stieltjesMeasureOfMono b < δ := by
  by_cases hbot : 𝓝[<] t = ⊥
  · obtain ⟨p, hp⟩ := (nhdsLT_eq_bot_iff.1 hbot).resolve_left fun h ↦ (h s).not_gt hst
    refine ⟨p, ⟨hp.le_of_lt hst, hp.lt⟩, ?_⟩
    rw [hp.Ioc_eq]
    simpa [integral_singleton] using hδ
  have : (𝓝[<] t).NeBot := ⟨hbot⟩
  have key {c : R → ℝ} (hc : Monotone c) (hc_rc : IsRightContinuous c)
      (hhc : IntegrableOn h (Ioc s t) (stieltjesMeasureOfMono c)) :
      Tendsto (fun v ↦ ∫ u in Ioc v t, |h u - h t| ∂stieltjesMeasureOfMono c)
        (𝓝[<] t) (𝓝 0) := by
    have hconst : IntegrableOn (fun _ ↦ h t) (Ioc s t) (stieltjesMeasureOfMono c) :=
      integrableOn_const (by simp [hc.stieltjesMeasureOfMono_Ioc hc_rc])
    have hint : IntegrableOn (fun u ↦ |h u - h t|) (Ioc s t) (stieltjesMeasureOfMono c) :=
      (hhc.sub hconst).abs
    have hev : ∀ᶠ v in 𝓝[<] t, v ∈ Ioo s t := Ioo_mem_nhdsLT hst
    have hlim : Tendsto (fun v ↦ ∫ u in Ioc s t, (Ioc v t).indicator (fun u ↦ |h u - h t|) u
        ∂stieltjesMeasureOfMono c) (𝓝[<] t) (𝓝 (∫ _ in Ioc s t, 0 ∂stieltjesMeasureOfMono c)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ |h u - h t|)
        (.of_forall fun v ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc)
        (.of_forall fun v ↦ .of_forall fun u ↦ ?_) hint ?_
      · exact (norm_indicator_le_norm_self _ _).trans (by simp)
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
        rcases hu.2.eq_or_lt with rfl | hut
        · refine tendsto_const_nhds.congr fun v ↦ ?_
          by_cases hv : u ∈ Ioc v u <;> simp [hv]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hut] with v hv
          exact (indicator_of_notMem (fun hu' : u ∈ Ioc v t ↦ hu'.1.not_gt hv.1) _).symm
    rw [integral_zero] at hlim
    refine hlim.congr' (hev.mono fun v hv ↦ ?_)
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_left hv.1.le)]
  have hsum := (key ha ha_rc hha).add (key hb hb_rc hhb)
  rw [add_zero] at hsum
  obtain ⟨v, hv, hvs⟩ := ((hsum.eventually_lt_const hδ).and (Ioo_mem_nhdsLT hst)).exists
  exact ⟨v, ⟨hvs.1.le, hvs.2⟩, hv⟩

/-- On the right of a point of right-continuity of `h`, the oscillation integral of
`mul_sub_le_setIntegral_add` is at most `ε` times the mass of the interval. -/
private lemma eventually_setIntegral_abs_sub_le (ha : Monotone a) (ha_rc : IsRightContinuous a)
    {c : R} (hh : ContinuousWithinAt h (Ioi c) c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] c, ∫ u in Ioc c w, |h u - h w| ∂stieltjesMeasureOfMono a
      ≤ ε * (a w - a c) := by
  by_cases hbot : 𝓝[>] c = ⊥
  · simp [hbot]
  obtain ⟨d, hd⟩ : ∃ d, c < d := by
    by_contra! hmax
    exact hbot (nhdsGT_eq_bot_iff.2 (.inl hmax))
  have hclose : ∀ᶠ u in 𝓝[>] c, |h u - h c| < ε / 2 := by
    simpa [Real.dist_eq] using hh.eventually (Metric.ball_mem_nhds (h c) (half_pos hε))
  obtain ⟨e, he, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hd).1 hclose
  filter_upwards [Ioo_mem_nhdsGT he] with w hw
  have hmass := ha.stieltjesMeasureOfMono_Ioc ha_rc c w
  have hbound : ∀ u ∈ Ioc c w, ‖|h u - h w|‖ ≤ ε := fun u hu ↦ by
    have h₁ : |h u - h c| < ε / 2 := hsub ⟨hu.1, hu.2.trans_lt hw.2⟩
    have h₂ : |h w - h c| < ε / 2 := hsub hw
    rw [Real.norm_eq_abs, abs_abs]
    rw [abs_lt] at h₁ h₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (by simp [hmass]) hbound).trans_eq ?_)
  rw [measureReal_def, hmass, ENNReal.toReal_ofReal (sub_nonneg.2 (ha hw.1.le))]

/-- The convexity inequality up to an error, for a function `h` which selects a subgradient of `f`
along `a - b`. -/
private lemma sub_le_setIntegral_add_of_forall_sub_le {f : ℝ → ℝ} (ha : Monotone a)
    (ha_rc : IsRightContinuous a) (hb : Monotone b) (hb_rc : IsRightContinuous b)
    (hst : s ≤ t) (hh : IsRightContinuous h)
    (hfh : ∀ v w, f (a w - b w) - f (a v - b v) ≤ h w * ((a w - b w) - (a v - b v)))
    (hha : IntegrableOn h (Ioc s t) (stieltjesMeasureOfMono a))
    (hhb : IntegrableOn h (Ioc s t) (stieltjesMeasureOfMono b)) {ε : ℝ} (hε : 0 < ε) :
    f (a t - b t) - f (a s - b s) ≤
      ((∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono a)
        - ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono b)
      + ε * ((a t - a s) + (b t - b s)) := by
  set J : R → R → ℝ := fun v w ↦ (∫ u in Ioc v w, h u ∂stieltjesMeasureOfMono a)
    - ∫ u in Ioc v w, h u ∂stieltjesMeasureOfMono b with hJ
  have hJadd {v w : R} (hv : s ≤ v) (hvw : v ≤ w) (hw : w ≤ t) : J s w = J s v + J v w := by
    simp only [hJ, ← setIntegral_Ioc_add_setIntegral_Ioc hv hvw
        (hha.mono_set (Ioc_subset_Ioc_right hw)),
      ← setIntegral_Ioc_add_setIntegral_Ioc hv hvw (hhb.mono_set (Ioc_subset_Ioc_right hw))]
    ring
  have hstep {v w : R} (hv : s ≤ v) (hvw : v ≤ w) (hw : w ≤ t) := (hfh v w).trans
    (mul_sub_le_setIntegral_add ha ha_rc hb hb_rc hvw (hha.mono_set (Ioc_subset_Ioc hv hw))
      (hhb.mono_set (Ioc_subset_Ioc hv hw)))
  -- `U` is the set of times at which the inequality fails, and `c` its infimum.
  set U : Set R := {u ∈ Icc s t | J s u + ε * ((a u - a s) + (b u - b s))
    < f (a u - b u) - f (a s - b s)}
  by_contra! hcon
  have hUcl : closure U ⊆ Icc s t := closure_minimal (sep_subset _ _) isClosed_Icc
  obtain ⟨c, hcU, hcmin⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure hUcl).exists_isLeast
    ⟨t, subset_closure ⟨right_mem_Icc.2 hst, hcon⟩⟩
  have hc := hUcl hcU
  have hlt {v : R} (hv : s ≤ v) (hvc : v < c) :
      f (a v - b v) - f (a s - b s) ≤ J s v + ε * ((a v - a s) + (b v - b s)) :=
    not_lt.1 fun h' ↦ hvc.not_ge (hcmin (subset_closure ⟨⟨hv, hvc.le.trans hc.2⟩, h'⟩))
  have hPc : f (a c - b c) - f (a s - b s) ≤ J s c + ε * ((a c - a s) + (b c - b s)) := by
    rcases hc.1.eq_or_lt with rfl | hsc
    · simp [hJ]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨v, hv, hvδ⟩ := exists_setIntegral_abs_sub_lt ha ha_rc hb hb_rc hsc
      (hha.mono_set (Ioc_subset_Ioc_right hc.2)) (hhb.mono_set (Ioc_subset_Ioc_right hc.2)) hδ
    have h₁ := hstep hv.1 hv.2.le hc.2
    have h₂ := hlt hv.1 hv.2
    have h₃ : 0 ≤ ε * ((a c - a v) + (b c - b v)) := mul_nonneg hε.le
      (add_nonneg (sub_nonneg.2 (ha hv.2.le)) (sub_nonneg.2 (hb hv.2.le)))
    rw [hJadd hv.1 hv.2.le hc.2]
    linarith
  have hright : ∀ᶠ w in 𝓝[>] c, w ∉ U := by
    filter_upwards [eventually_setIntegral_abs_sub_le ha ha_rc (hh c) hε,
      eventually_setIntegral_abs_sub_le hb hb_rc (hh c) hε,
      self_mem_nhdsWithin] with w h₁ h₂ hcw hwU
    have h₃ := hstep hc.1 (le_of_lt hcw) hwU.1.2
    have h₄ := hwU.2
    rw [hJadd hc.1 (le_of_lt hcw) hwU.1.2] at h₄
    linarith
  refine mem_closure_iff_frequently.1 hcU ?_
  filter_upwards [eventually_nhdsWithin_iff.1 hright] with w hw hwU
  rcases lt_trichotomy w c with h' | rfl | h'
  · exact hwU.2.not_ge (hlt hwU.1.1 h')
  · exact hwU.2.not_ge hPc
  · exact hw h' hwU

omit [CompactIccSpace R] in
/-- A continuous function of `a - b` is integrable on `(s, t]` for the Stieltjes measure of a
monotone function, because `a - b` is bounded there. -/
private lemma integrableOn_comp_sub {g : ℝ → ℝ} (hg : Continuous g) (ha : Monotone a)
    (hb : Monotone b) (c : R → ℝ) (s t : R) :
    IntegrableOn (fun u ↦ g (a u - b u)) (Ioc s t) (stieltjesMeasureOfMono c) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a s - b t) (b := a t - b s)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Measure.integrableOn_of_bounded (M := C) (stieltjesMeasureOfMono_Ioc_ne_top _ _ _)
    (hg.measurable.comp (ha.measurable.sub hb.measurable)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hC _ ?_)
  exact ⟨sub_le_sub (ha hu.1.le) (hb hu.2), sub_le_sub (ha hu.2) (hb hu.1.le)⟩

/-- **Convexity inequality for Stieltjes measures.** Let `a` and `b` be monotone right-continuous
functions and let `f` be a convex function of class `C¹`. Then the increment of `f ∘ (a - b)` over
`(s, t]` is at most the integral of `f' ∘ (a - b)` over `(s, t]` against `da - db`. The derivative
is evaluated at the present value of `a - b`, so no left limit appears. The index may have gaps. -/
theorem ConvexOn.sub_le_setIntegral_deriv_stieltjesMeasureOfMono {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hf' : ContDiff ℝ 1 f) (ha : Monotone a) (ha_rc : IsRightContinuous a)
    (hb : Monotone b) (hb_rc : IsRightContinuous b) (hst : s ≤ t) :
    f (a t - b t) - f (a s - b s) ≤
      (∫ u in Ioc s t, deriv f (a u - b u) ∂stieltjesMeasureOfMono a)
        - ∫ u in Ioc s t, deriv f (a u - b u) ∂stieltjesMeasureOfMono b := by
  have hderiv : Continuous (deriv f) := hf'.continuous_deriv_one
  have hdiff (x : ℝ) : HasDerivAt f (deriv f x) x := (hf'.differentiable one_ne_zero x).hasDerivAt
  have hsub (x y : ℝ) : f y - f x ≤ deriv f y * (y - x) := by
    have h := hf.add_rightDeriv_mul_sub_le (x := y) (y := x) (by simp) (mem_univ x)
    rw [(hdiff y).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)] at h
    linarith
  have hrc : IsRightContinuous fun u ↦ deriv f (a u - b u) := fun u ↦
    hderiv.continuousAt.comp_continuousWithinAt ((ha_rc u).sub (hb_rc u))
  -- The error `ε * V`, with `V` the total mass of `(s, t]`, is arbitrarily small.
  set V := (a t - a s) + (b t - b s) with hV
  have hV0 : 0 ≤ V := add_nonneg (sub_nonneg.2 (ha hst)) (sub_nonneg.2 (hb hst))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmain := sub_le_setIntegral_add_of_forall_sub_le ha ha_rc hb hb_rc hst hrc
    (fun _ _ ↦ hsub _ _) (integrableOn_comp_sub hderiv ha hb a s t)
    (integrableOn_comp_sub hderiv ha hb b s t) (ε := ε / (V + 1)) (by positivity)
  refine hmain.trans (add_le_add_right ?_ _)
  rw [← hV, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Convexity inequality for Stieltjes measures, for nonnegative integrals.** Let `a` and `b` be
monotone right-continuous functions and let `f` be a nonnegative nondecreasing convex function of
class `C¹`. Then `f ∘ (a - b)` at `t`, plus the integral of `f' ∘ (a - b)` over `(s, t]` for `db`,
is at most `f ∘ (a - b)` at `s`, plus the integral of `f' ∘ (a - b)` over `(s, t]` for `da`. -/
theorem ConvexOn.ofReal_add_setLIntegral_deriv_stieltjesMeasureOfMono_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hf' : ContDiff ℝ 1 f) (hf_mono : Monotone f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (ha : Monotone a) (ha_rc : IsRightContinuous a)
    (hb : Monotone b) (hb_rc : IsRightContinuous b) (hst : s ≤ t) :
    ENNReal.ofReal (f (a t - b t))
        + ∫⁻ u in Ioc s t, ENNReal.ofReal (deriv f (a u - b u)) ∂stieltjesMeasureOfMono b
      ≤ ENNReal.ofReal (f (a s - b s))
        + ∫⁻ u in Ioc s t, ENNReal.ofReal (deriv f (a u - b u)) ∂stieltjesMeasureOfMono a := by
  have h_eq (c : R → ℝ) :
      ∫⁻ u in Ioc s t, ENNReal.ofReal (deriv f (a u - b u)) ∂stieltjesMeasureOfMono c
        = ENNReal.ofReal (∫ u in Ioc s t, deriv f (a u - b u) ∂stieltjesMeasureOfMono c) :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_comp_sub hf'.continuous_deriv_one ha hb c s t)
      (ae_of_all _ fun _ ↦ hf_mono.deriv_nonneg)).symm
  have h_nonneg (c : R → ℝ) :
      0 ≤ ∫ u in Ioc s t, deriv f (a u - b u) ∂stieltjesMeasureOfMono c :=
    integral_nonneg fun _ ↦ hf_mono.deriv_nonneg
  rw [h_eq, h_eq, ← ENNReal.ofReal_add (hf_nonneg _) (h_nonneg b),
    ← ENNReal.ofReal_add (hf_nonneg _) (h_nonneg a)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [hf.sub_le_setIntegral_deriv_stieltjesMeasureOfMono hf' ha ha_rc hb hb_rc hst]
