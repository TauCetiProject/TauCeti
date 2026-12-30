/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.SpecialFunctions.RadialCutoff
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Growth of integrals over sublevel sets from an Euler inequality for cutoffs

Let `f` be a nonnegative function on a measurable set `U`, for instance the distance to a point
composed with a map, whose sublevel sets `{x ∈ U | f x ≤ t}`, `t < r`, are compact, and let `e` be a
nonnegative density on `U`. This file proves the integration step common to monotonicity formulas:
if the smoothed integrals

`I_χ(t) = ∫_U χ(f² / t²) e`

satisfy the almost-Euler inequality `(k - c t) I_χ(t) ≤ t I_χ'(t)` for all nonincreasing `C¹`
cutoffs `χ` vanishing on `(1, ∞)`, then `t ↦ e^{c t} (∫_{f < t} e) / t ^ k` is nondecreasing on
`(0, r)` (`TauCeti.monotoneOn_exp_mul_setIntegral_sep_lt_div_pow`).

Smoothing the indicator of the sublevel set makes `I_χ` differentiable without the coarea formula,
and integration by parts against `χ(f² / t²)` proves the hypothesis in the applications, such as
the monotonicity of the area of a pseudoholomorphic curve in balls.

## Main results

* `TauCeti.integrableOn_comp_sq_div_sq_mul`: the smoothed density is integrable.
* `TauCeti.hasDerivAt_setIntegral_comp_sq_div_sq_mul`: `I_χ` is differentiable on `(0, r)`, with
  the derivative taken under the integral.
* `TauCeti.monotoneOn_exp_mul_setIntegral_comp_sq_div_sq_mul_div_pow`: monotonicity of
  `e^{c t} I_χ(t) / t ^ k` for one cutoff.
* `TauCeti.monotoneOn_exp_mul_setIntegral_sep_lt_div_pow`: monotonicity of
  `e^{c t} (∫_{f < t} e) / t ^ k`.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

private theorem one_lt_sq_div_sq {a t : ℝ} (ht : 0 < t) (h : t < a) : 1 < a ^ 2 / t ^ 2 :=
  (one_lt_div (by positivity)).2 (pow_lt_pow_left₀ h ht.le two_ne_zero)

private theorem one_le_sq_div_sq {a t : ℝ} (ht : 0 < t) (h : t ≤ a) : 1 ≤ a ^ 2 / t ^ 2 :=
  (one_le_div (by positivity)).2 (pow_le_pow_left₀ ht.le h 2)

/-- The derivative of `t ↦ χ (a / t²)`. -/
private theorem hasDerivAt_comp_div_sq {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (a : ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ χ (a / t ^ 2)) (deriv χ (a / t ^ 2) * (-2 * a / t ^ 3)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a / t ^ 2) (-2 * a / t ^ 3) t := by
    convert (hasDerivAt_const t a).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht) using 1
    simp
    field_simp
  exact ((hχ.differentiable one_ne_zero) _).hasDerivAt.comp t h1

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {U : Set X} {f e : X → ℝ} {χ : ℝ → ℝ} {r t : ℝ}

/-- The smoothed density `χ(f² / t²) e` is integrable on `U` when the sublevel set
`{x ∈ U | f x ≤ t}` is compact and the cutoff `χ` vanishes on `(1, ∞)`. -/
theorem integrableOn_comp_sq_div_sq_mul [T2Space X] (hU : MeasurableSet U)
    (hf : ContinuousOn f U) (he : ContinuousOn e U) (hχ : Continuous χ)
    (hχ1 : ∀ s, 1 < s → χ s = 0) (ht : 0 < t) (hK : IsCompact {x ∈ U | f x ≤ t}) :
    IntegrableOn (fun x ↦ χ (f x ^ 2 / t ^ 2) * e x) U μ :=
  integrableOn_comp_mul_of_isCompact_sep_le (ψ := fun s ↦ χ (s ^ 2 / t ^ 2)) hU hf he
    (by fun_prop) (fun _ hs ↦ hχ1 _ (one_lt_sq_div_sq ht hs)) hK

/-- **The smoothed integral is differentiable in the radius.** Let `f` and `e` be continuous on a
measurable set `U`, with `{x ∈ U | f x ≤ t}` compact for `t < r`, and let `χ` be a `C¹` cutoff
vanishing on `(1, ∞)`. Then the integral `∫_U χ(f² / t²) e` may be differentiated in `t ∈ (0, r)`
under the integral sign. -/
theorem hasDerivAt_setIntegral_comp_sq_div_sq_mul (hU : MeasurableSet U) (hf : ContinuousOn f U)
    (he : ContinuousOn e U) (hχ : ContDiff ℝ 1 χ) (hχ1 : ∀ s, 1 < s → χ s = 0)
    (hK : ∀ t < r, IsCompact {x ∈ U | f x ≤ t}) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 r) :
    HasDerivAt (fun t ↦ ∫ x in U, χ (f x ^ 2 / t ^ 2) * e x ∂μ)
      (∫ x in U, deriv χ (f x ^ 2 / t₀ ^ 2) * (-2 * f x ^ 2 / t₀ ^ 3) * e x ∂μ) t₀ := by
  have hcχ : Continuous χ := hχ.continuous
  have hcdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hfU : Continuous fun x : U ↦ f x := hf.domRestrict
  have heU : Continuous fun x : U ↦ e x := he.domRestrict
  have : IsFiniteMeasureOnCompacts (μ.comap ((↑) : U → X)) :=
    .comap' μ continuous_subtypeVal (.subtypeVal hU)
  -- For `t < ρ` the integrands vanish off the compact sublevel set at level `ρ`.
  obtain ⟨ρ, hρ₀, hρr⟩ := exists_between ht₀.2
  have hKU : IsCompact (((↑) : U → X) ⁻¹' {x ∈ U | f x ≤ ρ}) :=
    IsInducing.subtypeVal.isCompact_preimage' (hK ρ hρr) (by simp [sep_subset])
  have hD₁ : ContinuousOn (Function.uncurry fun (t : ℝ) (x : U) ↦
      deriv χ (f x ^ 2 / t ^ 2) * (-2 * f x ^ 2 / t ^ 3) * e x) (Ioo 0 ρ ×ˢ univ) := by
    have hf2 : Continuous fun p : ℝ × U ↦ f p.2 := hfU.comp continuous_snd
    have he2 : Continuous fun p : ℝ × U ↦ e p.2 := heU.comp continuous_snd
    have h0 (n : ℕ) : ∀ p ∈ Ioo 0 ρ ×ˢ (univ : Set U), p.1 ^ n ≠ 0 :=
      fun p hp ↦ pow_ne_zero n hp.1.1.ne'
    exact ((hcdχ.comp_continuousOn ((hf2.pow 2).continuousOn.div (by fun_prop) (h0 2))).mul
      (((hf2.pow 2).const_mul (-2)).continuousOn.div (by fun_prop) (h0 3))).mul he2.continuousOn
  have h := hasDerivAt_integral_of_compact_support (μ := μ.comap ((↑) : U → X))
    (D := fun t x ↦ χ (f x ^ 2 / t ^ 2) * e x) (Ioo_mem_nhds ht₀.1 hρ₀) hKU
    (fun t _ ↦ (hcχ.comp' ((hfU.fun_pow 2).div_const _)).fun_mul heU) hD₁
    (fun t ht x ↦ (hasDerivAt_comp_div_sq hχ _ ht.1.ne').mul_const _) fun t ht x hx ↦ by
      rw [hχ1 _ (one_lt_sq_div_sq ht.1 (ht.2.trans (not_le.1 fun h ↦ hx ⟨x.property, h⟩))),
        zero_mul]
  have hI (g : X → ℝ) := integral_subtype_comap (μ := μ) hU g
  exact (h.congr_deriv (hI fun x ↦ deriv χ (f x ^ 2 / t₀ ^ 2) * (-2 * f x ^ 2 / t₀ ^ 3) * e x))
    |>.congr_of_eventuallyEq (.of_forall fun t ↦ (hI fun x ↦ χ (f x ^ 2 / t ^ 2) * e x).symm)

/-- **Monotonicity of a smoothed integral.** Let `f` and `e` be continuous on a measurable set `U`,
with `{x ∈ U | f x ≤ t}` compact for `t < r`, and let `χ` be a `C¹` cutoff vanishing on `(1, ∞)`.
If `I(t) = ∫_U χ(f² / t²) e` satisfies the almost-Euler inequality `(k - c t) I(t) ≤ t I'(t)` on
`(0, r)`, then `e^{c t} I(t) / t ^ k` is nondecreasing there. -/
theorem monotoneOn_exp_mul_setIntegral_comp_sq_div_sq_mul_div_pow (hU : MeasurableSet U)
    (hf : ContinuousOn f U) (he : ContinuousOn e U) (hχ : ContDiff ℝ 1 χ)
    (hχ1 : ∀ s, 1 < s → χ s = 0) (hK : ∀ t < r, IsCompact {x ∈ U | f x ≤ t}) {k : ℕ} {c : ℝ}
    (hE : ∀ t ∈ Ioo 0 r, (k - c * t) * ∫ x in U, χ (f x ^ 2 / t ^ 2) * e x ∂μ ≤
      t * ∫ x in U, deriv χ (f x ^ 2 / t ^ 2) * (-2 * f x ^ 2 / t ^ 3) * e x ∂μ) :
    MonotoneOn (fun t ↦ Real.exp (c * t) * (∫ x in U, χ (f x ^ 2 / t ^ 2) * e x ∂μ) / t ^ k)
      (Ioo 0 r) := by
  have hI := fun t (ht : t ∈ Ioo 0 r) ↦
    hasDerivAt_setIntegral_comp_sq_div_sq_mul (μ := μ) hU hf he hχ hχ1 hK ht
  have hexp (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (c * t)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have hd := fun t (ht : t ∈ Ioo 0 r) ↦ (hexp t).fun_mul (hI t ht)
  -- The Euler inequality for `e^{c t} I(t)` has constant exponent `k`.
  have := monotoneOn_div_rpow_of_mul_le_mul_deriv (α := k) (convex_Ioo 0 r) (fun t ht ↦ ht.1)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (by simpa only [interior_Ioo] using hd) (by
      simp only [interior_Ioo]
      intro t ht
      have := mul_le_mul_of_nonneg_left (hE t ht) (Real.exp_pos (c * t)).le
      linarith)
  simpa only [Real.rpow_natCast] using this

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- On `U`, the density smoothed by a cutoff `χ ≤ 1` vanishing on `[1, ∞)` is at most the density
restricted to the sublevel set. -/
private theorem comp_sq_div_sq_mul_le_indicator (he0 : ∀ x ∈ U, 0 ≤ e x) (hχle : ∀ s, χ s ≤ 1)
    (hχ1 : ∀ s, 1 ≤ s → χ s = 0) (ht : 0 < t) {x : X} (hx : x ∈ U) :
    χ (f x ^ 2 / t ^ 2) * e x ≤ {x ∈ U | f x < t}.indicator e x := by
  by_cases hxS : x ∈ {x ∈ U | f x < t}
  · rw [indicator_of_mem hxS]
    exact mul_le_of_le_one_left (he0 x hx) (hχle _)
  · rw [indicator_of_notMem hxS,
      hχ1 _ (one_le_sq_div_sq ht (not_lt.1 fun h ↦ hxS ⟨hx, h⟩)), zero_mul]

/-- The integrals smoothed by the cutoffs `TauCeti.radialCutoffDeriv n` at radius `t` converge to
the integral over the sublevel set `{x ∈ U | f x < t}`. -/
private theorem tendsto_setIntegral_radialCutoffDeriv [T2Space X] (hU : MeasurableSet U)
    (hf : ContinuousOn f U) (he : ContinuousOn e U) (hf0 : ∀ x ∈ U, 0 ≤ f x)
    (he0 : ∀ x ∈ U, 0 ≤ e x) (ht : 0 < t) (hK : IsCompact {x ∈ U | f x ≤ t}) :
    Tendsto (fun n : ℕ ↦ ∫ x in U, radialCutoffDeriv n (f x ^ 2 / t ^ 2) * e x ∂μ) atTop
      (𝓝 (∫ x in U, {x ∈ U | f x < t}.indicator e x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (integrableOn_comp_sq_div_sq_mul hU hf he
      (contDiff_radialCutoffDeriv n (n := 0)).continuous
      (fun s hs ↦ radialCutoffDeriv_of_one_le hs.le) ht hK).aestronglyMeasurable)
    ((he.integrableOn_sep_lt hK).integrable_indicator (hf.measurableSet_sep_lt hU t)).integrableOn
    (fun n ↦ ae_restrict_of_forall_mem hU fun x hx ↦ ?_)
    (ae_restrict_of_forall_mem hU fun x hx ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (radialCutoffDeriv_nonneg _ _) (he0 x hx))]
    exact comp_sq_div_sq_mul_le_indicator he0 (radialCutoffDeriv_le_one n)
      (fun s ↦ radialCutoffDeriv_of_one_le) ht hx
  · have h := (tendsto_radialCutoffDeriv (f x ^ 2 / t ^ 2)).mul_const (e x)
    by_cases hxt : f x < t
    · have hlt : f x ^ 2 / t ^ 2 < 1 :=
        (div_lt_one (by positivity)).2 (pow_lt_pow_left₀ hxt (hf0 x hx) two_ne_zero)
      simpa [indicator, hx, hxt, hlt] using h
    · simpa [indicator, hxt, (one_le_sq_div_sq ht (not_lt.1 hxt)).not_gt] using h

/-- **Growth of integrals over sublevel sets.** Let `f ≥ 0` and `e ≥ 0` be continuous on a
measurable set `U`, with `{x ∈ U | f x ≤ t}` compact for `t < r`. Suppose that for every
nonincreasing `C¹` cutoff `χ` vanishing on `(1, ∞)` the smoothed integral `I(t) = ∫_U χ(f² / t²) e`
satisfies `(k - c t) I(t) ≤ t I'(t)` for `0 < t < r`. Then `e^{c t} (∫_{f < t} e) / t ^ k` is
nondecreasing in `t ∈ (0, r)`. -/
theorem monotoneOn_exp_mul_setIntegral_sep_lt_div_pow [T2Space X] (hU : MeasurableSet U)
    (hf : ContinuousOn f U) (he : ContinuousOn e U) (hf0 : ∀ x ∈ U, 0 ≤ f x)
    (he0 : ∀ x ∈ U, 0 ≤ e x) (hK : ∀ t < r, IsCompact {x ∈ U | f x ≤ t}) {k : ℕ} {c : ℝ}
    (hE : ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → Antitone χ → (∀ s, 1 < s → χ s = 0) → ∀ t ∈ Ioo 0 r,
      (k - c * t) * ∫ x in U, χ (f x ^ 2 / t ^ 2) * e x ∂μ ≤
        t * ∫ x in U, deriv χ (f x ^ 2 / t ^ 2) * (-2 * f x ^ 2 / t ^ 3) * e x ∂μ) :
    MonotoneOn (fun t ↦ Real.exp (c * t) * (∫ x in {x ∈ U | f x < t}, e x ∂μ) / t ^ k)
      (Ioo 0 r) := by
  have hset (t : ℝ) : ∫ x in U, {x ∈ U | f x < t}.indicator e x ∂μ =
      ∫ x in {x ∈ U | f x < t}, e x ∂μ := by
    rw [setIntegral_indicator (hf.measurableSet_sep_lt hU t), inter_eq_right.2 (sep_subset _ _)]
  have hlim {t : ℝ} (ht : t ∈ Ioo 0 r) := ((tendsto_setIntegral_radialCutoffDeriv (μ := μ) hU hf
    he hf0 he0 ht.1 (hK t ht.2)).const_mul (Real.exp (c * t))).div_const (t ^ k)
  simp only [hset] at hlim
  -- Let the cutoffs increase to the indicator of `(-∞, 1)`.
  refine fun s hs t ht hst ↦ le_of_tendsto_of_tendsto' (hlim hs) (hlim ht) fun n ↦ ?_
  have hχ : ContDiff ℝ 1 (radialCutoffDeriv n) := contDiff_radialCutoffDeriv n (n := 1)
  have hχ1 : ∀ s, 1 < s → radialCutoffDeriv n s = 0 := fun s hs ↦ radialCutoffDeriv_of_one_le hs.le
  exact monotoneOn_exp_mul_setIntegral_comp_sq_div_sq_mul_div_pow hU hf he hχ hχ1 hK
    (hE _ hχ (antitone_radialCutoffDeriv n) hχ1) hs ht hst

end TauCeti
