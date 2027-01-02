/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Grönwall's inequality with a time-dependent forcing term

Mathlib's Grönwall inequality `norm_le_gronwallBound_of_norm_deriv_right_le` bounds a function
whose right derivative satisfies `‖f'‖ ≤ K ‖f‖ + ε` with a constant `ε`. This file allows the
forcing term to vary in time: if `‖f' t‖ ≤ K ‖f t‖ + δ t` on `[a, b)` with `δ` continuous on
`[a, b]`, then on `[a, b]`

  `‖f t‖ ≤ ‖f a‖ exp (K (t - a)) + ∫ s in a..t, exp (K (t - s)) δ s`,

which is the solution of the comparison equation `B' = K B + δ` with `B a = ‖f a‖`
(`TauCeti.norm_le_mul_exp_add_integral_of_norm_deriv_right_le`). That this function solves the
comparison equation is `TauCeti.hasDerivAt_mul_exp_add_integral_exp_mul`.

For a real function a one-sided bound `f' ≤ K f + δ` on the open interval suffices, with `δ` only
integrable and `K` of any sign, and gives the same bound for `f b`
(`TauCeti.le_mul_exp_add_integral_of_hasDerivWithinAt_le`). If `K` and `δ` are nonnegative, then
`f b ≤ exp (K (b - a)) (f a + ∫ s in a..b, δ s)`
(`TauCeti.le_exp_mul_add_integral_of_hasDerivWithinAt_le_of_nonneg`), the form used in energy
estimates. An energy `e ≥ 0` often satisfies `e' ≤ 2 (K e + δ √e)`; the resulting bound of `√e` is
`TauCeti.sqrt_le_exp_mul_add_integral_of_hasDerivWithinAt_le`, and
`TauCeti.sqrt_le_exp_mul_add_abs_integral_of_abs_deriv_le` in both time directions.

Applied to the difference of an integral curve `γ₁` of a field `u` and an integral curve `γ₂` of a
spatially `K`-Lipschitz field `w`, it bounds their distance on `[a, b]` by
`dist (γ₁ a) (γ₂ a) exp (K (t - a)) + ∫ s in a..t, exp (K (t - s)) δ s` whenever the defect
`dist (u s (γ₁ s)) (w s (γ₁ s))` of `w` along `γ₁` is at most `δ s`
(`IsIntegralCurveOn.dist_le_mul_exp_add_integral`). It suffices that `w` be `K`-Lipschitz on
sets containing both curves (`IsIntegralCurveOn.dist_le_mul_exp_add_integral_of_mem`). These two
results follow Mathlib's `dist_le_of_approx_trajectories_ODE_of_mem` and
`dist_le_of_approx_trajectories_ODE`, generalizing them from a constant to a time-dependent
defect. No Lipschitz condition is placed on `u`, and the defect is measured along `γ₁` only. This
is the form of Grönwall's inequality behind error bounds for perturbed differential equations,
such as the comparison of the flows of an exact and an approximate vector field.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd ed., Springer, 1993, Section I.10: differential inequalities, and the fundamental lemma
  bounding the error of an approximate solution with a constant defect.
-/

public section

open Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TauCeti

/-- **Grönwall's inequality with a time-dependent forcing term.** If `f` is continuous on
`[a, b]`, has right derivative `f' t` at every `t ∈ [a, b)`, and `‖f' t‖ ≤ K ‖f t‖ + δ t` there
with `δ` continuous on `[a, b]`, then `‖f t‖` is bounded on `[a, b]` by the solution
`‖f a‖ exp (K (t - a)) + ∫ s in a..t, exp (K (t - s)) δ s` of `B' = K B + δ`, `B a = ‖f a‖`. -/
theorem norm_le_mul_exp_add_integral_of_norm_deriv_right_le {f f' : ℝ → E} {δ : ℝ → ℝ}
    {a b K : ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t) (hδ : ContinuousOn δ (Icc a b))
    (bound : ∀ t ∈ Ico a b, ‖f' t‖ ≤ K * ‖f t‖ + δ t) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ ‖f a‖ * Real.exp (K * (t - a)) + ∫ s in a..t, Real.exp (K * (t - s)) * δ s := by
  have hab : a ≤ b := ht.1.trans ht.2
  -- extend `δ` continuously to the whole line by its values at the endpoints
  set g : ℝ → ℝ := fun s ↦ δ (projIcc a b hab s)
  have hg : Continuous g := hδ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun s ↦ (projIcc a b hab s).property
  have hgδ : EqOn g δ (Icc a b) := fun s hs ↦ by simp only [g, projIcc_of_mem hab hs]
  set B : ℝ → ℝ := fun r ↦ ‖f a‖ * Real.exp (K * (r - a)) +
    ∫ s in a..r, Real.exp (K * (r - s)) * g s
  -- the perturbed barriers `B + ε exp ((K + 1) (r - a))` with `ε > 0` dominate `‖f‖`
  have hε (ε : ℝ) (hε : 0 < ε) : ‖f t‖ ≤ B t + ε * Real.exp ((K + 1) * (t - a)) := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary hf hf' ?_
      (fun r ↦ (hasDerivAt_mul_exp_add_integral_exp_mul hg a ‖f a‖ K r).add
        ((((hasDerivAt_id r).sub_const a).const_mul (K + 1)).exp.const_mul ε)) ?_ ht
    · simp [hε.le]
    · intro r hr hfr
      have hpos : 0 < ε * Real.exp ((K + 1) * (r - a)) := mul_pos hε (Real.exp_pos _)
      have hδr : δ r = g r := (hgδ (Ico_subset_Icc_self hr)).symm
      simp only [Pi.add_apply, id_eq] at hfr
      have hb := bound r hr
      rw [hfr, hδr] at hb
      simp only [id_eq, mul_one]
      linarith
  have hBt : B t = ‖f a‖ * Real.exp (K * (t - a)) +
      ∫ s in a..t, Real.exp (K * (t - s)) * δ s := by
    refine congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht.1] at hs
    simp only [hgδ ⟨hs.1, hs.2.trans ht.2⟩]
  refine hBt ▸ le_iff_forall_pos_le_add.mpr fun η hη ↦ ?_
  have hexp := Real.exp_pos ((K + 1) * (t - a))
  simpa [div_mul_cancel₀ η hexp.ne'] using hε (η / Real.exp ((K + 1) * (t - a))) (by positivity)

/-- **One-sided Grönwall inequality with an integrable forcing term.** If `f : ℝ → ℝ` is continuous
on `[a, b]`, has right derivative `f' t` at every `t ∈ (a, b)`, and `f' t ≤ K f t + δ t` there with
`δ` integrable on `[a, b]`, then `f b ≤ f a exp (K (b - a)) + ∫ s in a..b, exp (K (b - s)) δ s`. -/
theorem le_mul_exp_add_integral_of_hasDerivWithinAt_le {f f' δ : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hδ : MeasureTheory.IntegrableOn δ (Icc a b)) (bound : ∀ t ∈ Ioo a b, f' t ≤ K * f t + δ t) :
    f b ≤ f a * Real.exp (K * (b - a)) + ∫ s in a..b, Real.exp (K * (b - s)) * δ s := by
  have hcont : Continuous fun s ↦ Real.exp (K * (b - s)) := by fun_prop
  have hexp (t : ℝ) :
      HasDerivAt (fun s ↦ Real.exp (K * (b - s))) (Real.exp (K * (b - t)) * -K) t := by
    simpa using (((hasDerivAt_id t).const_sub b).const_mul K).exp
  -- the function `exp (K (b - s)) f s` has right derivative at most `exp (K (b - s)) δ s`
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (hcont.continuousOn.mul hf) (fun t ht ↦ (hexp t).hasDerivWithinAt.mul (hf' t ht))
    (hδ.continuousOn_mul hcont.continuousOn isCompact_Icc) fun t ht ↦ by
      linarith [mul_le_mul_of_nonneg_left (bound t ht) (Real.exp_nonneg (K * (b - t)))]
  simp only [Pi.mul_apply, sub_self, mul_zero, Real.exp_zero, one_mul] at h
  linarith

/-- **One-sided Grönwall inequality, energy form.** If `f : ℝ → ℝ` is continuous on `[a, b]`, has
right derivative `f' t` at every `t ∈ (a, b)`, and `f' t ≤ K f t + δ t` there with `K ≥ 0` and
`δ ≥ 0` integrable on `[a, b]`, then `f b ≤ exp (K (b - a)) (f a + ∫ s in a..b, δ s)`. -/
theorem le_exp_mul_add_integral_of_hasDerivWithinAt_le_of_nonneg {f f' δ : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hδ : MeasureTheory.IntegrableOn δ (Icc a b)) (hK : 0 ≤ K)
    (hδ₀ : ∀ t ∈ Ioo a b, 0 ≤ δ t) (bound : ∀ t ∈ Ioo a b, f' t ≤ K * f t + δ t) :
    f b ≤ Real.exp (K * (b - a)) * (f a + ∫ s in a..b, δ s) := by
  refine (le_mul_exp_add_integral_of_hasDerivWithinAt_le hab hf hf' hδ bound).trans ?_
  rw [mul_add, mul_comm (f a), add_le_add_iff_left, ← intervalIntegral.integral_const_mul]
  have hδ' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hδ
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab
    (hδ'.continuousOn_mul (by fun_prop)) (hδ'.const_mul _) fun s hs ↦ ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le b) hK)) (hδ₀ s hs)

/-- **Grönwall's inequality for the square root of an energy.** Let `e ≥ 0` be continuous on
`[a, b]` with right derivative `e' t ≤ 2 (K e t + δ t √(e t))` at every `t ∈ (a, b)`, where `K ≥ 0`
and `δ ≥ 0` is integrable on `[a, b]`. Then `√(e b) ≤ exp (K (b - a)) (√(e a) + ∫ s in a..b, δ s)`.
The function `√e` need not be differentiable where `e` vanishes. -/
theorem sqrt_le_exp_mul_add_integral_of_hasDerivWithinAt_le {e e' δ : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (he : ContinuousOn e (Icc a b))
    (he' : ∀ t ∈ Ioo a b, HasDerivWithinAt e (e' t) (Ioi t) t) (he₀ : ∀ t ∈ Icc a b, 0 ≤ e t)
    (hδ : MeasureTheory.IntegrableOn δ (Icc a b)) (hK : 0 ≤ K) (hδ₀ : ∀ t ∈ Ioo a b, 0 ≤ δ t)
    (bound : ∀ t ∈ Ioo a b, e' t ≤ 2 * (K * e t + δ t * √(e t))) :
    √(e b) ≤ Real.exp (K * (b - a)) * (√(e a) + ∫ s in a..b, δ s) := by
  -- The inequality for `√(e + ε)`, which is differentiable.
  have key (ε : ℝ) (hε : 0 < ε) :
      √(e b + ε) ≤ Real.exp (K * (b - a)) * (√(e a + ε) + ∫ s in a..b, δ s) := by
    have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < e t + ε := add_pos_of_nonneg_of_pos (he₀ t ht) hε
    refine le_exp_mul_add_integral_of_hasDerivWithinAt_le_of_nonneg
      (f := fun t ↦ √(e t + ε)) (f' := fun t ↦ e' t / (2 * √(e t + ε))) hab
      (he.add continuousOn_const).sqrt (fun t ht ↦ ((he' t ht).add_const ε).sqrt
        (hpos t (Ioo_subset_Icc_self ht)).ne') hδ hK hδ₀ fun t ht ↦ ?_
    have ht' := Ioo_subset_Icc_self ht
    have hy : 0 < √(e t + ε) := Real.sqrt_pos.2 (hpos t ht')
    rw [div_le_iff₀ (by positivity)]
    have h₁ : K * e t ≤ K * √(e t + ε) ^ 2 := by
      rw [Real.sq_sqrt (hpos t ht').le]
      exact mul_le_mul_of_nonneg_left (by linarith) hK
    have h₂ : δ t * √(e t) ≤ δ t * √(e t + ε) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (hδ₀ t ht)
    linarith [bound t ht]
  have hlim (t : ℝ) : Filter.Tendsto (fun ε ↦ √(e t + ε)) (nhdsWithin 0 (Ioi 0))
      (nhds √(e t)) := by
    have h : Continuous fun ε ↦ √(e t + ε) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (hlim b) (((hlim a).add_const _).const_mul _)
    (Filter.eventually_of_mem self_mem_nhdsWithin key)

/-- **Grönwall's inequality for the square root of an energy, in both time directions.** Let
`e ≥ 0` be continuous on `[a, b]` and differentiable on `(a, b)` with
`|e' t| ≤ 2 (K e t + δ t √(e t))`, where `K ≥ 0` and `δ ≥ 0` is integrable on `[a, b]`. Then
`√(e t) ≤ exp (K |t - s|) (√(e s) + |∫ r in s..t, δ r|)` for all `s, t ∈ [a, b]`. -/
theorem sqrt_le_exp_mul_add_abs_integral_of_abs_deriv_le {e e' δ : ℝ → ℝ} {a b K s t : ℝ}
    (he : ContinuousOn e (Icc a b)) (he' : ∀ r ∈ Ioo a b, HasDerivAt e (e' r) r)
    (he₀ : ∀ r ∈ Icc a b, 0 ≤ e r) (hδ : MeasureTheory.IntegrableOn δ (Icc a b)) (hK : 0 ≤ K)
    (hδ₀ : ∀ r ∈ Ioo a b, 0 ≤ δ r)
    (bound : ∀ r ∈ Ioo a b, |e' r| ≤ 2 * (K * e r + δ r * √(e r)))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    √(e t) ≤ Real.exp (K * |t - s|) * (√(e s) + |∫ r in s..t, δ r|) := by
  rcases le_total s t with hst | hts
  · have hI := Icc_subset_Icc hs.1 ht.2
    have hO := Ioo_subset_Ioo hs.1 ht.2
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    refine (sqrt_le_exp_mul_add_integral_of_hasDerivWithinAt_le hst (he.mono hI)
      (fun r hr ↦ (he' r (hO hr)).hasDerivWithinAt) (fun r hr ↦ he₀ r (hI hr)) (hδ.mono_set hI) hK
      (fun r hr ↦ hδ₀ r (hO hr)) fun r hr ↦ (le_abs_self _).trans (bound r (hO hr))).trans ?_
    gcongr
    exact le_abs_self _
  · -- Reverse time.
    have hI := Icc_subset_Icc ht.1 hs.2
    have hO := Ioo_subset_Ioo ht.1 hs.2
    have hnI {r : ℝ} (hr : r ∈ Icc (-s) (-t)) : -r ∈ Icc a b :=
      hI ⟨le_neg_of_le_neg hr.2, neg_le.1 hr.1⟩
    have hnO {r : ℝ} (hr : r ∈ Ioo (-s) (-t)) : -r ∈ Ioo a b :=
      hO ⟨lt_neg_of_lt_neg hr.2, neg_lt.1 hr.1⟩
    have hδ' : MeasureTheory.IntegrableOn (fun r ↦ δ (-r)) (Icc (-s) (-t)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hts)).1
        ((IntervalIntegrable.iff_comp_neg).1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).2 (hδ.mono_set hI)).symm)
    have h := sqrt_le_exp_mul_add_integral_of_hasDerivWithinAt_le (e := fun r ↦ e (-r))
      (e' := fun r ↦ -e' (-r)) (neg_le_neg hts) (he.comp continuousOn_neg fun r hr ↦ hnI hr)
      (fun r hr ↦ by
        simpa [Function.comp_def] using
          ((he' (-r) (hnO hr)).comp r (hasDerivAt_neg r)).hasDerivWithinAt)
      (fun r hr ↦ he₀ _ (hnI hr)) hδ' hK (fun r hr ↦ hδ₀ _ (hnO hr))
      fun r hr ↦ (neg_le_abs _).trans (bound _ (hnO hr))
    rw [intervalIntegral.integral_comp_neg fun r ↦ δ r] at h
    simp only [neg_neg, show -t - -s = s - t by ring] at h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts), intervalIntegral.integral_symm, abs_neg]
    refine h.trans ?_
    gcongr
    exact le_abs_self _

end TauCeti

/-- **Distance between an integral curve and an approximate one.** Let `γ₁` be an integral curve
of `u` and `γ₂` an integral curve of `w` on `[a, b]`, where `w s` is `K`-Lipschitz on a set `S s`
containing `γ₁ s` and `γ₂ s` for `s ∈ [a, b)`. If the defect `dist (u s (γ₁ s)) (w s (γ₁ s))` of
`w` along `γ₁` is at most `δ s` on `[a, b)`, with `δ` continuous on `[a, b]`, then on `[a, b]`
`dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ a) (γ₂ a) exp (K (t - a)) + ∫ s in a..t, exp (K (t - s)) δ s`. -/
theorem IsIntegralCurveOn.dist_le_mul_exp_add_integral_of_mem {u w : ℝ → E → E}
    {γ₁ γ₂ : ℝ → E} {S : ℝ → Set E} {δ : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (h₁ : IsIntegralCurveOn γ₁ u (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ w (Icc a b))
    (hLip : ∀ s ∈ Ico a b, LipschitzOnWith K (w s) (S s)) (h₁S : ∀ s ∈ Ico a b, γ₁ s ∈ S s)
    (h₂S : ∀ s ∈ Ico a b, γ₂ s ∈ S s) (hδ : ContinuousOn δ (Icc a b))
    (hdefect : ∀ s ∈ Ico a b, dist (u s (γ₁ s)) (w s (γ₁ s)) ≤ δ s) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ a) (γ₂ a) * Real.exp (K * (t - a)) +
      ∫ s in a..t, Real.exp (K * (t - s)) * δ s := by
  simp only [dist_eq_norm] at hdefect ⊢
  refine TauCeti.norm_le_mul_exp_add_integral_of_norm_deriv_right_le
    (f' := fun s ↦ u s (γ₁ s) - w s (γ₂ s)) (h₁.continuousOn.sub h₂.continuousOn)
    (fun s hs ↦ ?_) hδ (fun s hs ↦ ?_) ht
  · exact ((h₁ s (Ico_subset_Icc_self hs)).sub
      (h₂ s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  · -- split the derivative of `γ₁ - γ₂` into the defect and a Lipschitz increment of `w`
    calc ‖u s (γ₁ s) - w s (γ₂ s)‖
        ≤ ‖w s (γ₁ s) - w s (γ₂ s)‖ + ‖u s (γ₁ s) - w s (γ₁ s)‖ := by
          rw [add_comm]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K * ‖γ₁ s - γ₂ s‖ + δ s :=
          add_le_add ((hLip s hs).norm_sub_le (h₁S s hs) (h₂S s hs)) (hdefect s hs)

/-- **Distance between an integral curve and an approximate one.** Let `γ₁` be an integral curve
of `u` and `γ₂` an integral curve of `w` on `[a, b]`, where `w s` is `K`-Lipschitz for
`s ∈ [a, b)`. If the defect `dist (u s (γ₁ s)) (w s (γ₁ s))` of `w` along `γ₁` is at most `δ s`
on `[a, b)`, with `δ` continuous on `[a, b]`, then on `[a, b]`
`dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ a) (γ₂ a) exp (K (t - a)) + ∫ s in a..t, exp (K (t - s)) δ s`. -/
theorem IsIntegralCurveOn.dist_le_mul_exp_add_integral {u w : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    {δ : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0} (h₁ : IsIntegralCurveOn γ₁ u (Icc a b))
    (h₂ : IsIntegralCurveOn γ₂ w (Icc a b)) (hLip : ∀ s ∈ Ico a b, LipschitzWith K (w s))
    (hδ : ContinuousOn δ (Icc a b)) (hdefect : ∀ s ∈ Ico a b, dist (u s (γ₁ s)) (w s (γ₁ s)) ≤ δ s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ a) (γ₂ a) * Real.exp (K * (t - a)) +
      ∫ s in a..t, Real.exp (K * (t - s)) * δ s :=
  h₁.dist_le_mul_exp_add_integral_of_mem (S := fun _ ↦ univ) h₂
    (fun s hs ↦ (hLip s hs).lipschitzOnWith) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hδ
    hdefect ht
