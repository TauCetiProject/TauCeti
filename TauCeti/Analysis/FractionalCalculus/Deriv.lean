/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.FractionalCalculus.Continuity

/-!
# Derivatives of the Riemann–Liouville integral

For `μ > 0`, let `I^μ f(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) f(t) dt`
(`TauCeti.fractionalIntegral`). Raising the order by `1` gives a primitive, `(I^(μ + 1) f)' = I^μ f`
for continuous `f`, and the derivative passes to the function up to a boundary term at `0`,
`(I^μ f)'(x) = I^μ f'(x) + x^(μ - 1) f(0) / Γ(μ)`. Hence `I^μ` maps functions of class `C^n` on
`[0, ∞)` to functions of class `C^n` on `(0, ∞)`, and `D^n I^μ f = I^μ f^(n)` when `f` and its
derivatives of order less than `n` vanish at `0`.

## Main results

* `TauCeti.fractionalIntegral_of_not_completeSpace`: in an incomplete space the integral is `0`.
* `TauCeti.intervalIntegrable_sub_rpow_smul`: for `μ > 0` the integrand is integrable if `f` is
  continuous.
* `TauCeti.fractionalIntegral_add_one_of_hasDerivAt`: integration by parts,
  `I^(μ + 1) g'(x) = I^μ g(x) - x^μ g(0) / Γ(μ + 1)`.
* `TauCeti.hasDerivAt_fractionalIntegral_add_one`: `(I^(μ + 1) f)' = I^μ f` for continuous `f`.
* `TauCeti.hasDerivAt_fractionalIntegral`: the derivative of `I^μ f` for `f` of class `C^1`.
* `TauCeti.contDiffOn_fractionalIntegral`: `I^μ` preserves the class `C^n`.
* `TauCeti.iteratedDeriv_fractionalIntegral`: `D^n I^μ f = I^μ f^(n)` for functions with vanishing
  derivatives at `0`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, §§2.1–2.2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a space that is not complete the fractional integral vanishes identically, as every Bochner
integral does. -/
theorem fractionalIntegral_of_not_completeSpace (hE : ¬ CompleteSpace E) (μ : ℝ) (f : ℝ → E) :
    fractionalIntegral μ f = 0 := by
  ext x
  simp [fractionalIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]

/-- For `μ > 0` the integrand of the fractional integral of a function continuous between `0` and
`x` is integrable. -/
theorem intervalIntegrable_sub_rpow_smul {μ x : ℝ} (hμ : 0 < μ) {f : ℝ → E}
    (hf : ContinuousOn f (uIcc 0 x)) :
    IntervalIntegrable (fun t ↦ (x - t) ^ (μ - 1) • f t) volume 0 x := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := x) (b := 0)
    (by linarith : -1 < μ - 1)).comp_sub_left x
  rw [sub_self, sub_zero] at h
  exact h.smul_continuousOn hf

/-- **Integration by parts** in the fractional integral: for `μ > 0` and `g` continuous between `0`
and `x` with integrable derivative `g'`, `I^(μ + 1) g'(x) = I^μ g(x) - x^μ g(0) / Γ(μ + 1)`. -/
theorem fractionalIntegral_add_one_of_hasDerivAt [CompleteSpace E] {μ x : ℝ} (hμ : 0 < μ)
    {g g' : ℝ → E} (hg : ContinuousOn g (uIcc 0 x))
    (hd : ∀ t ∈ Ioo (min 0 x) (max 0 x), HasDerivAt g (g' t) t)
    (hi : IntervalIntegrable g' volume 0 x) :
    fractionalIntegral (μ + 1) g' x =
      fractionalIntegral μ g x - ((Real.Gamma (μ + 1))⁻¹ * x ^ μ) • g 0 := by
  have hk : IntervalIntegrable (fun t ↦ -(μ * (x - t) ^ (μ - 1))) volume 0 x := by
    simpa [Pi.neg_def] using ((intervalIntegrable_sub_rpow_smul hμ
      (continuousOn_const (c := (1 : ℝ)))).const_mul μ).neg
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := fun t ↦ (x - t) ^ μ) (u' := fun t ↦ -(μ * (x - t) ^ (μ - 1)))
    (by fun_prop (disch := positivity)) hg (fun t ht ↦ ?_) hd hk hi
  · have hΓ := (Real.Gamma_pos_of_pos hμ).ne'
    simp only [sub_self, Real.zero_rpow hμ.ne', zero_smul, sub_zero, zero_sub, neg_smul,
      intervalIntegral.integral_neg, mul_smul, intervalIntegral.integral_smul] at h
    rw [fractionalIntegral_def, fractionalIntegral_def, add_sub_cancel_right, h,
      Real.Gamma_add_one hμ.ne', smul_sub, smul_neg, smul_neg, smul_smul, smul_smul, sub_neg_eq_add,
      neg_add_eq_sub]
    congr 2
    field_simp
  · have hne : x - t ≠ 0 := by
      rintro h0
      obtain rfl : x = t := sub_eq_zero.1 h0
      rcases le_total 0 x with h | h <;> simp [h] at ht
    simpa [mul_comm, mul_assoc] using
      ((hasDerivAt_id t).const_sub x).rpow_const (p := μ) (Or.inl hne)

/-- Integration by parts in the fractional integral at `x ∈ [0, T]`, for a function continuous on
`[0, T]` whose derivative on `(0, T)` is continuous on `[0, T]`. -/
private theorem fractionalIntegral_add_one_of_mem_Icc [CompleteSpace E] {μ T x : ℝ} (hμ : 0 < μ)
    {g g' : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 T)) (hx : x ∈ Icc 0 T) :
    fractionalIntegral (μ + 1) g' x =
      fractionalIntegral μ g x - ((Real.Gamma (μ + 1))⁻¹ * x ^ μ) • g 0 := by
  have hsub : uIcc 0 x ⊆ Icc 0 T := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  refine fractionalIntegral_add_one_of_hasDerivAt hμ (hg.mono hsub) (fun t ht ↦ ?_)
    (hg'.mono hsub).intervalIntegrable
  rw [min_eq_left hx.1, max_eq_right hx.1] at ht
  exact hd t (Ioo_subset_Ioo_right hx.2 ht)

/-- Differentiation under the integral sign in the rescaled fractional integral: the function
`y ↦ ∫₀¹ v^(μ - 1) g(y - y v) dv`. -/
private theorem hasDerivAt_integral_rpow_smul_comp_of_continuousOn {μ T x : ℝ} (hμ : 0 < μ)
    {g f : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (f t) t)
    (hf : ContinuousOn f (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fun y ↦ ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • g (y - y * v))
      (∫ v in (0 : ℝ)..1, v ^ (μ - 1) • (1 - v) • f (x - x * v)) x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmem : ∀ y ∈ Ioo 0 T, MapsTo (fun v : ℝ ↦ y - y * v) (Icc 0 1) (Icc 0 T) :=
    fun y hy v hv ↦ ⟨by nlinarith [hy.1, hv.2], by nlinarith [hy.1, hy.2, hv.1]⟩
  have hcomp : ∀ {h : ℝ → E}, ContinuousOn h (Icc 0 T) → ∀ y ∈ Ioo 0 T,
      ContinuousOn (fun v : ℝ ↦ h (y - y * v)) (uIcc 0 1) := fun hh y hy ↦ by
    rw [uIcc_of_le zero_le_one]
    exact hh.comp (by fun_prop) (hmem y hy)
  have hpow : IntervalIntegrable (fun v : ℝ ↦ v ^ (μ - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun v ↦ v ^ (μ - 1) * M) (F' := fun y v ↦ v ^ (μ - 1) • (1 - v) • f (y - y * v))
    (isOpen_Ioo.mem_nhds hx) ?_ (hpow.smul_continuousOn (hcomp hg x hx)) ?_ ?_
    (hpow.mul_const M) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hpow.smul_continuousOn (hcomp hg y hy)).def'.aestronglyMeasurable
  · exact (hpow.smul_continuousOn
      ((continuousOn_const.sub continuousOn_id).smul (hcomp hf x hx))).def'.aestronglyMeasurable
  · refine ae_of_all _ fun v hv y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hv
    rw [norm_smul_of_nonneg (Real.rpow_nonneg hv.1.le _),
      norm_smul_of_nonneg (sub_nonneg.2 hv.2)]
    have hb := hM _ (hmem y hy (Ioc_subset_Icc_self hv))
    have h1 : (1 - v) * ‖f (y - y * v)‖ ≤ M := by
      nlinarith [norm_nonneg (f (y - y * v)), hv.1]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hv.1.le _)
  · -- the endpoint `v = 1`, where `y - y v = 0`, is a null set
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with v hv1 hv y hy
    rw [uIoc_of_le zero_le_one] at hv
    have hv1 : v < 1 := lt_of_le_of_ne hv.2 hv1
    have hy' : y - y * v ∈ Ioo 0 T := ⟨by nlinarith [hy.1], by nlinarith [hy.1, hy.2, hv.1]⟩
    have hin : HasDerivAt (fun z : ℝ ↦ z - z * v) (1 - v) y := by
      simpa using (hasDerivAt_id' y).fun_sub ((hasDerivAt_id' y).mul_const v)
    exact ((hd _ hy').scomp y hin).const_smul _

/-- The same derivative without continuity of `g` on `[0, T]`: on `(0, T)` the function `g` agrees
with `t ↦ g x + ∫ s in x..t, f s`, which is continuous on `[0, T]`. -/
private theorem hasDerivAt_integral_rpow_smul_comp {μ T x : ℝ} (hμ : 0 < μ) {g f : ℝ → E}
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (f t) t) (hf : ContinuousOn f (Icc 0 T))
    (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fun y ↦ ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • g (y - y * v))
      (∫ v in (0 : ℝ)..1, v ^ (μ - 1) • (1 - v) • f (x - x * v)) x := by
  by_cases hE : CompleteSpace E
  swap
  · simpa only [intervalIntegral, integral_of_not_completeSpace hE, sub_self] using
      hasDerivAt_const x (0 : E)
  have hT : (0 : ℝ) ≤ T := (hx.1.trans hx.2).le
  set G : ℝ → E := fun t ↦ g x + ∫ s in x..t, f s
  have hGg : EqOn G g (Ioo 0 T) := fun t ht ↦ by
    have hsub := Set.ordConnected_Ioo.uIcc_subset hx ht
    simp only [G]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd s (hsub hs))
      ((hf.mono (hsub.trans Ioo_subset_Icc_self)).intervalIntegrable), add_sub_cancel]
  have hGc : ContinuousOn G (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hf.mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩)).intervalIntegrable
      (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hx)
    rw [uIcc_of_le hT] at this
    exact continuousOn_const.add this
  have hGd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt G (f t) t :=
    (hd t ht).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hGg)
  refine (hasDerivAt_integral_rpow_smul_comp_of_continuousOn hμ hGc hGd hf hx).congr_of_eventuallyEq
    ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  refine intervalIntegral.integral_congr_ae ?_
  -- the integrands differ at most at `v = 1`
  filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with v hv1 hv
  rw [uIoc_of_le zero_le_one] at hv
  rw [hGg ⟨by nlinarith [hy.1, lt_of_le_of_ne hv.2 hv1], by nlinarith [hy.1, hy.2, hv.1]⟩]

/-- Splitting `v^(μ - 1) = v^(μ - 1) (1 - v) + v^μ` in the rescaled fractional integral expresses
`I^μ f(x)` through the integral with the extra factor `1 - v` and `I^(μ + 1) f(x)`. -/
private theorem fractionalIntegral_eq_of_one_sub {μ x : ℝ} (hμ : 0 ≤ μ) {f : ℝ → E}
    (hf : ContinuousOn f (uIcc 0 x)) :
    x ^ μ • (Real.Gamma μ)⁻¹ • (∫ v in (0 : ℝ)..1, v ^ (μ - 1) • (1 - v) • f (x - x * v)) +
      (μ / x) • fractionalIntegral (μ + 1) f x = fractionalIntegral μ f x := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hμ.ne']
  have hc : ContinuousOn (fun v : ℝ ↦ f (x - x * v)) (uIcc 0 1) := by
    refine hf.comp (by fun_prop) fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h]
      exact ⟨by nlinarith [hv.2], by nlinarith [hv.1]⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hsplit : ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • (1 - v) • f (x - x * v) =
      (∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)) -
        ∫ v in (0 : ℝ)..1, v ^ (μ + 1 - 1) • f (x - x * v) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).smul_continuousOn hc)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).smul_continuousOn hc)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hv
    rw [add_sub_right_comm, Real.rpow_add_one hv.1.ne', sub_smul, one_smul, smul_sub, mul_smul]
  have hcoef : μ / x * (x ^ (μ + 1) * (Real.Gamma (μ + 1))⁻¹) = x ^ μ * (Real.Gamma μ)⁻¹ := by
    have hΓ := (Real.Gamma_pos_of_pos hμ).ne'
    rw [Real.rpow_add_one hx, Real.Gamma_add_one hμ.ne']
    field_simp
  rw [hsplit, fractionalIntegral_eq_rpow_smul_integral, fractionalIntegral_eq_rpow_smul_integral]
  simp only [smul_smul, hcoef, smul_sub, sub_add_cancel]

/-- Raising the order of the fractional integral by `1` gives a primitive: for `μ > 0` and `f`
continuous on `[0, T]`, `(I^(μ + 1) f)'(x) = I^μ f(x)` at every `x ∈ (0, T)`. -/
theorem hasDerivAt_fractionalIntegral_add_one {μ T x : ℝ} (hμ : 0 < μ) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [fractionalIntegral_of_not_completeSpace hE, Pi.zero_apply]
    exact hasDerivAt_zero x
  -- `I^(μ + 1) f = I^μ G` for the primitive `G` of `f` that vanishes at `0`
  set G : ℝ → E := fun y ↦ ∫ t in (0 : ℝ)..y, f t with hG
  have hT : (0 : ℝ) ≤ T := (hx.1.trans hx.2).le
  have hsub : ∀ y ∈ Ioo 0 T, uIcc 0 y ⊆ Icc 0 T := fun y hy ↦ by
    rw [uIcc_of_le hy.1.le]
    exact Icc_subset_Icc_right hy.2.le
  have hGd : ∀ y ∈ Ioo 0 T, HasDerivAt G (f y) y := fun y hy ↦
    intervalIntegral.integral_hasDerivAt_right (hf.mono (hsub y hy)).intervalIntegrable
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hf.continuousAt (Icc_mem_nhds hy.1 hy.2))
  have hGc : ContinuousOn G (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f) (a := 0)
      (b := T) (by rw [uIcc_of_le hT]; exact hf.integrableOn_Icc)
    rwa [uIcc_of_le hT] at this
  have hIG : ∀ y ∈ Ioo 0 T, fractionalIntegral (μ + 1) f y = fractionalIntegral μ G y := by
    intro y hy
    simpa [hG] using fractionalIntegral_add_one_of_mem_Icc hμ hGc hGd hf
      (Ioo_subset_Icc_self hy)
  have hJ := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hx.1.ne')).smul
    ((hasDerivAt_integral_rpow_smul_comp hμ hGd hf hx).const_smul (Real.Gamma μ)⁻¹)
  refine (hJ.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hIG y hy, fractionalIntegral_eq_rpow_smul_integral, Pi.smul_apply', Pi.smul_apply]
  · rw [← fractionalIntegral_eq_of_one_sub hμ.le (hf.mono (hsub x hx)), hIG x hx,
      fractionalIntegral_eq_rpow_smul_integral μ G x, smul_smul (μ / x), Real.rpow_sub_one hx.1.ne',
      mul_div_assoc', div_mul_eq_mul_div, Pi.smul_apply]

/-- The derivative of the fractional integral of order `μ ≥ 0`: for `g` continuous on `[0, T]` with
a derivative `g'` on `(0, T)` that is continuous on `[0, T]`,
`(I^μ g)'(x) = I^μ g'(x) + x^(μ - 1) g(0) / Γ(μ)` at every `x ∈ (0, T)`. For `μ = 0` all terms are
`0`, through `Γ(0)⁻¹ = 0`. -/
theorem hasDerivAt_fractionalIntegral [CompleteSpace E] {μ T x : ℝ} (hμ : 0 ≤ μ) {g g' : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral μ g)
      (fractionalIntegral μ g' x + ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • g 0) x := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simpa [funext (fractionalIntegral_zero g)] using hasDerivAt_const x (0 : E)
  have hpow := (((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hx.1.ne')).const_mul
    (Real.Gamma (μ + 1))⁻¹).smul_const (g 0))
  refine (((hasDerivAt_fractionalIntegral_add_one hμ hg' hx).add hpow).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [Pi.add_apply, fractionalIntegral_add_one_of_mem_Icc hμ hg hd hg'
      (Ioo_subset_Icc_self hy), sub_add_cancel]
  · congr 2
    rw [Real.Gamma_add_one hμ.ne']
    field_simp

/-- The derivative of the fractional integral of a function of class `C^1` on `[0, ∞)`. -/
private theorem hasDerivAt_fractionalIntegral_of_contDiffOn_one [CompleteSpace E] {μ x : ℝ}
    (hμ : 0 ≤ μ) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Ici 0)) (hx : 0 < x) :
    HasDerivAt (fractionalIntegral μ f) (fractionalIntegral μ (derivWithin f (Ici 0)) x +
      ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • f 0) x :=
  hasDerivAt_fractionalIntegral (T := x + 1) hμ (hf.continuousOn.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hf.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds ht.1))
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self)
    ⟨hx, lt_add_one x⟩

/-- For `μ ≥ 0` the fractional integral of a function of class `C^n` on `[0, ∞)` is of class `C^n`
on `(0, ∞)`. At `0` it need not be differentiable, as `I^μ 1 = x^μ / Γ(μ + 1)` shows. -/
theorem contDiffOn_fractionalIntegral {μ : ℝ} (hμ : 0 ≤ μ) {n : ℕ∞} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Ici 0)) : ContDiffOn ℝ n (fractionalIntegral μ f) (Ioi 0) := by
  by_cases hE : CompleteSpace E
  swap
  · rw [fractionalIntegral_of_not_completeSpace hE]
    exact contDiff_zero_fun.contDiffOn
  refine contDiffOn_iff_forall_nat_le.2 fun m hm ↦ ?_
  replace hf : ContDiffOn ℝ m f (Ici 0) := hf.of_le (mod_cast hm)
  clear hm
  induction m generalizing f with
  | zero =>
    refine contDiffOn_zero.2 fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    exact (continuousOn_fractionalIntegral (T := x + 1) hμ
      (hf.continuousOn.mono Icc_subset_Ici_self)).continuousAt (Icc_mem_nhds hx (lt_add_one x))
  | succ m ih =>
    have hd := fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
      hasDerivAt_fractionalIntegral_of_contDiffOn_one hμ (hf.of_le (mod_cast m.succ_pos)) hx
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2
      ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (WithTop.natCast_ne_top m), ?_⟩
    refine ((ih (hf.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast))).add
      ((contDiffOn_const.mul fun x hx ↦
        (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt).smul
          contDiffOn_const)).congr fun x hx ↦ (hd x hx).deriv

/-- The derivative of order `n` passes through the fractional integral: for `μ ≥ 0` and `f` of class
`C^n` on `[0, ∞)` whose derivatives of order less than `n` vanish at `0`,
`D^n I^μ f(x) = I^μ f^(n)(x)` at every `x > 0`, with one-sided derivatives of `f` at `0`. -/
theorem iteratedDeriv_fractionalIntegral {μ : ℝ} (hμ : 0 ≤ μ) {n : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Ici 0)) (h0 : ∀ k < n, iteratedDerivWithin k f (Ici 0) 0 = 0) {x : ℝ}
    (hx : 0 < x) :
    iteratedDeriv n (fractionalIntegral μ f) x =
      fractionalIntegral μ (iteratedDerivWithin n f (Ici 0)) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [fractionalIntegral_of_not_completeSpace hE, Pi.zero_def]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : EqOn (deriv (fractionalIntegral μ f))
        (fractionalIntegral μ (derivWithin f (Ici 0))) (Ioi 0) := fun y hy ↦ by
      have h := hasDerivAt_fractionalIntegral_of_contDiffOn_one hμ
        (hf.of_le (mod_cast n.succ_pos)) hy
      have hf0 : f 0 = 0 := by simpa using h0 0 n.succ_pos
      simpa [hf0] using h.deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen isOpen_Ioi n hx,
      ih (hf.derivWithin (uniqueDiffOn_Ici 0) (by simp)) (fun k hk ↦ by
        rw [← iteratedDerivWithin_succ']
        exact h0 (k + 1) (Nat.succ_lt_succ hk)), ← iteratedDerivWithin_succ']

end TauCeti
