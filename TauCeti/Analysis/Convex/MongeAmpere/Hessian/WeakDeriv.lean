/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Section.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.MongeAmpere.GradientHolder
import TauCeti.Analysis.Convex.MongeAmpere.Hessian.LowerBound
import TauCeti.Analysis.Convex.MongeAmpere.Vitali
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.DifferentiableAt
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Weak second derivatives of Monge–Ampère solutions

The gradient of a convex function has locally bounded variation, so its distributional derivative
is a measure, which may have a singular part. For a solution of `λ μ ≤ MA_u ≤ Λ μ` with compactly
contained sections there is none: the pointwise Hessian `D(∇ u)`, which exists almost everywhere
by Aleksandrov's theorem, is the weak derivative of `∇ u`.

The reason is the estimate
`TauCeti.exists_forall_lintegral_enorm_hessian_le_and_totalVariationOn_le`: the total variation of
`∇ u` on a section `S(y, k)` is controlled by the integral of the pointwise Hessian over the smaller
section `S(y, k / q)`. By the covering argument
`TauCeti.exists_forall_measure_le_mul_of_forall_convexSection`, the variation of a null set `N` is
at most a multiple of the integral of the Hessian over any open set that contains `N`, so it is
zero.

## Main statements

* `TauCeti.differentiableOn_of_forall_isBounded_convexSection`: such a solution is differentiable;
* `TauCeti.exists_pos_convexSection_fderiv_subset`: small tangent sections lie in a given open set;
* `TauCeti.hasWeakFDerivOn_gradient_of_mongeAmpereMeasure_bounds`: the pointwise Hessian is the weak
  derivative of the gradient.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *`W^{2,1}` regularity for solutions of the Monge–Ampère
  equation*, Invent. Math. 192 (2013), 55–69.
-/

public section

namespace TauCeti

open MeasureTheory Set Filter Metric InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Differentiability on a set of centres of compactly contained sections.** Let `u` be convex on
an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤`
off `Ω`, where `0 < λ`. Let `W ⊆ Ω` be open and `H > 0`, and suppose that every section of height
`H` centred at a point of `W`, with any supporting slope, is bounded with closure inside `Ω`. Then
`u` is differentiable on `W`. -/
theorem differentiableOn_of_forall_isBounded_convexSection {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω W : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {H : ℝ} {lam Lam : ℝ≥0} (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) (hWo : IsOpen W) (hWΩ : W ⊆ Ω) (hH : 0 < H)
    (hW : ∀ z ∈ W, ∀ n : E →ₗ[ℝ] ℝ, (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
      Bornology.IsBounded (convexSection Ω u z n H) ∧ closure (convexSection Ω u z n H) ⊆ Ω)
    (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
    (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict Ω) : DifferentiableOn ℝ u W := by
  obtain ⟨C, hC⟩ :=
    Measure.exists_differentiableAt_and_holderOnWith_gradient_of_mongeAmpereMeasure_bounds μ
      (E := E)
  intro x hx
  refine ((hC lam Lam hlam Ω W {x} u H hΩ hWo hWΩ isCompact_singleton (singleton_subset_iff.2 hx) hH
    (fun z hz => ?_) hlo hhi).1 x rfl).differentiableWithinAt
  obtain ⟨p, hp⟩ := hu.exists_forall_add_inner_le hΩ (hWΩ hz)
  refine ⟨p, hp, hW z hz (innerₗ E p) fun w hw => ?_⟩
  rw [← map_sub, innerₗ_apply_apply, real_inner_comm]
  exact hp w hw

/-- The Hessian is integrable on a section `S(y, k)`, and the variation of the gradient there is
finite and controlled by the integral of the Hessian over `S(y, k / q)`. -/
private theorem exists_forall_totalVariationOn_le_lintegral (μ : Measure E) [μ.IsAddHaarMeasure]
    (κ : ℝ≥0) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ b : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (y : E) (m : E →ₗ[ℝ] ℝ) (k : ℝ)
      (lam Lam : ℝ≥0) (V : Opens E), 0 < k → IsOpen Ω → ConvexOn ℝ Ω u → y ∈ Ω →
      (∀ w ∈ Ω, u y + (m w - m y) ≤ u w) →
      Bornology.IsBounded (convexSection Ω u y m (2 * k)) →
      closure (convexSection Ω u y m (2 * k)) ⊆ Ω → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      DifferentiableOn ℝ u (convexSection Ω u y m (2 * k)) →
      (V : Set E) = convexSection Ω u y m k →
      ∫⁻ z in V, ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≠ ∞ ∧
      ∀ e, ‖e‖ ≤ 1 → totalVariationOn μ V (fun z => fderiv ℝ u z e) ≠ ∞ ∧
        totalVariationOn μ V (fun z => fderiv ℝ u z e) ≤
          b * ∫⁻ z in convexSection Ω u y m (k / q), ‖fderiv ℝ (∇ u) z‖ₑ ∂μ := by
  obtain ⟨r, hr, hT⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  obtain ⟨B, c, hc, hB⟩ := exists_forall_lintegral_enorm_hessian_le_and_totalVariationOn_le μ κ hr
    (K := 2 * q) (le_mul_of_one_le_right zero_le hq)
  refine ⟨B * (c⁻¹).toNNReal, fun Ω _ u y m k lam Lam V hk hΩ hu hy hm hSb hSΩ hlam hκ hlo hhi hd
    hV => ?_⟩
  have hopen (a : ℝ) : IsOpen (convexSection Ω u y m a) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) m.continuous_of_finiteDimensional
  obtain ⟨T, hrT, hT1⟩ := hT _ (convex_convexSection hu) hSb
    (((hopen (2 * k)).interior_eq).symm ▸ (convexSection_nonempty_iff hy hm).2 (by linarith))
  obtain ⟨h1, h2⟩ := hB Ω u y m k lam Lam T V hk hΩ hu hy hm hSb hSΩ hlam hκ hlo hhi hd hrT hT1 hV
    _ rfl
  have hKq : 2 * k / ((2 * q : ℝ≥0) : ℝ) = k / q := by
    push_cast
    exact mul_div_mul_left k (q : ℝ) two_ne_zero
  rw [hKq] at h1 h2
  set a := k * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2
  set P := convexSection Ω u y m (k / q) ∩ {z | c * a ≤ ‖fderiv ℝ (∇ u) z‖}
  have hqk : k / q ≤ 2 * k := (div_le_self hk.le (by exact_mod_cast hq)).trans (by linarith)
  have hfin : B * ENNReal.ofReal a * μ P ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    ((measure_mono (inter_subset_left.trans (convexSection_mono_height hqk))).trans_lt
      hSb.measure_lt_top).ne
  -- Chebyshev's inequality on the smaller section.
  have hP : ENNReal.ofReal (c * a) * μ P ≤
      ∫⁻ z in convexSection Ω u y m (k / q), ‖fderiv ℝ (∇ u) z‖ₑ ∂μ := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := μ.restrict (convexSection Ω u y m (k / q)))
      (f := fun z => ‖fderiv ℝ (∇ u) z‖ₑ) (measurable_fderiv ℝ (∇ u)).eNorm
      (ENNReal.ofReal (c * a)))
    rw [Measure.restrict_apply' (hopen _).measurableSet, inter_comm]
    have hsub : {z | c * a ≤ ‖fderiv ℝ (∇ u) z‖} ⊆
        {z | ENNReal.ofReal (c * a) ≤ ‖fderiv ℝ (∇ u) z‖ₑ} := fun z hz =>
      (ENNReal.ofReal_le_ofReal hz).trans_eq (ofReal_norm _)
    exact mul_le_mul_right (measure_mono (inter_subset_inter_right _ hsub)) _
  refine ⟨hV ▸ (h1.trans_lt hfin.lt_top).ne, fun e he =>
    ⟨((h2 e he).trans_lt hfin.lt_top).ne, (h2 e he).trans ?_⟩⟩
  calc B * ENNReal.ofReal a * μ P
      = (B * (c⁻¹).toNNReal : ℝ≥0) * (ENNReal.ofReal (c * a) * μ P) := by
        have : ENNReal.ofReal a = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (c * a) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel_left₀ hc.ne']
        rw [this, ENNReal.coe_mul, ENNReal.ofReal]
        ring
    _ ≤ _ := by gcongr

section

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
  {V : Opens E} {H : ℝ} {lam Lam : ℝ≥0} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
  (hVΩ : (V : Set E) ⊆ Ω) (hH : 0 < H)
  (hV : ∀ z ∈ V, ∀ n : E →ₗ[ℝ] ℝ, (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
    Bornology.IsBounded (convexSection Ω u z n H) ∧ closure (convexSection Ω u z n H) ⊆ Ω)
  (hlam : 0 < lam) (hlo : (lam : ℝ≥0∞) • μ.restrict Ω ≤
    mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤))
  (hhi : mongeAmpereMeasure μ (fun y => if y ∈ Ω then (u y : EReal) else ⊤) ≤
    (Lam : ℝ≥0∞) • μ.restrict Ω)

include hΩ hu hVΩ hH hV hlam hlo hhi

/-- **Small tangent sections.** Let `u` be convex on an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω`
for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, where `0 < λ`. Let `V ⊆ Ω` be open and
`H > 0`, and suppose that every section of height `H` centred at a point of `V`, with any supporting
slope, is bounded with closure inside `Ω`. At every point `y` of an open set `O ⊆ V`, the derivative
of `u` is a supporting slope, and the section `S(y, 2k)` with this slope lies in `O` for some
`k > 0` with `2 k ≤ H`. -/
theorem exists_pos_convexSection_fderiv_subset {O : Set E} (hO : IsOpen O) (hOV : O ⊆ V)
    {y : E} (hy : y ∈ O) :
    (∀ w ∈ Ω, u y + ((fderiv ℝ u y).toLinearMap w - (fderiv ℝ u y).toLinearMap y) ≤ u w) ∧
      ∃ k > 0, 2 * k ≤ H ∧ convexSection Ω u y (fderiv ℝ u y).toLinearMap (2 * k) ⊆ O := by
  have hyV := hOV hy
  have hdy := (differentiableOn_of_forall_isBounded_convexSection hΩ hu V.isOpen hVΩ hH hV hlam hlo
    hhi).differentiableAt (V.isOpen.mem_nhds hyV)
  have hm : ∀ w ∈ Ω, u y + ((fderiv ℝ u y).toLinearMap w - (fderiv ℝ u y).toLinearMap y) ≤ u w :=
    fun w hw => by
      rw [← map_sub]
      exact hu.add_le_of_hasFDerivWithinAt (hVΩ hyV) hw hdy.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hO y hy
  have hyb := hV y hyV (fderiv ℝ u y).toLinearMap hm
  have h1 := eventually_convexSection_subset_ball_of_mongeAmpereMeasure_bounds hΩ hu (hVΩ hyV)
    hm hH hyb.1 hyb.2 hlam hlo hhi hη
  obtain ⟨k, ⟨hk1, hk2⟩, hk0⟩ := (((h1.and (eventually_le_nhds hH)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨hm, k / 2, half_pos hk0, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ two_ne_zero]
  exacts [hk2, hk1.trans hηO]

/-- On an open set where the gradient has finite variation, the variation of the gradient on any
set is at most a multiple of the integral of the Hessian over any open set that contains it. -/
private theorem exists_forall_map_variationMeasure_le {e : E} (he : ‖e‖ ≤ 1)
    (hloc : LocallyIntegrableOn (fun z => fderiv ℝ u z e) V μ)
    (hfin : totalVariationOn μ V (fun z => fderiv ℝ u z e) ≠ ∞) :
    ∃ b : ℝ≥0, ∀ O F : Set E, IsOpen O → O ⊆ V → F ⊆ O →
      (variationMeasure μ V (fun z => fderiv ℝ u z e)).map (↑) F ≤
        b * μ.withDensity (fun z => ‖fderiv ℝ (∇ u) z‖ₑ) O := by
  have hd :=
    differentiableOn_of_forall_isBounded_convexSection hΩ hu V.isOpen hVΩ hH hV hlam hlo hhi
  have hκ : Lam ≤ Lam / lam * lam := (div_mul_cancel₀ _ hlam.ne').ge
  obtain ⟨q, hq, hcover⟩ :=
    exists_forall_measure_le_mul_of_forall_convexSection μ (E := E) (Lam / lam)
  obtain ⟨b, hb⟩ := exists_forall_totalVariationOn_le_lintegral μ (Lam / lam) hq
  refine ⟨b, fun O F hO hOV hFO => hcover Ω u H lam Lam F O _ _ b hΩ hu (hOV.trans hVΩ)
    (fun z hz => hV z (hOV hz)) hlam hκ hlo hhi hFO fun y hy => ?_⟩
  have hyO := hFO hy
  obtain ⟨hm, k, hk, hkH, hkO⟩ :=
    exists_pos_convexSection_fderiv_subset hΩ hu hVΩ hH hV hlam hlo hhi hO hOV hyO
  set m := (fderiv ℝ u y).toLinearMap
  have hopen (a : ℝ) : IsOpen (convexSection Ω u y m a) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) m.continuous_of_finiteDimensional
  have h2 := isBounded_convexSection_and_closure_subset_of_le hkH (hV y (hOV hyO) m hm)
  have hsub (a : ℝ) (ha : a ≤ 2 * k) : convexSection Ω u y m a ⊆ O :=
    (convexSection_mono_height ha).trans hkO
  have hqk : k / q ≤ 2 * k := (div_le_self hk.le (by exact_mod_cast hq)).trans (by linarith)
  refine ⟨m, k, hm, hk, by linarith, hsub _ hqk, ?_⟩
  have hest := ((hb Ω u y m k lam Lam ⟨_, hopen k⟩ hk hΩ hu (hVΩ (hOV hyO)) hm h2.1 h2.2 hlam hκ hlo
    hhi (hd.mono (hkO.trans hOV)) rfl).2 e he).2
  have hemb : MeasurableEmbedding ((↑) : V → E) := .subtypeVal V.isOpen.measurableSet
  rw [hemb.map_apply, withDensity_apply _ (hopen _).measurableSet]
  exact (variationMeasure_preimage_coe hloc (forall_isCompact_exists_totalVariationOn_ne_top hfin)
    (U := ⟨_, hopen k⟩) ((hsub k (by linarith)).trans hOV)).trans_le hest

/-- On an open set where the Hessian is integrable and the gradient has finite variation, the
variation of the gradient vanishes on null sets. -/
private theorem variationMeasure_absolutelyContinuous
    (hint : ∫⁻ z in V, ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≠ ∞) {e : E} (he : ‖e‖ ≤ 1)
    (hloc : LocallyIntegrableOn (fun z => fderiv ℝ u z e) V μ)
    (hfin : totalVariationOn μ V (fun z => fderiv ℝ u z e) ≠ ∞) :
    variationMeasure μ V (fun z => fderiv ℝ u z e) ≪ μ.comap ((↑) : V → E) := by
  obtain ⟨b, hb⟩ :=
    exists_forall_map_variationMeasure_le hΩ hu hVΩ hH hV hlam hlo hhi he hloc hfin
  have hVm := V.isOpen.measurableSet
  have hemb : MeasurableEmbedding ((↑) : V → E) := .subtypeVal hVm
  set ν := μ.withDensity fun z => ‖fderiv ℝ (∇ u) z‖ₑ
  have : IsFiniteMeasure (ν.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ, withDensity_apply _ hVm]
    exact hint.lt_top⟩
  refine Measure.AbsolutelyContinuous.mk fun A _ hA0 => ?_
  rw [hemb.comap_apply] at hA0
  rw [← preimage_image_eq A Subtype.val_injective, ← hemb.map_apply]
  have hAV : ((↑) : V → E) '' A ⊆ V := by rintro _ ⟨z, -, rfl⟩; exact z.property
  have hν0 : (ν.restrict V) ((↑) '' A) = 0 :=
    Measure.restrict_le_self.absolutelyContinuous (withDensity_absolutelyContinuous μ _ hA0)
  have hlim : Tendsto (fun ε : ℝ≥0∞ => (b : ℝ≥0∞) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul tendsto_id (.inr ENNReal.coe_ne_top)).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ≥0∞)) (s := Ioi 0))
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨O, hAO, hO, hOε⟩ := Set.exists_isOpen_lt_of_lt _ ε (hν0.trans_lt hε)
  refine (hb (O ∩ V) _ (hO.inter V.isOpen) inter_subset_right (subset_inter hAO hAV)).trans ?_
  rw [← Measure.restrict_apply hO.measurableSet]
  gcongr

/-- The pointwise Hessian is the weak derivative of the gradient, tested against a vector `e`, on
an open set where the Hessian is integrable and the gradient has finite variation. -/
private theorem hasWeakFDerivOn_inner_gradient
    (hint : ∫⁻ z in V, ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≠ ∞) {e : E} (he : ‖e‖ ≤ 1)
    (hfin : totalVariationOn μ V (fun z => fderiv ℝ u z e) ≠ ∞) :
    HasWeakFDerivOn μ V (fun z => ⟪e, ∇ u z⟫_ℝ) fun z => (innerSL ℝ e).comp (fderiv ℝ (∇ u) z) := by
  have hd :=
    differentiableOn_of_forall_isBounded_convexSection hΩ hu V.isOpen hVΩ hH hV hlam hlo hhi
  have hloc : LocallyIntegrableOn (fun z => fderiv ℝ u z e) V μ := by
    refine ContinuousOn.locallyIntegrableOn ?_ V.isOpen.measurableSet
    refine (hu.continuousOn_fderiv_interior_inter.mono fun z hz => ⟨?_, ?_⟩).clm_apply
      continuousOn_const
    · exact hΩ.interior_eq.symm ▸ hVΩ hz
    · exact hd.differentiableAt (V.isOpen.mem_nhds hz)
  have hw := hasWeakFDerivOn_of_absolutelyContinuous hloc
    (forall_isCompact_exists_totalVariationOn_ne_top hfin)
    (variationMeasure_absolutelyContinuous hΩ hu hVΩ hH hV hlam hlo hhi hint he hloc hfin)
  have hg : (fun z => ⟪e, ∇ u z⟫_ℝ) = fun z => fderiv ℝ u z e :=
    funext fun z => by simp [inner_gradient_right]
  rw [hg]
  refine hw.congr_ae_deriv ?_
  filter_upwards [hw.ae_eq_fderiv_of_differentiableAt, ae_restrict_mem V.isOpen.measurableSet,
    ae_restrict_of_ae (ae_isPositive_fderiv_gradient_and_le_det hΩ hu V.isOpen hVΩ hd hlo)]
    with z hz hzV hzA
  have hdz : DifferentiableAt ℝ (∇ u) z := (hzA hzV).2.2.1
  have hcomp := (innerSL ℝ e).hasFDerivAt.comp z hdz.hasFDerivAt
  have hcomp' : HasFDerivAt (fun z => fderiv ℝ u z e) ((innerSL ℝ e).comp (fderiv ℝ (∇ u) z)) z :=
    hg ▸ hcomp
  rw [hz hcomp'.differentiableAt, hcomp'.fderiv]

/-- **The pointwise Hessian is the weak derivative of the gradient.** Let `u` be convex on an open
set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`,
where `0 < λ`. Let `V ⊆ Ω` be open and `H > 0`, and suppose that every section of height `H` centred
at a point of `V`, with any supporting slope, is bounded with closure inside `Ω`. Then the pointwise
derivative `D(∇ u)` of the gradient is its weak derivative on `V`. In particular `D(∇ u)` is locally
integrable on `V`, and the derivative measure of `∇ u` has no singular part there. -/
theorem hasWeakFDerivOn_gradient_of_mongeAmpereMeasure_bounds :
    HasWeakFDerivOn μ V (∇ u) (fderiv ℝ (∇ u)) := by
  refine hasWeakFDerivOn_iff_locally.2 fun y hy => ?_
  obtain ⟨hm, k, hk, hkH, hkV⟩ :=
    exists_pos_convexSection_fderiv_subset hΩ hu hVΩ hH hV hlam hlo hhi V.isOpen subset_rfl hy
  set m := (fderiv ℝ u y).toLinearMap
  have h2 := isBounded_convexSection_and_closure_subset_of_le hkH (hV y hy m hm)
  let S : Opens E := ⟨convexSection Ω u y m k,
    isOpen_convexSection hΩ (hu.continuousOn hΩ) m.continuous_of_finiteDimensional⟩
  have hSV : S ≤ V := (convexSection_mono_height (by linarith)).trans hkV
  have hd :=
    differentiableOn_of_forall_isBounded_convexSection hΩ hu V.isOpen hVΩ hH hV hlam hlo hhi
  obtain ⟨b, hb⟩ := exists_forall_totalVariationOn_le_lintegral μ (E := E) (Lam / lam) le_rfl
  obtain ⟨hint, hfin⟩ := hb Ω u y m k lam Lam S hk hΩ hu (hVΩ hy) hm h2.1 h2.2 hlam
    (div_mul_cancel₀ _ hlam.ne').ge hlo hhi (hd.mono hkV) rfl
  refine ⟨S, mem_convexSection_iff.2 ⟨hVΩ hy, by simpa using hk⟩, ?_⟩
  set b := stdOrthonormalBasis ℝ E
  refine (hasWeakFDerivOn_iff_coordinates b.toBasis).2 fun i => ?_
  have hi := hasWeakFDerivOn_inner_gradient hΩ hu ((SetLike.coe_subset_coe.2 hSV).trans hVΩ) hH
    (fun z hz => hV z (hSV hz)) hlam hlo hhi hint (e := b i) (b.norm_eq_one i).le
    (hfin _ (b.norm_eq_one i).le).1
  convert hi using 2 with z z
  · simp [b.repr_apply_apply]
  · ext w
    simp [b.repr_apply_apply]

end

end TauCeti
