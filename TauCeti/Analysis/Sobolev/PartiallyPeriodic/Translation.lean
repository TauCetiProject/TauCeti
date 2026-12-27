/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Localization
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.OfWeakDeriv
import TauCeti.Analysis.Normed.Group.ENormSq
import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Trivial
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.Topology.Algebra.InfiniteSum.SubgroupTranslate

/-!
# Continuity of translations in partially periodic Sobolev spaces

Translation by `a` is an isometry of the mixed Sobolev space `Hᵏ_Λ`. For a fixed function in `Hᵏ_Λ`
the translate depends continuously on `a`, and for a function in `Hᵏ⁺¹_Λ` the increment in `Hᵏ_Λ`
is at most a constant times `‖a‖` times the norm.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.continuous_translate`: `a ↦ τ_a x` is continuous.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_translate_sub_le`:
  `‖τ_a x - x‖_{Hᵏ_Λ} ≤ C ‖a‖ ‖x‖_{Hᵏ⁺¹_Λ}`.

## Proof

At order zero, a function `u` in `L²_Λ` is the sum of the translates of its localisation
`(χ ∘ π) u`, and so is `τ_a u - u` the sum of the translates of `τ_a ((χ ∘ π) u) - (χ ∘ π) u`. For
`‖a‖ ≤ 1` these are supported in the translates of a fixed tube, so the statements follow from
those on the whole space. The higher orders follow by induction, since the partial derivatives
commute with translations.
-/

public section

open AddSubgroup (spanProjection periodInSpan spanProjection_sub)
open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {F : Set (EuclideanSpace ℝ (Fin n))}

/-- The norm in `H⁰_Λ` of the increment of a translation, as an integral over a fundamental
domain. -/
theorem eNorm_translate_sub (hF : IsAddFundamentalDomain Λ F volume)
    (a : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ 0) :
    ‖translate a x - x‖ₑ = eLpNorm (fun z ↦ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z + a) -
      (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z) 2 (volume.restrict F) := by
  rw [eNorm_eq_eLpNorm hF]
  refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [AEEqFun.coeFn_sub (translate a x).val x.val, translate_ae_eq a x] with z h₁ h₂
  rw [Submodule.coe_sub, h₁, Pi.sub_apply, h₂]

/-- At order zero, the increment of a small translation is controlled by that of the
localisation. -/
private theorem exists_norm_translate_sub_le_localize
    {χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsum : ∀ v, HasSum (fun a : Λ ↦ χ (v - periodInSpan a)) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ ≤ 1 → ∀ x : sobolevSpace Λ 0,
      ‖translate a x - x‖ ≤ C * ‖translate a (localize 0 hχ hχc x) - localize 0 hχ hχc x‖ := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  -- The localisation and its translate vanish outside the tube over this compact set.
  set K := Metric.cthickening 1 (tsupport χ)
  have hK : IsCompact K := hχc.isCompact.cthickening
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨N, hN⟩ := Λ.exists_encard_vadd_mem_preimage_spanProjection_le hK
  refine ⟨√N, Real.sqrt_nonneg _, fun a ha x ↦ ?_⟩
  set y : EuclideanSpace ℝ (Fin n) → ℝ :=
    ⇑(localize 0 hχ hχc x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  have hym : AEStronglyMeasurable y := AEEqFun.aestronglyMeasurable _
  have hshift := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) a
  have hy : ∀ᵐ z, spanProjection Λ z ∉ tsupport χ → y z = 0 := by
    have hy_eq : y =ᵐ[volume] fun z ↦ χ (spanProjection Λ z) *
        (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := localize_ae_eq hχ hχc x
    filter_upwards [hy_eq] with z hz hzK
    rw [hz, image_eq_zero_of_notMem_tsupport hzK, zero_mul]
  have hyK : ∀ᵐ z, spanProjection Λ z ∉ K → y (z + a) - y z = 0 := by
    filter_upwards [hy, hshift.quasiMeasurePreserving.ae hy] with z h₁ h₂ hz
    have hz1 : spanProjection Λ z ∉ tsupport χ := fun h ↦ hz (Metric.self_subset_cthickening _ h)
    have hz2 : spanProjection Λ (z + a) ∉ tsupport χ := fun h ↦ by
      refine hz (Metric.mem_cthickening_of_dist_le _ _ _ _ h ?_)
      rw [map_add, dist_self_add_right]
      exact (Submodule.norm_orthogonalProjectionOnto_apply_le _ a).trans ha
    rw [h₁ hz1, h₂ hz2, sub_zero]
  have hsumy : ∀ᵐ z, HasSum (fun b : Λ ↦ y ((b +ᵥ z) + a) - y (b +ᵥ z))
      ((x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z + a) -
        (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z) := by
    have h := hasSum_localize_sub hχ hχc hsum x
    filter_upwards [h, hshift.quasiMeasurePreserving.ae h] with z h₁ h₂
    simp only [add_sub_right_comm] at h₂
    exact AddSubgroup.hasSum_vadd_iff_hasSum_sub (f := fun w ↦ y (w + a) - y w).2 (h₂.sub h₁)
  have hm {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : AEStronglyMeasurable v) :
      AEStronglyMeasurable fun z ↦ v (z + a) - v z := (hv.comp_measurePreserving hshift).sub hv
  have key := hF.setLIntegral_eNorm_sq_le_of_hasSum_vadd hN (hm hym) hyK hsumy
  have hsq : ‖translate a x - x‖ₑ ^ 2 ≤
      N * ‖translate a (localize 0 hχ hχc x) - localize 0 hχ hχc x‖ₑ ^ 2 := by
    rw [eNorm_translate_sub hF, eNorm_translate_sub (.univ_of_subsingleton volume),
      eLpNorm_two_sq_eq_lintegral (hm (AEEqFun.aestronglyMeasurable _)).restrict,
      Measure.restrict_univ, eLpNorm_two_sq_eq_lintegral (hm hym)]
    exact key
  exact norm_le_sqrt_mul_of_eNorm_sq_le (C := N) hsq

/-! ### Strong continuity -/

private theorem tendsto_translate_zero_order_zero (x : sobolevSpace Λ 0) :
    Tendsto (fun a ↦ translate a x) (𝓝 0) (𝓝 x) := by
  obtain ⟨χ, hχ, hχc, -, hsum⟩ := Λ.exists_hasSum_translates_eq_one
  obtain ⟨C, -, hC⟩ := exists_norm_translate_sub_le_localize hχ hχc hsum
  set y := localize 0 hχ hχc x
  have hbot : IsAddFundamentalDomain (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) univ
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := .univ_of_subsingleton volume
  have hy2 : MemLp (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using memLp_two_restrict hbot y
  have hnorm (a : EuclideanSpace ℝ (Fin n)) :
      ‖translate a y - y‖ = ‖volume.translateLp 2 a hy2.toLp - hy2.toLp‖ := by
    rw [← eNorm_eq_iff_norm_eq, eNorm_translate_sub hbot, Measure.enorm_translateLp_sub,
      Measure.restrict_univ]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hy2.coeFn_toLp, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae
      hy2.coeFn_toLp] with z h₁ h₂
    rw [h₁, h₂]
  have hlim : Tendsto (fun a ↦ C * ‖translate a y - y‖) (𝓝 0) (𝓝 0) := by
    have h := (Measure.continuous_translateLp (mu := volume) ENNReal.ofNat_ne_top
      hy2.toLp).tendsto 0
    rw [Measure.translateLp_zero] at h
    simpa only [hnorm, mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos] with a ha
  exact hC a (mem_closedBall_zero_iff.1 ha) x

/-- The translates of an element of `Hᵏ_Λ` tend to it as the translation vector tends to zero. -/
theorem tendsto_translate_zero (x : sobolevSpace Λ k) :
    Tendsto (fun a ↦ translate a x) (𝓝 0) (𝓝 x) := by
  induction k with
  | zero => exact tendsto_translate_zero_order_zero x
  | succ k ih =>
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_translate_zero_order_zero (inclusion (Nat.zero_le (k + 1)) x))
    have hi (i : Fin n) := tendsto_iff_norm_sub_tendsto_zero.1 (ih (weakDeriv i x))
    have hlim := ((h0.pow 2).add (tendsto_finsetSum Finset.univ fun i _ ↦ (hi i).pow 2)).sqrt
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero, Real.sqrt_zero] at hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ Real.le_sqrt_of_sq_le ?_) hlim
    have h := norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq (translate a x - x)
    simpa only [map_sub, inclusion_translate, weakDeriv_translate] using h

/-- **Strong continuity of translations**: the translate of an element of `Hᵏ_Λ` depends
continuously on the translation vector. -/
theorem continuous_translate (x : sobolevSpace Λ k) : Continuous fun a ↦ translate a x := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  have h : Tendsto (fun a ↦ translate b (translate (a - b) x)) (𝓝 b) (𝓝 (translate b x)) :=
    ((translate b).continuous.tendsto x).comp ((tendsto_translate_zero x).comp
      ((continuous_id.sub continuous_const).tendsto' b 0 (sub_self b)))
  simpa only [ContinuousAt, ← translate_add, add_sub_cancel] using h

/-! ### The increment of a translation -/

/-- On the whole space, the increment of a translation of a function in `H¹`. -/
private theorem norm_translate_sub_le_of_bot (a : EuclideanSpace ℝ (Fin n))
    (y : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) 1) :
    ‖translate a (inclusion zero_le_one y) - inclusion zero_le_one y‖ ≤ ‖a‖ * ‖y‖ := by
  set w := wkpEquiv n 1 y
  have hw : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
    rw [← Wkp.value_one]
    exact value_wkpEquiv_ae_eq y
  have hw0 : w ∈ w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 := by
    rw [w1p0Submodule_top_eq_top (p := 2) ENNReal.ofNat_ne_top]
    exact Submodule.mem_top
  have h := W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient a hw0
  have h' : ‖translate a (inclusion zero_le_one y) - inclusion zero_le_one y‖ₑ ≤ ‖a‖ₑ * ‖y‖ₑ := by
    rw [eNorm_translate_sub (.univ_of_subsingleton volume), Measure.restrict_univ, coe_inclusion]
    calc _ = eLpNorm (fun z ↦ W1p.value w (z + a) - W1p.value w z) 2 volume := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hw, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hw]
            with z h₁ h₂
          rw [h₁, h₂]
      _ ≤ ‖a‖ₑ * ‖W1p.gradient w‖ₑ := h
      _ ≤ ‖a‖ₑ * ‖y‖ₑ := by
          gcongr
          rw [eNorm_le_iff_norm_le]
          exact (W1p.norm_gradient_le w).trans_eq (norm_wkpEquiv_one y)
  have h'' := ENNReal.toReal_mono (by finiteness) h'
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using h''

variable (Λ) in
/-- The increment of a translation at order zero. Small translations are controlled by the
localisation and the estimate on the whole space, large ones by the triangle inequality. -/
private theorem exists_norm_translate_sub_le_order_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ 1),
      ‖translate a (inclusion zero_le_one x) - inclusion zero_le_one x‖ ≤ C * ‖a‖ * ‖x‖ := by
  obtain ⟨χ, hχ, hχc, -, hsum⟩ := Λ.exists_hasSum_translates_eq_one
  obtain ⟨C, hC0, hC⟩ := exists_norm_translate_sub_le_localize hχ hχc hsum
  refine ⟨max 2 (C * ‖localize 1 hχ hχc‖), by positivity, fun a x ↦ ?_⟩
  rcases le_total ‖a‖ 1 with ha | ha
  · calc _ ≤ C * ‖translate a (localize 0 hχ hχc (inclusion zero_le_one x)) -
            localize 0 hχ hχc (inclusion zero_le_one x)‖ := hC a ha _
      _ ≤ C * (‖a‖ * ‖localize 1 hχ hχc x‖) := by
          rw [← inclusion_localize]
          gcongr
          exact norm_translate_sub_le_of_bot a _
      _ ≤ C * (‖a‖ * (‖localize 1 hχ hχc‖ * ‖x‖)) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = C * ‖localize 1 hχ hχc‖ * ‖a‖ * ‖x‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · calc _ ≤ ‖inclusion zero_le_one x‖ + ‖inclusion zero_le_one x‖ := by
          simpa only [LinearIsometryEquiv.norm_map] using
            norm_sub_le (translate a (inclusion zero_le_one x)) (inclusion zero_le_one x)
      _ ≤ 2 * 1 * ‖x‖ := by linarith [norm_inclusion_le zero_le_one x]
      _ ≤ _ := by gcongr; exact le_max_left _ _

variable (Λ k) in
/-- **The increment of a translation**: `‖τ_a x - x‖_{Hᵏ_Λ} ≤ C ‖a‖ ‖x‖_{Hᵏ⁺¹_Λ}`, with a constant
that depends on `Λ` and `k` only. -/
theorem exists_norm_translate_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ (k + 1)),
      ‖translate a (inclusion k.le_succ x) - inclusion k.le_succ x‖ ≤ C * ‖a‖ * ‖x‖ := by
  induction k with
  | zero => exact exists_norm_translate_sub_le_order_zero Λ
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := exists_norm_translate_sub_le_order_zero Λ
    obtain ⟨D, hD0, hD⟩ := ih
    refine ⟨√(C ^ 2 + n * D ^ 2), Real.sqrt_nonneg _, fun a x ↦ ?_⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    refine (norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq _).trans ?_
    calc _ ≤ (C * ‖a‖ * ‖x‖) ^ 2 + ∑ _i : Fin n, (D * ‖a‖ * ‖x‖) ^ 2 := by
          gcongr with i
          · rw [map_sub, inclusion_translate, inclusion_inclusion,
              ← inclusion_inclusion zero_le_one (Nat.succ_le_succ (Nat.zero_le (k + 1)))]
            refine (hC a _).trans ?_
            gcongr
            exact norm_inclusion_le _ x
          · rw [map_sub, weakDeriv_translate, ← inclusion_weakDeriv k.le_succ]
            refine (hD a _).trans ?_
            gcongr
            exact norm_weakDeriv_le i x
      _ = _ := by
          simp only [mul_pow, Real.sq_sqrt (show 0 ≤ C ^ 2 + n * D ^ 2 by positivity),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end TauCeti.PartiallyPeriodicSobolev
