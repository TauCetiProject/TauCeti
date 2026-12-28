/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Domain
public import TauCeti.Analysis.Sobolev.Fractional.RealInterpolation
public import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
public import TauCeti.Analysis.Sobolev.Trace.Extension

import TauCeti.Analysis.Sobolev.GraphStep.Coordinates
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# `W^{1,p}` functions have fractional Sobolev regularity

For `0 < s < 1` and `1 ≤ p < ∞`, a function of `W^{1,p}` has finite Gagliardo–Slobodeckij energy
of order `s`, on the whole space, on a half-space and on a bounded Lipschitz domain: there is `C`
with `‖u‖ₚ + [u]_{s,p,Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}`, so `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)`.

On the whole space, of dimension `d`, this is the scalar case of the inclusion
`TauCeti.FractionalSobolev.ofWeakDerivStep` of the weak-derivative graph space, with the constant

`C_{s,p} = 1 + 4 (d μ(B(0, 1))) ^ (1 / p) c_{s,p}`,

where `c_{s,p}` is `TauCeti.CompatibleCouple.kMethodConst`, which is finite for `0 < s < 1`
(`TauCeti.CompatibleCouple.kMethodConst_lt_top`). The scalar function `u` is viewed in the graph
space through `TauCeti.WeakDerivStep.smulRightW1pL`, which at most doubles the norm.

Restricting to an open set `Ω` only decreases the `Lᵖ` norm and the energy
(`TauCeti.W1p.slobodeckijEnergy_value_restrictL_le`). A domain with a bounded extension operator
`T : W^{1,p}(Ω) → W^{1,p}(ℝᵈ)` therefore satisfies `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)`, with constant
`C_{s,p} ‖T‖` (`TauCeti.w1p_value_mem_fractionalSobolevSet_of_restrictL_comp_eq_id`). This covers
the half-space, by even reflection (`TauCeti.W1p.extendByReflectionL`), and every bounded
Lipschitz domain (`TauCeti.W1p.exists_extensionL_of_isLipschitzDomain`).

## Main statements

* `TauCeti.W1p.slobodeckijEnergy_value_lt_top`,
  `TauCeti.W1p.enorm_value_add_slobodeckijEnergy_rpow_le`: on the whole space, for any additive
  Haar measure, `u ∈ W^{1,p}` has finite energy and `‖u‖ₚ + [u]_{s,p} ≤ C_{s,p} ‖u‖_{W^{1,p}}`.
* `TauCeti.w1p_value_mem_fractionalSobolevSet_top`: on the whole space, `W^{1,p} ⊆ W^{s,p}` with
  the same bound.
* `TauCeti.w1p_value_mem_fractionalSobolevSet_of_restrictL_comp_eq_id`: on an open set `Ω` with a
  bounded extension operator `T`, `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` with
  `‖u‖ₚ + [u]_{s,p,Ω} ≤ C_{s,p} ‖T‖ ‖u‖_{W^{1,p}(Ω)}`.
* `TauCeti.w1p_value_mem_fractionalSobolevSet_normalHalfSpace`: on the half-space,
  `W^{1,p} ⊆ W^{s,p}` with `‖u‖ₚ + [u]_{s,p} ≤ 2 C_{s,p} ‖u‖_{W^{1,p}}`.
* `TauCeti.w1p_value_mem_fractionalSobolevSet`: on a bounded Lipschitz domain,
  `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` with `‖u‖ₚ + [u]_{s,p,Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}`.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, Proposition 2.2.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace Metric
open scoped ENNReal NNReal

namespace TauCeti

section Haar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- Viewing a scalar `W^{1,p}` function as an element of the weak-derivative graph space at most
doubles its norm. -/
private theorem norm_smulRightW1pL_one_le {Ω : Opens E} (u : W1p μ Ω p) :
    ‖WeakDerivStep.smulRightW1pL (1 : ℝ) u‖ ≤ 2 * ‖u‖ := by
  have hG : ‖WeakDerivStep.smulRightGradientL (E := E) (1 : ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simpa using norm_inner_le_norm (𝕜 := ℝ) g v
  refine (WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv _ _).trans ?_
  rw [WeakDerivStep.prev_smulRightW1pL, WeakDerivStep.weakFDeriv_smulRightW1pL, two_mul]
  refine add_le_add ?_ ?_
  · refine ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).norm_compLp_le _).trans ?_
    simpa using W1p.norm_value_le u
  · exact ((WeakDerivStep.smulRightGradientL (1 : ℝ)).norm_compLp_le _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hG).trans (W1p.norm_gradient_le u)

/-- The field of the graph-space element attached to a scalar `W^{1,p}` function `u` is `u`. -/
private theorem topBaseL_smulRightW1pL_one_ae (u : W1p μ ⊤ p) :
    WeakDerivStep.topBaseL _ (WeakDerivStep.smulRightW1pL (1 : ℝ) u) =ᵐ[μ] W1p.value u := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).coeFn_compLpL (W1p.value u)
  rw [WeakDerivStep.coeFn_topBaseL, WeakDerivStep.prev_smulRightW1pL, ContinuousLinearMap.id_apply]
  filter_upwards [ae_mono (Measure.restrict_coe_opens_top μ).ge h] with x hx
  simpa using hx

/-- **A `W^{1,p}` function on the whole space has finite fractional energy.** For an additive Haar
measure, `1 ≤ p < ∞` and `0 < s < 1`, the Gagliardo–Slobodeckij energy of order `s` of
`u ∈ W^{1,p}` is finite. -/
theorem W1p.slobodeckijEnergy_value_lt_top (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : W1p μ ⊤ p) : slobodeckijEnergy μ s p (W1p.value u) < ∞ := by
  rw [← slobodeckijEnergy_congr_ae (topBaseL_smulRightW1pL_one_ae u)]
  exact slobodeckijEnergy_topBaseL_lt_top hp ⟨hs0, hs1⟩ _

/-- **The fractional norm of a `W^{1,p}` function on the whole space.** For an additive Haar measure
on a space of dimension `d`, `1 ≤ p < ∞` and `0 < s < 1`, every `u ∈ W^{1,p}` satisfies
`‖u‖ₚ + [u]_{s,p} ≤ C_{s,p} ‖u‖_{W^{1,p}}` with
`C_{s,p} = 1 + 4 (d μ(B(0, 1))) ^ (1 / p) c_{s,p}`, where `c_{s,p}` is
`TauCeti.CompatibleCouple.kMethodConst`. -/
theorem W1p.enorm_value_add_slobodeckijEnergy_rpow_le (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (u : W1p μ ⊤ p) :
    ‖W1p.value u‖ₑ + slobodeckijEnergy μ s p (W1p.value u) ^ (1 / p.toReal) ≤
      (1 + 4 * (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) *
        CompatibleCouple.kMethodConst s p) * ‖u‖ₑ := by
  set w := WeakDerivStep.smulRightW1pL (1 : ℝ) u
  have hw : ‖w‖ ≤ 2 * ‖u‖ := norm_smulRightW1pL_one_le u
  have hf : ‖WeakDerivStep.topBaseL _ w‖ ≤ 2 * ‖u‖ :=
    ((WeakDerivStep.norm_topBaseL _ w).trans_le (WeakDerivStep.norm_prev_le _ w)).trans hw
  have hfw : ‖WeakDerivStep.topBaseL _ w‖ ^ (1 - s) * ‖w‖ ^ s ≤ 2 * ‖u‖ :=
    calc _ ≤ (2 * ‖u‖) ^ (1 - s) * (2 * ‖u‖) ^ s := by
          gcongr
      _ = 2 * ‖u‖ := by
          rw [← Real.rpow_add' (by positivity) (by simp), sub_add_cancel, Real.rpow_one]
  rw [← slobodeckijEnergy_congr_ae (topBaseL_smulRightW1pL_one_ae u), add_mul, one_mul]
  refine add_le_add (W1p.enorm_value_le u)
    ((slobodeckijEnergy_topBaseL_rpow_one_div_le hp s w).trans ?_)
  calc _ ≤ 2 * (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) * CompatibleCouple.kMethodConst s p *
        ENNReal.ofReal (2 * ‖u‖) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_norm]
      ring

/-- Restricting a `W^{1,p}` function to a smaller open set does not increase its energy. -/
theorem W1p.slobodeckijEnergy_value_restrictL_le {U Ω : Opens E} (hU : U ≤ Ω) (s : ℝ)
    (u : W1p μ Ω p) :
    slobodeckijEnergy (μ.restrict U) s p (W1p.value (W1p.restrictL hU u)) ≤
      slobodeckijEnergy (μ.restrict Ω) s p (W1p.value u) := by
  rw [slobodeckijEnergy_congr_ae (W1p.value_restrictL_ae hU u)]
  exact slobodeckijEnergy_mono_measure (Measure.restrict_mono hU le_rfl) _ _ _

end Haar

section Domains

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p}` embeds in `W^{s,p}` on the whole space.** For `0 < s < 1` and `1 ≤ p < ∞`, every
`u ∈ W^{1,p}` lies in `W^{s,p}`, and `‖u‖ₚ + [u]_{s,p} ≤ C_{s,p} ‖u‖_{W^{1,p}}` with the constant
`C_{s,p}` of `TauCeti.W1p.enorm_value_add_slobodeckijEnergy_rpow_le`. -/
theorem w1p_value_mem_fractionalSobolevSet_top (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : W1p (volume : Measure F) ⊤ p) :
    W1p.value u ∈ fractionalSobolevSet ⊤ s p ∧
      ‖W1p.value u‖ₑ + slobodeckijEnergy (volume.restrict ((⊤ : Opens F) : Set F)) s p
          (W1p.value u) ^ (1 / p.toReal) ≤
        (1 + 4 * (finrank ℝ F * volume (ball (0 : F) 1)) ^ (1 / p.toReal) *
          CompatibleCouple.kMethodConst s p) * ‖u‖ₑ := by
  have h : slobodeckijEnergy (volume.restrict ((⊤ : Opens F) : Set F)) s p (W1p.value u) =
      slobodeckijEnergy volume s p (W1p.value u) :=
    congrArg (slobodeckijEnergy · s p (W1p.value u)) (Measure.restrict_coe_opens_top volume)
  rw [mem_fractionalSobolevSet_iff, h]
  exact ⟨(W1p.slobodeckijEnergy_value_lt_top hp hs0 hs1 u).ne,
    W1p.enorm_value_add_slobodeckijEnergy_rpow_le hp hs0 hs1 u⟩

/-- **`W^{1,p}` embeds in `W^{s,p}` on an extension domain.** Let `T : W^{1,p}(Ω) → W^{1,p}(F)` be
a bounded linear extension operator, a right inverse of restriction to the open set `Ω`. For
`0 < s < 1` and `1 ≤ p < ∞`, every `u ∈ W^{1,p}(Ω)` lies in `W^{s,p}(Ω)`, and
`‖u‖ₚ + [u]_{s,p,Ω} ≤ C_{s,p} ‖T‖ ‖u‖_{W^{1,p}(Ω)}` with the constant `C_{s,p}` of
`TauCeti.W1p.enorm_value_add_slobodeckijEnergy_rpow_le`. So `Ω` enters only through `‖T‖`. -/
theorem w1p_value_mem_fractionalSobolevSet_of_restrictL_comp_eq_id {Ω : Opens F} (hp : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {T : W1p volume Ω p →L[ℝ] W1p volume ⊤ p}
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p))
    (u : W1p volume Ω p) :
    W1p.value u ∈ fractionalSobolevSet Ω s p ∧
      ‖W1p.value u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set F)) s p
          (W1p.value u) ^ (1 / p.toReal) ≤
        (1 + 4 * (finrank ℝ F * volume (ball (0 : F) 1)) ^ (1 / p.toReal) *
          CompatibleCouple.kMethodConst s p) * ‖T‖ₑ * ‖u‖ₑ := by
  obtain ⟨hmem, hle⟩ := w1p_value_mem_fractionalSobolevSet_top hp hs0 hs1 (T u)
  have hvu : W1p.restrictL le_top (T u) = u := congrArg (· u) hT
  have hE := W1p.slobodeckijEnergy_value_restrictL_le (le_top : Ω ≤ ⊤) s (T u)
  have hN : ‖W1p.value u‖ₑ ≤ ‖W1p.value (T u)‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def,
      ← eLpNorm_congr_ae (W1p.value_ae_eq_of_restrictL_comp_eq_id le_top hT u)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono le_top le_rfl)
  rw [hvu] at hE
  refine ⟨mem_fractionalSobolevSet_iff.2 (ne_top_of_le_ne_top
    (mem_fractionalSobolevSet_iff.1 hmem) hE), ?_⟩
  rw [mul_assoc]
  refine (add_le_add hN (ENNReal.rpow_le_rpow hE (by positivity))).trans (hle.trans ?_)
  gcongr
  exact T.le_opENorm u

/-- **`W^{1,p}` of a half-space embeds in `W^{s,p}`.** For `0 < s < 1` and `1 ≤ p < ∞`, every
`u ∈ W^{1,p}` of the half-space `H = {x | a < x.fst}` of `ℝ × E` lies in `W^{s,p}(H)`, and
`‖u‖ₚ + [u]_{s,p,H} ≤ 2 C_{s,p} ‖u‖_{W^{1,p}(H)}`, where `C_{s,p}` is the constant of
`TauCeti.W1p.enorm_value_add_slobodeckijEnergy_rpow_le`; the even reflection extends `u` with norm
at most `2`. -/
theorem w1p_value_mem_fractionalSobolevSet_normalHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hp : p ≠ ∞) (a : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    W1p.value u ∈ fractionalSobolevSet (normalHalfSpace a) s p ∧
      ‖W1p.value u‖ₑ + slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _))
          s p (W1p.value u) ^ (1 / p.toReal) ≤
        2 * (1 + 4 * (finrank ℝ (WithLp 2 (ℝ × E)) *
          volume (ball (0 : WithLp 2 (ℝ × E)) 1)) ^ (1 / p.toReal) *
            CompatibleCouple.kMethodConst s p) * ‖u‖ₑ := by
  have hR : (W1p.restrictL le_top).comp (W1p.extendByReflectionL (E := E) (p := p) a) =
      ContinuousLinearMap.id ℝ _ := by
    ext1 v
    exact W1p.restrictL_extendByReflectionL a v
  obtain ⟨hmem, hle⟩ :=
    w1p_value_mem_fractionalSobolevSet_of_restrictL_comp_eq_id hp hs0 hs1 hR u
  have hT : ‖W1p.extendByReflectionL (E := E) (p := p) a‖ₑ ≤ 2 :=
    calc _ = ENNReal.ofReal ‖W1p.extendByReflectionL (E := E) (p := p) a‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_two (W1p.norm_extendByReflectionL_le a))
      _ = 2 := ENNReal.ofReal_ofNat 2
  refine ⟨hmem, hle.trans ?_⟩
  rw [mul_comm (2 : ℝ≥0∞) (1 + _)]
  gcongr

/-- **`W^{1,p}` of a bounded Lipschitz domain embeds in `W^{s,p}`.** For `0 < s < 1` and
`1 ≤ p < ∞`, every `u ∈ W^{1,p}(Ω)` lies in `W^{s,p}(Ω)`, and
`‖u‖ₚ + [u]_{s,p,Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}` with `C` independent of `u`; one can take
`C = C_{s,p} ‖T‖` for a bounded extension operator `T : W^{1,p}(Ω) → W^{1,p}(F)`, with `C_{s,p}`
the constant of `TauCeti.W1p.enorm_value_add_slobodeckijEnergy_rpow_le`. -/
theorem w1p_value_mem_fractionalSobolevSet {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Ω : Opens F} (hΩ : (Ω : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set F)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      W1p.value u ∈ fractionalSobolevSet Ω s p ∧
        ‖W1p.value u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set F)) s p
            (W1p.value u) ^ (1 / p.toReal) ≤ C * ‖u‖ₑ := by
  obtain ⟨T, hT, -⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := volume) (p := p) hΩ hb
  have hc : CompatibleCouple.kMethodConst s p ≠ ∞ :=
    (CompatibleCouple.kMethodConst_lt_top ⟨hs0, hs1⟩ p).ne
  have hB : volume (ball (0 : F) 1) ≠ ∞ := measure_ball_lt_top.ne
  lift (1 + 4 * (finrank ℝ F * volume (ball (0 : F) 1)) ^ (1 / p.toReal) *
    CompatibleCouple.kMethodConst s p) * ‖T‖ₑ to ℝ≥0 using by finiteness with C hC
  exact ⟨C, fun u ↦ hC ▸
    w1p_value_mem_fractionalSobolevSet_of_restrictL_comp_eq_id hp hs0 hs1 hT u⟩

end Domains

end TauCeti
