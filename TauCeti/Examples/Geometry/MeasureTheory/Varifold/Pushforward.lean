/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Pushforward

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Examples of push-forwards of varifolds

* The dilation `y ↦ 2 y` doubles the mass of every `1`-varifold, although the image of a measure
  under a map has the same mass.
* The orthogonal projection onto the complement of a line `ℝ u` sends a varifold carried by pairs
  with plane `ℝ u` to `0`: it does not leave an atom at the image point.
* For `t ↦ t ^ 2` on the line, the push-forward of the interval `[-1, 1]` has mass `2`: it is the
  interval `[0, 1]` with multiplicity two.
* Properness on the support is needed for finiteness on compact sets: a constant map sends the
  `0`-varifold given by the integers in the line to a point of infinite mass.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Euclidean
open scoped ENNReal

namespace TauCeti.Examples.VarifoldPushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Opens E}

/-- The dilation `y ↦ 2 y` doubles the mass of a `1`-varifold. -/
theorem pushforward_two_smul_univ (V : Measure (W × grassmannian ℝ E 1)) :
    pushforward (fun y ↦ (2 : ℝ) • y) ⊤ V univ = 2 * V univ := by
  have h := pushforward_dilation V 0 (r := 2⁻¹) (by norm_num)
  simp only [inv_inv, sub_zero] at h
  rw [h, blowUp_apply_univ, pow_one, ENNReal.ofReal_inv_of_pos two_pos, inv_inv]
  simp

/-- The projection onto the orthogonal complement of the line `P` sends the varifold given by a
measure `μ` with constant plane `P` to `0`. -/
theorem pushforward_projection_eq_zero (μ : Measure W) (P : grassmannian ℝ E 1) :
    pushforward (ContinuousLinearMap.id ℝ E - (P : E →L[ℝ] E)) ⊤ (μ.map fun x ↦ (x, P)) = 0 := by
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (P : E →L[ℝ] E)
  have hP : IsIdempotentElem (P : E →L[ℝ] E) :=
    (grassmannian.isStarProjection P.property).isIdempotentElem
  have hm : Measurable fun x : W ↦ (x, P) := measurable_id.prodMk measurable_const
  refine pushforward_eq_zero_of_not_injOn L.contDiff.contDiffOn (fun _ _ ↦ Opens.mem_top _) ?_
  have hL : ¬ InjOn L ((P : E →L[ℝ] E).range : Set E) := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (P : E →L[ℝ] E).range) fun h ↦ by
        have h1 := grassmannian.finrank_range P.property
        rw [h, finrank_bot] at h1
        exact zero_ne_one h1
    obtain ⟨v, rfl⟩ := hw
    refine fun h ↦ hw0 (h ⟨v, rfl⟩ (Submodule.zero_mem _) ?_)
    have h2 : (P : E →L[ℝ] E) ((P : E →L[ℝ] E) v) = (P : E →L[ℝ] E) v := DFunLike.congr_fun hP v
    simp [L, h2]
  have hd (y : E) : fderiv ℝ L y = L := L.fderiv
  have hae : ∀ᵐ p ∂μ.map (fun x : W ↦ (x, P)), p.2 = P :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_const)).2
      (.of_forall fun _ ↦ rfl)
  filter_upwards [hae] with p hp
  rw [hp, hd]
  exact hL

/-- The line, as a point of `G(ℝ, 1)`. -/
def line : grassmannian ℝ ℝ 1 := grassmannian.spanLine ℝ 1 one_ne_zero

/-- The interval `[-1, 1]` as a `1`-varifold on the line. -/
def intervalVarifold : Measure ((⊤ : Opens ℝ) × grassmannian ℝ ℝ 1) :=
  (volume.restrict (Icc (-1 : ℝ) 1)).map fun t ↦ (⟨t, Opens.mem_top t⟩, line)

/-- The push-forward of `[-1, 1]` under `t ↦ t ^ 2` has mass `2`: it covers `[0, 1]` twice. -/
theorem weight_pushforward_sq_univ :
    weight (pushforward (fun t : ℝ ↦ t ^ 2) ⊤ intervalVarifold) univ = 2 := by
  have hf : ContDiff ℝ 1 fun t : ℝ ↦ t ^ 2 := by fun_prop
  have hJ (t : ℝ) : grassmannian.jacobian (fderiv ℝ (fun t : ℝ ↦ t ^ 2) t) line = |2 * t| := by
    have h : fderiv ℝ (fun t : ℝ ↦ t ^ 2) t = (2 * t) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp
    rw [h, grassmannian.jacobian_smul, grassmannian.jacobian_id, mul_one, pow_one]
  have hm : Measurable fun t : ℝ ↦ ((⟨t, Opens.mem_top t⟩, line) :
      (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1) :=
    measurable_id.subtype_mk.prodMk measurable_const
  have hc : Continuous fun p : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1 ↦
      grassmannian.jacobian (fderiv ℝ (fun t : ℝ ↦ t ^ 2) p.1) p.2 :=
    grassmannian.continuous_jacobian.comp
      (((hf.continuous_fderiv one_ne_zero).comp (continuous_subtypeVal.comp continuous_fst)).prodMk
        continuous_snd)
  rw [weight_pushforward_apply hf.contDiffOn (fun _ _ ↦ Opens.mem_top _) MeasurableSet.univ]
  simp only [mem_univ, ofPred_true, Measure.restrict_univ]
  rw [intervalVarifold, lintegral_map hc.measurable.ennreal_ofReal hm]
  simp only [hJ]
  have hi : IntegrableOn (fun t : ℝ ↦ |2 * t|) (Icc (-1) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ |2 * t|).continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t ↦ abs_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h : ∫ t in (-1 : ℝ)..1, |2 * t| = 2 := by
    have h₁ : ∫ t in (-1 : ℝ)..0, |2 * t| = 1 := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ -2 * t) fun t ht ↦ ?_]
      · rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
      · rw [uIcc_of_le (by norm_num)] at ht
        simp only
        rw [abs_of_nonpos (by linarith [ht.2])]
        ring
    have h₂ : ∫ t in (0 : ℝ)..1, |2 * t| = 1 := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ 2 * t) fun t ht ↦ ?_]
      · rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
      · rw [uIcc_of_le (by norm_num)] at ht
        exact abs_of_nonneg (by linarith [ht.1])
    have hc : Continuous fun t : ℝ ↦ |2 * t| := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), h₁, h₂]
    norm_num
  rw [h]
  simp

/-- The only point of `G(ℝ, 0)`. -/
def point : grassmannian ℝ ℝ 0 := ⟨0, by rw [grassmannian_zero]; rfl⟩

/-- The integers as a `0`-varifold on the line. -/
def integerVarifold : Measure ((⊤ : Opens ℝ) × grassmannian ℝ ℝ 0) :=
  Measure.sum fun n : ℤ ↦ Measure.dirac (⟨n, Opens.mem_top _⟩, point)

/-- A constant map, which is not proper on the integers, sends them to a point of infinite mass. -/
theorem weight_pushforward_const_singleton :
    weight (pushforward (fun _ : ℝ ↦ (0 : ℝ)) ⊤ integerVarifold) {0} = ∞ := by
  have hJ (p : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 0) :
      grassmannian.jacobian (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) p.1) p.2 = 1 := by
    have : Subsingleton (p.2 : ℝ →L[ℝ] ℝ).range :=
      Module.finrank_zero_iff.1 (grassmannian.finrank_range p.2.property)
    rw [grassmannian.jacobian_def, LinearMap.normDet_of_subsingleton]
  rw [weight_pushforward_apply contDiff_const.contDiffOn (fun _ _ ↦ Opens.mem_top _)
    (measurableSet_singleton _)]
  simp only [hJ, mem_singleton_iff, ofPred_true, Measure.restrict_univ, ENNReal.ofReal_one,
    lintegral_const, one_mul]
  rw [integerVarifold, Measure.sum_apply _ MeasurableSet.univ]
  simp

end TauCeti.Examples.VarifoldPushforward
