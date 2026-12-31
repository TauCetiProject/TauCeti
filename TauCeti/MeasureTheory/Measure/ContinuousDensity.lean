/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Continuous densities

A continuous density of a measure is determined at every point, not only almost everywhere, by the
measure. This file records the order form of this fact,
`MeasureTheory.le_of_withDensity_ofReal_le`, and a criterion which recognizes a continuous function
on the line as a density from countably many identities,
`MeasureTheory.eq_withDensity_ofReal_of_forall_measureReal_Icc_rat`. Since the criterion uses only
intervals with rational endpoints, it can be applied to random measures outside one null set.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- If the measure with continuous density `f` is at most the measure with continuous density
`g ≥ 0`, then `f ≤ g` at every point. The reference measure is positive on nonempty open sets. -/
theorem le_of_withDensity_ofReal_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (h : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤
      μ.withDensity fun x ↦ ENNReal.ofReal (g x)) (x : X) : f x ≤ g x := by
  have hae : (fun x ↦ ENNReal.ofReal (f x)) ≤ᵐ[μ] fun x ↦ ENNReal.ofReal (g x) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.measurable.ennreal_ofReal
      fun s hs _ ↦ ?_
    simpa only [withDensity_apply _ hs] using h s
  have hopen : IsOpen {x | g x < f x} := isOpen_lt hg hf
  have hnull : μ {x | g x < f x} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hae
    exact fun hle ↦ hx.not_ge ((ENNReal.ofReal_le_ofReal_iff (hg0 x)).1 hle)
  by_contra hx
  exact (hopen.measure_pos μ ⟨x, not_le.1 hx⟩).ne' hnull

/-- **A continuous density is recognized on rational intervals.** If the real mass of every interval
`[p, q]` with rational endpoints under a locally finite measure `μ` on the line is the integral of a
continuous function `ℓ` over it, then `ℓ` is nonnegative and `μ` has density `ℓ`. -/
theorem eq_withDensity_ofReal_of_forall_measureReal_Icc_rat {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (h : ∀ p q : ℚ, p ≤ q → μ.real (Icc (p : ℝ) q) = ∫ x in Icc (p : ℝ) q, ℓ x) :
    (∀ x, 0 ≤ ℓ x) ∧ μ = volume.withDensity fun x ↦ ENNReal.ofReal (ℓ x) := by
  have hnonneg (x : ℝ) : 0 ≤ ℓ x := by
    by_contra! hx
    -- Near a point where `ℓ` is negative, the integral over a rational interval is negative.
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hℓ.continuousAt.eventually_lt_const (show ℓ x < ℓ x / 2 by linarith))
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hpq : (p : ℝ) < q := hp₂.trans hq₁
    have hle : ∫ y in Icc (p : ℝ) q, ℓ y ≤ ∫ _ in Icc (p : ℝ) q, ℓ x / 2 :=
      setIntegral_mono_on hℓ.integrableOn_Icc (integrableOn_const (by simp)) measurableSet_Icc
        fun y hy ↦ (hball y (by
          rw [Real.ball_eq_Ioo]
          exact ⟨hp₁.trans_le hy.1, hy.2.trans_lt hq₂⟩)).le
    rw [← h p q (by exact_mod_cast hpq.le), setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hpq.le] at hle
    have := mul_neg_of_pos_of_neg (sub_pos.2 hpq) (show ℓ x / 2 < 0 by linarith)
    exact (measureReal_nonneg.trans hle).not_gt this
  refine ⟨hnonneg, Real.measure_ext_Ioo_rat fun p q ↦ ?_⟩
  rcases le_or_gt (q : ℝ) p with hpq | hpq
  · simp [Ioo_eq_empty_of_le hpq]
  have hIcc (p q : ℚ) (hpq : p ≤ q) : μ (Icc (p : ℝ) q) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (ℓ x)) (Icc (p : ℝ) q) := by
    rw [withDensity_apply _ measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
      hℓ.integrableOn_Icc (ae_of_all _ hnonneg), ← h p q hpq,
      ofReal_measureReal isCompact_Icc.measure_ne_top]
  have hnull (p : ℚ) : μ {(p : ℝ)} = 0 := by
    simpa [withDensity_apply _ (measurableSet_singleton _)] using hIcc p p le_rfl
  have hends : μ (Ioo (p : ℝ) q) = μ (Icc (p : ℝ) q) := by
    refine le_antisymm (measure_mono Ioo_subset_Icc_self) ?_
    calc μ (Icc (p : ℝ) q) ≤ μ (Ioo (p : ℝ) q ∪ {(p : ℝ), (q : ℝ)}) :=
          measure_mono (Ioo_union_both hpq.le).ge
      _ ≤ μ (Ioo (p : ℝ) q) + (μ {(p : ℝ)} + μ {(q : ℝ)}) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le {(p : ℝ)} {(q : ℝ)}) _)
      _ = μ (Ioo (p : ℝ) q) := by simp [hnull]
  rw [hends, hIcc p q (by exact_mod_cast hpq.le), withDensity_apply _ measurableSet_Icc,
    withDensity_apply _ measurableSet_Ioo, restrict_Ioo_eq_restrict_Icc]

end MeasureTheory
