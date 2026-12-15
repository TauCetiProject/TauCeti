/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.OrbitChart.Volume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Simultaneous visits with an inverse Lipschitz bound

For two base points, compare the exceptional parameters in a chart.
An inverse Lipschitz estimate controls the volume of the second
exceptional set after the change of parameters. One can exclude an
additional null set of parameters.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace MeasureTheory

variable {k : ℕ}

/-- An inverse Lipschitz estimate controls the volume of a preimage
inside the domain of the estimate. No measurability is needed. -/
theorem volume_inter_preimage_le_of_inverse_bound {D : Set (Fin k → ℝ)}
    {θ : (Fin k → ℝ) → Fin k → ℝ}
    (h : ∀ u ∈ D, ∀ w ∈ D, ‖u - w‖ ≤ 2 * ‖θ u - θ w‖) (A : Set (Fin k → ℝ)) :
    volume (D ∩ θ ⁻¹' A) ≤ (2 : ℝ≥0∞) ^ k * volume A := by
  have hi : InjOn θ D := by
    intro u hu w hw he
    have hh := h _ hu _ hw
    rw [he, sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  have hl : LipschitzOnWith 2 (Function.invFunOn θ D) (θ '' (D ∩ θ ⁻¹' A)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hi.leftInvOn_invFunOn hu.1, hi.leftInvOn_invFunOn hw.1, dist_eq_norm, dist_eq_norm]
    exact_mod_cast h _ hu.1 _ hw.1
  have hb := volume_image_le_of_lipschitzOnWith hl
  rw [hi.invFunOn_image inter_subset_left] at hb
  push_cast at hb
  exact hb.trans (mul_le_mul_right (measure_mono (image_subset_iff.mpr inter_subset_right)) _)

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : (Fin k → ℝ) → G} (hf : Continuous f)
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)

include hf hμ in
/-- Two points of a positive set admit simultaneous visits through
any parameter change satisfying the inverse bound. The parameter can
also avoid any prescribed null set. -/
theorem exists_chart_pairs {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∃ A : Set X, μ A ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ A,
        ∀ θ : (Fin k → ℝ) → Fin k → ℝ,
        MapsTo θ (closedBall 0 r) (closedBall 0 1) →
        (∀ u ∈ closedBall (0 : Fin k → ℝ) r, ∀ w ∈ closedBall (0 : Fin k → ℝ) r,
          ‖u - w‖ ≤ 2 * ‖θ u - θ w‖) →
        ∀ p : (Fin k → ℝ) → Prop, (∀ᵐ u ∂volume, p u) →
        ∃ u ∈ closedBall (0 : Fin k → ℝ) r,
          p u ∧ f u • x ∈ Q ∧ f (θ u) • y ∈ Q := by
  let D := closedBall (0 : Fin k → ℝ) r
  let K := closedBall (0 : Fin k → ℝ) (max r 1)
  have hD : 0 < volume D := measure_closedBall_pos _ _ hr
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : (1 + (2 : ℝ≥0∞) ^ k) ≠ ⊤ := by finiteness
  obtain ⟨δ, hδ, hsmall⟩ := ENNReal.exists_pos_mul_lt hne hD.ne'
  obtain ⟨ε, hε, hscale⟩ := ENNReal.exists_pos_mul_lt (a := volume K)
    hK.measure_lt_top.ne hδ.ne'
  refine ⟨ε, hε, fun Q hq hq' ↦ ?_⟩
  let E (x : X) := {z ∈ K | f z • x ∉ Q}
  let A := {x | volume (E x) < δ}
  have hA : μ A ≠ 0 := by
    intro hz
    have he : ∀ᵐ x ∂μ, δ ≤ volume (E x) :=
      (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ h ↦ le_of_not_gt h
    have h := lintegral_mono_ae he
    rw [lintegral_const, measure_univ, mul_one] at h
    have he' : (∫⁻ x, volume (E x) ∂μ) = μ Qᶜ * volume K :=
      lintegral_volume_smul_mem hf hμ hq.compl hK.measurableSet
    exact hscale.not_ge (h.trans (he'.le.trans (mul_le_mul_left hq'.le _)))
  refine ⟨A, hA, ?_⟩
  intro x hx y hy θ ht hb p hp
  by_contra! hh
  have hs : D ≤ᵐ[volume] E x ∪ (D ∩ θ ⁻¹' E y) := by
    filter_upwards [hp] with u hu hud
    by_cases hx' : f u • x ∈ Q
    · exact Or.inr ⟨hud, closedBall_subset_closedBall (le_max_right ..) (ht hud),
        hh u hud hu hx'⟩
    exact Or.inl ⟨closedBall_subset_closedBall (le_max_left ..) hud, hx'⟩
  have hl := volume_inter_preimage_le_of_inverse_bound hb (E y)
  have ha : volume (E x) ≤ δ := le_of_lt hx
  have ha' : volume (E y) ≤ δ := le_of_lt hy
  rw [mul_add, mul_one, mul_comm δ] at hsmall
  exact hsmall.not_ge ((measure_mono_ae hs).trans ((measure_union_le _ _).trans
    (add_le_add ha (hl.trans (mul_le_mul_right ha' _)))))

end MeasureTheory
