/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.OrbitChart.Volume

/-!
# Simultaneous visits with an inverse Lipschitz bound

For two base points, compare the exceptional parameters in a chart.
An inverse Lipschitz estimate controls the volume of the second
exceptional set after the change of parameters. One can exclude an
additional null set of parameters.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace MeasureTheory

variable {k : ℕ}

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : (Fin k → ℝ) → G} (hf : Continuous f)
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)

include hf hμ in
/-- For each sufficiently large measurable target, there is a set of positive
measure whose points admit simultaneous visits in pairs. The change of
parameters must map the radius-`r` ball into the unit ball and satisfy the
inverse Lipschitz bound. The parameter can avoid any prescribed null set. -/
theorem _root_.Continuous.exists_pos_measure_set_simultaneous_visits
    (L : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∃ A : Set X, μ A ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ A,
        ∀ θ : (Fin k → ℝ) → Fin k → ℝ,
        MapsTo θ (closedBall 0 r) (closedBall 0 1) →
        (∀ u ∈ closedBall (0 : Fin k → ℝ) r, ∀ w ∈ closedBall (0 : Fin k → ℝ) r,
          ‖u - w‖ ≤ L * ‖θ u - θ w‖) →
        ∀ p : (Fin k → ℝ) → Prop, (∀ᵐ u ∂volume, p u) →
        ∃ u ∈ closedBall (0 : Fin k → ℝ) r,
          p u ∧ f u • x ∈ Q ∧ f (θ u) • y ∈ Q := by
  let D := closedBall (0 : Fin k → ℝ) r
  let K := closedBall (0 : Fin k → ℝ) (max r 1)
  have hD : 0 < volume D := measure_closedBall_pos _ _ hr
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : (1 + (L : ℝ≥0∞) ^ k) ≠ ⊤ := by finiteness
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
      lintegral_measure_smul_mem volume
        ((hf.comp continuous_fst).smul continuous_snd).measurable hμ hq.compl hK.measurableSet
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
  have hl := TauCeti.volume_inter_preimage_le_of_antilipschitz hb (E y)
  rw [Fintype.card_fin] at hl
  have ha : volume (E x) ≤ δ := le_of_lt hx
  have ha' : volume (E y) ≤ δ := le_of_lt hy
  rw [mul_add, mul_one, mul_comm δ] at hsmall
  exact hsmall.not_ge ((measure_mono_ae hs).trans ((measure_union_le _ _).trans
    (add_le_add ha (hl.trans (mul_le_mul_right ha' _)))))

end MeasureTheory
