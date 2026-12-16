/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# Simultaneous visits with an inverse Lipschitz bound

Let the action of `f z` on `x` be jointly measurable and preserve the probability
for each `z`. Suppose that the complement of `Q` has sufficiently small measure.
There is a set `A` of positive measure such that each pair `x, y ∈ A` has a
common parameter `u` with `f u • x ∈ Q` and `f (θ u) • y ∈ Q`. The map `θ`
must send the ball of radius `r` into the ball of radius `R` and satisfy the inverse
Lipschitz bound. The choice of `A` is independent of `θ` and of any null set
that the parameter must avoid. One can exclude an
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

variable {G X : Type*} [SMul G X] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {f : (Fin k → ℝ) → G}
  (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)

include hg hμ in
/-- For each sufficiently large measurable target, there is a measurable set of positive
measure whose points admit simultaneous visits in pairs. The change of
parameters must map the radius-`r` ball into the ball of radius `R` and satisfy the
inverse Lipschitz bound. The parameter can avoid any prescribed null set. -/
theorem exists_pos_measure_set_simultaneous_visits
    (L : ℝ≥0) {r R : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ A,
        ∀ θ : (Fin k → ℝ) → Fin k → ℝ,
        MapsTo θ (closedBall 0 r) (closedBall 0 R) →
        (∀ u ∈ closedBall (0 : Fin k → ℝ) r, ∀ w ∈ closedBall (0 : Fin k → ℝ) r,
          ‖u - w‖ ≤ L * ‖θ u - θ w‖) →
        ∀ p : (Fin k → ℝ) → Prop, (∀ᵐ u ∂volume, p u) →
        ∃ u ∈ closedBall (0 : Fin k → ℝ) r,
          p u ∧ f u • x ∈ Q ∧ f (θ u) • y ∈ Q := by
  let D := closedBall (0 : Fin k → ℝ) r
  let K := closedBall (0 : Fin k → ℝ) (max r R)
  have hD : 0 < volume D := measure_closedBall_pos _ _ hr
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : (1 + (L : ℝ≥0∞) ^ k) ≠ ⊤ := by finiteness
  obtain ⟨δ, hδ, hsmall⟩ := ENNReal.exists_pos_mul_lt hne hD.ne'
  obtain ⟨ε, hε, hscale⟩ := ENNReal.exists_pos_mul_lt (a := volume K)
    hK.measure_lt_top.ne hδ.ne'
  refine ⟨ε, hε, fun Q hq hq' ↦ ?_⟩
  let E (x : X) := {z ∈ K | f z • x ∉ Q}
  let A := {x | volume (E x) < δ}
  have hm : Measurable fun x ↦ volume (E x) :=
    measurable_measure_prodMk_right
      ((hK.measurableSet.preimage measurable_fst).inter (hq.compl.preimage hg))
  have hA : μ A ≠ 0 := by
    intro hz
    have he : ∀ᵐ x ∂μ, δ ≤ volume (E x) :=
      (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ h ↦ le_of_not_gt h
    have h := lintegral_mono_ae he
    rw [lintegral_const, measure_univ, mul_one] at h
    have he' : (∫⁻ x, volume (E x) ∂μ) = μ Qᶜ * volume K :=
      lintegral_measure_smul_mem volume (hg hq.compl) hμ hq.compl hK.measurableSet
    exact hscale.not_ge (h.trans (he'.le.trans (mul_le_mul_left hq'.le _)))
  refine ⟨A, measurableSet_lt hm measurable_const, hA, ?_⟩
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
  have hlt : δ + (L : ℝ≥0∞) ^ k * δ < volume D := by
    simpa only [mul_comm δ, add_mul, one_mul] using hsmall
  apply hlt.not_ge
  calc
    volume D ≤ volume (E x ∪ (D ∩ θ ⁻¹' E y)) := measure_mono_ae hs
    _ ≤ volume (E x) + volume (D ∩ θ ⁻¹' E y) := measure_union_le _ _
    _ ≤ δ + (L : ℝ≥0∞) ^ k * volume (E y) := add_le_add ha hl
    _ ≤ δ + (L : ℝ≥0∞) ^ k * δ := add_le_add le_rfl (mul_le_mul_right ha' _)

end MeasureTheory
