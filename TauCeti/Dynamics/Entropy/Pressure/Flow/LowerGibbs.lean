/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
public import TauCeti.Dynamics.TopologicalEntropy.Flow
public import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Dynamics.Entropy.Pressure.Perturbation

/-!
# The lower Gibbs property for flows

Let `ϕ` be a continuous flow on a compact metric space `X` and let `F` be a continuous potential of
finite pressure `P`. The Bowen ball `B_t(x, ε)` consists of the points `y` with
`dist (ϕ s y) (ϕ s x) < ε` for all `0 ≤ s ≤ t`. A flow-invariant probability `μ` has the *lower
Gibbs property* at scale `ε` with constant `K ≥ 1` when
`K⁻¹ ≤ μ (B_t(x, ε)) * exp (t * P - ∫ s in 0..t, F (ϕ s x))` for every `x` and every `t ≥ 0`.

Only the lower bound is asked. It passes to larger scales with the same constant, while an upper
bound does not: when `ε` exceeds the diameter, the Bowen ball is the whole space.

## Main definitions

* `Flow.HasLowerGibbsProperty`: the lower Gibbs property at a scale, with a constant.

## Main results

* `Flow.HasLowerGibbsProperty.of_forall_le`: it is enough to check large times.
* `Flow.HasLowerGibbsProperty.mono_scale`: the property passes to larger scales.
* `Flow.HasLowerGibbsProperty.intervalIntegral_sub_le_log`: the orbit integrals exceed `t * P` by
  at most `log K`.
* `Flow.HasLowerGibbsProperty.isOpenPosMeasure`: a measure with the property at arbitrarily small
  scales gives positive mass to every nonempty open set.
* `Flow.hasLowerGibbsProperty_add_const_iff`: a constant added to the potential changes nothing.
* `Flow.HasLowerGibbsProperty.add_coboundary`: adding a flow coboundary, whose orbit integrals are
  the increments of a continuous function `ψ`, multiplies the constant by `exp (2 * ‖ψ‖)`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Theorem 3.3.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms
  with non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, Lemma 4.16.
-/

public section

open Dynamics MeasureTheory Set TauCeti
open scoped Topology

namespace Flow

/-- The pressure of a continuous potential for a flow on a nonempty compact space is not `⊥`. -/
theorem flowTopologicalPressure_ne_bot {X : Type*} [UniformSpace X] [CompactSpace X] [Nonempty X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) : flowTopologicalPressure ϕ F ≠ ⊥ := by
  rw [flowTopologicalPressure_def]
  exact topologicalPressure_ne_bot_of_nonempty (ϕ 1)
    ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **lower Gibbs property** of a probability `μ` for a continuous flow `ϕ` and a continuous
potential `F` of finite pressure `P`, at scale `ε` and with constant `K ≥ 1`: `μ` is invariant under
the flow, and the Bowen ball of every point `x` over every time `t ≥ 0` satisfies
`K⁻¹ ≤ μ (B_t(x, ε)) * exp (t * P - ∫ s in 0..t, F (ϕ s x))`. -/
structure HasLowerGibbsProperty (ϕ : Flow ℝ X) (F : C(X, ℝ)) (μ : ProbabilityMeasure X)
    (ε K : ℝ) : Prop where
  /-- The measure is invariant under the flow. -/
  mem_flowInvariantProbabilities : μ ∈ flowInvariantProbabilities ϕ
  /-- The pressure of the potential is finite. It is never `⊥` on a nonempty compact space. -/
  pressure_ne_top : flowTopologicalPressure ϕ F ≠ ⊤
  /-- The constant is at least `1`. -/
  one_le : 1 ≤ K
  /-- The lower bound on the mass of Bowen balls. -/
  inv_le : ∀ x t, 0 ≤ t →
    K⁻¹ ≤ (μ : Measure X).real
        (SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x) *
      Real.exp (t * (flowTopologicalPressure ϕ F).toReal - ∫ s in (0 : ℝ)..t, F (ϕ s x))

section Ball

variable {ϕ : Flow ℝ X} {x y : X} {ε ε' t t' : ℝ}

omit [MeasurableSpace X] in
/-- Membership in the Bowen ball of a flow: the orbits stay `ε`-close up to time `t`. -/
theorem mem_ball_flowBowenEntourage_dist_lt :
    y ∈ SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x ↔
      ∀ s ∈ Icc 0 t, dist (ϕ s y) (ϕ s x) < ε := by
  simp

omit [MeasurableSpace X] in
/-- Bowen balls of a flow shrink as the time grows and grow with the scale. -/
theorem ball_flowBowenEntourage_dist_lt_subset (hε : ε ≤ ε') (ht : t' ≤ t) :
    SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x ⊆
      SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε'} t') x :=
  fun _ hy ↦ mem_ball_flowBowenEntourage_dist_lt.2 fun s hs ↦
    (mem_ball_flowBowenEntourage_dist_lt.1 hy s ⟨hs.1, hs.2.trans ht⟩).trans_le hε

omit [MeasurableSpace X] in
/-- At time `0` the Bowen ball of a flow is the metric ball. -/
theorem ball_flowBowenEntourage_dist_lt_zero :
    SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} 0) x = Metric.ball x ε := by
  ext y
  simp

end Ball

namespace HasLowerGibbsProperty

variable {ϕ : Flow ℝ X} {F G : C(X, ℝ)} {μ : ProbabilityMeasure X} {ε ε' K K' : ℝ}

/-- The constant of the lower Gibbs property is positive. -/
theorem pos (h : HasLowerGibbsProperty ϕ F μ ε K) : 0 < K :=
  one_pos.trans_le h.one_le

/-- The lower Gibbs property persists when the constant grows. -/
theorem mono_const (h : HasLowerGibbsProperty ϕ F μ ε K) (hK : K ≤ K') :
    HasLowerGibbsProperty ϕ F μ ε K' where
  mem_flowInvariantProbabilities := h.mem_flowInvariantProbabilities
  pressure_ne_top := h.pressure_ne_top
  one_le := h.one_le.trans hK
  inv_le x t ht := (inv_anti₀ h.pos hK).trans (h.inv_le x t ht)

/-- The lower Gibbs property passes to larger scales with the same constant. -/
theorem mono_scale (h : HasLowerGibbsProperty ϕ F μ ε K) (hε : ε ≤ ε') :
    HasLowerGibbsProperty ϕ F μ ε' K where
  mem_flowInvariantProbabilities := h.mem_flowInvariantProbabilities
  pressure_ne_top := h.pressure_ne_top
  one_le := h.one_le
  inv_le x t ht := (h.inv_le x t ht).trans <| by
    gcongr ?_ * Real.exp _
    exact measureReal_mono (ball_flowBowenEntourage_dist_lt_subset hε le_rfl)

/-- The lower Gibbs property at arbitrarily small scales gives it at every scale. -/
theorem exists_of_forall_exists_lt
    (h : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty ϕ F μ ε K) (hε : 0 < ε) :
    ∃ K, HasLowerGibbsProperty ϕ F μ ε K := by
  obtain ⟨ε', hε', K, hK⟩ := h ε hε
  exact ⟨K, mono_scale hK hε'.le⟩

/-- Every Bowen ball at the scale of the lower Gibbs property has positive mass. -/
theorem measureReal_ball_pos (h : HasLowerGibbsProperty ϕ F μ ε K) (x : X) {t : ℝ}
    (ht : 0 ≤ t) :
    0 < (μ : Measure X).real
      (SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x) :=
  pos_of_mul_pos_left ((inv_pos.2 h.pos).trans_le (h.inv_le x t ht)) (Real.exp_pos _).le

/-- The scale of the lower Gibbs property is positive. -/
theorem scale_pos (h : HasLowerGibbsProperty ϕ F μ ε K) : 0 < ε := by
  obtain ⟨x⟩ := (μ : Measure X).nonempty_of_neZero
  have hx := h.measureReal_ball_pos x le_rfl
  rw [ball_flowBowenEntourage_dist_lt_zero] at hx
  by_contra hε
  simp [Metric.ball_eq_empty.2 (not_lt.1 hε)] at hx

/-- Under the lower Gibbs property with constant `K`, the integral of the potential over every
orbit piece of length `t` is at most `t * P + log K`, with `P` the pressure. -/
theorem intervalIntegral_sub_le_log (h : HasLowerGibbsProperty ϕ F μ ε K) (x : X) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, F (ϕ s x)) - t * (flowTopologicalPressure ϕ F).toReal ≤ Real.log K := by
  have h₁ : K⁻¹ ≤
      Real.exp (t * (flowTopologicalPressure ϕ F).toReal - ∫ s in (0 : ℝ)..t, F (ϕ s x)) :=
    (h.inv_le x t ht).trans (mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one)
  have h₂ := (Real.log_le_iff_le_exp (inv_pos.2 h.pos)).2 h₁
  rw [Real.log_inv] at h₂
  linarith

/-- A measure with the lower Gibbs property at arbitrarily small scales gives positive mass to
every nonempty open set. -/
theorem isOpenPosMeasure (h : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty ϕ F μ ε K) :
    (μ : Measure X).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨K, hK⟩ := exists_of_forall_exists_lt h hδ
    have hpos := hK.measureReal_ball_pos x le_rfl
    rw [ball_flowBowenEntourage_dist_lt_zero] at hpos
    exact ((ENNReal.toReal_pos_iff.1 hpos).1.trans_le (measure_mono hball)).ne'

section Compact

variable [CompactSpace X]

/-- **Large times suffice.** If the lower Gibbs bound with constant `K` holds for all times
`t ≥ T₀`, the lower Gibbs property holds with constant `K * exp (T₀ * (|P| + ‖F‖))`, where `P` is
the pressure. -/
theorem of_forall_le {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hμ : μ ∈ flowInvariantProbabilities ϕ)
    (hP : flowTopologicalPressure ϕ F ≠ ⊤) (hK : 1 ≤ K)
    (h : ∀ x t, T₀ ≤ t → K⁻¹ ≤ (μ : Measure X).real
        (SetRel.ball (flowBowenEntourage ϕ {p | dist p.1 p.2 < ε} t) x) *
      Real.exp (t * (flowTopologicalPressure ϕ F).toReal - ∫ s in (0 : ℝ)..t, F (ϕ s x))) :
    HasLowerGibbsProperty ϕ F μ ε
      (K * Real.exp (T₀ * (|(flowTopologicalPressure ϕ F).toReal| + ‖F‖))) where
  mem_flowInvariantProbabilities := hμ
  pressure_ne_top := hP
  one_le := one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity))
  inv_le x t ht := by
    set P := (flowTopologicalPressure ϕ F).toReal
    have hK₀ : 0 < K := one_pos.trans_le hK
    have hC : 0 ≤ T₀ * (|P| + ‖F‖) := by positivity
    rcases le_total T₀ t with htT | htT
    · refine le_trans (inv_anti₀ hK₀ ?_) (h x t htT)
      exact le_mul_of_one_le_right hK₀.le (Real.one_le_exp hC)
    · -- Compare time `t` with time `T₀`: the ball grows and the exponent changes boundedly.
      have hsplit : (∫ s in (0 : ℝ)..T₀, F (ϕ s x)) =
          (∫ s in (0 : ℝ)..t, F (ϕ s x)) + ∫ s in t..T₀, F (ϕ s x) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_comp_flow ϕ F x _ _) (intervalIntegrable_comp_flow ϕ F x _ _)).symm
      have htail : |∫ s in t..T₀, F (ϕ s x)| ≤ ‖F‖ * (T₀ - t) := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T₀)
          fun s _ ↦ F.norm_coe_le_norm (ϕ s x)
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htT)] at this
      have hexp : T₀ * P - (∫ s in (0 : ℝ)..T₀, F (ϕ s x)) ≤
          (t * P - ∫ s in (0 : ℝ)..t, F (ϕ s x)) + T₀ * (|P| + ‖F‖) := by
        have h₁ : (T₀ - t) * P ≤ (T₀ - t) * |P| :=
          mul_le_mul_of_nonneg_left (le_abs_self P) (sub_nonneg.2 htT)
        have h₂ : 0 ≤ t * (|P| + ‖F‖) := by positivity
        rw [hsplit]
        linarith [(abs_le.1 htail).1]
      rw [mul_inv, ← Real.exp_neg, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv,
        ← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add]
      refine (h x T₀ le_rfl).trans ?_
      gcongr ?_ * Real.exp ?_
      exact measureReal_mono (ball_flowBowenEntourage_dist_lt_subset le_rfl htT)

end Compact

end HasLowerGibbsProperty

variable {ϕ : Flow ℝ X} {F G : C(X, ℝ)} {μ : ProbabilityMeasure X} {ε K : ℝ}

section Compact

variable [CompactSpace X]

/-- Adding a constant to the potential preserves the lower Gibbs property, with the same
constant. -/
theorem HasLowerGibbsProperty.add_const (h : HasLowerGibbsProperty ϕ F μ ε K) (c : ℝ) :
    HasLowerGibbsProperty ϕ (F + ContinuousMap.const X c) μ ε K where
  mem_flowInvariantProbabilities := h.mem_flowInvariantProbabilities
  pressure_ne_top := by
    rw [flowTopologicalPressure_add_const]
    exact EReal.add_ne_top h.pressure_ne_top (EReal.coe_ne_top c)
  one_le := h.one_le
  inv_le x t ht := by
    have : Nonempty X := ⟨x⟩
    have hint : (∫ s in (0 : ℝ)..t, (F + ContinuousMap.const X c) (ϕ s x)) =
        (∫ s in (0 : ℝ)..t, F (ϕ s x)) + t * c := by
      simp only [add_apply, ContinuousMap.const_apply]
      rw [intervalIntegral.integral_add (intervalIntegrable_comp_flow ϕ F x _ _)
        intervalIntegrable_const]
      simp
    rw [flowTopologicalPressure_add_const, EReal.toReal_add h.pressure_ne_top
      (flowTopologicalPressure_ne_bot ϕ F) (EReal.coe_ne_top c) (EReal.coe_ne_bot c),
      EReal.toReal_coe, hint, mul_add, add_sub_add_right_eq_sub]
    exact h.inv_le x t ht

/-- A probability has the lower Gibbs property for `F + c` if and only if it has it for `F`, with
the same scale and constant. -/
theorem hasLowerGibbsProperty_add_const_iff (c : ℝ) :
    HasLowerGibbsProperty ϕ (F + ContinuousMap.const X c) μ ε K ↔
      HasLowerGibbsProperty ϕ F μ ε K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_const c⟩
  have hF : F + ContinuousMap.const X c + ContinuousMap.const X (-c) = F := by ext; simp
  exact hF ▸ h.add_const (-c)

omit [MeasurableSpace X] in
/-- A flow coboundary does not change the pressure: at time `1` it adds a coboundary of the
time-`1` map to the potential. -/
private theorem pressure_add_coboundary {ψ : C(X, ℝ)}
    (hψ : ∀ (t : ℝ) (x : X), ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    flowTopologicalPressure ϕ (F + G) = flowTopologicalPressure ϕ F := by
  have h₁ : flowTimeOnePotential ϕ (F + G) = flowTimeOnePotential ϕ F + (ψ ∘ ϕ 1 - ψ) := by
    funext x
    simp only [flowTimeOnePotential_def, Pi.add_apply, Pi.sub_apply, Function.comp_apply, hψ 1 x]
    exact intervalIntegral.integral_add (intervalIntegrable_comp_flow ϕ F x _ _)
      (intervalIntegrable_comp_flow ϕ G x _ _)
  rw [flowTopologicalPressure_def, h₁, topologicalPressure_add_coboundary_continuousMap,
    ← flowTopologicalPressure_def]

/-- Let `G` be a flow coboundary, whose orbit integrals are the increments of a continuous function
`ψ`; for instance, `G` is the derivative of `ψ` along the flow
(`Flow.sub_eq_intervalIntegral_of_hasDerivAt`). The lower Gibbs property for `F` gives it for
`F + G`, with the constant multiplied by `exp (2 * ‖ψ‖)`. -/
theorem HasLowerGibbsProperty.add_coboundary (h : HasLowerGibbsProperty ϕ F μ ε K) {ψ : C(X, ℝ)}
    (hψ : ∀ (t : ℝ) (x : X), ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    HasLowerGibbsProperty ϕ (F + G) μ ε (K * Real.exp (2 * ‖ψ‖)) where
  mem_flowInvariantProbabilities := h.mem_flowInvariantProbabilities
  pressure_ne_top := by
    rw [pressure_add_coboundary hψ]
    exact h.pressure_ne_top
  one_le := one_le_mul_of_one_le_of_one_le h.one_le (Real.one_le_exp (by positivity))
  inv_le x t ht := by
    have hint : (∫ s in (0 : ℝ)..t, (F + G) (ϕ s x)) =
        (∫ s in (0 : ℝ)..t, F (ϕ s x)) + (ψ (ϕ t x) - ψ x) := by
      rw [hψ]
      exact intervalIntegral.integral_add (intervalIntegrable_comp_flow ϕ F x _ _)
        (intervalIntegrable_comp_flow ϕ G x _ _)
    rw [pressure_add_coboundary hψ, hint, mul_inv, ← Real.exp_neg,
      ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_assoc,
      ← Real.exp_add]
    refine (h.inv_le x t ht).trans ?_
    gcongr
    have h₁ := (abs_le.1 (ψ.norm_coe_le_norm (ϕ t x))).2
    have h₂ := (abs_le.1 (ψ.norm_coe_le_norm x)).1
    linarith

/-- If `G` is a flow coboundary, then a probability has the lower Gibbs property at scale `ε` for
`F + G`, with some constant, if and only if it has it for `F`. -/
theorem exists_hasLowerGibbsProperty_add_coboundary_iff {ψ : C(X, ℝ)}
    (hψ : ∀ (t : ℝ) (x : X), ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    (∃ K, HasLowerGibbsProperty ϕ (F + G) μ ε K) ↔ ∃ K, HasLowerGibbsProperty ϕ F μ ε K := by
  refine ⟨fun ⟨K, h⟩ ↦ ⟨K * Real.exp (2 * ‖-ψ‖), ?_⟩, fun ⟨K, h⟩ ↦ ⟨_, h.add_coboundary hψ⟩⟩
  have hF : F + G + -G = F := add_neg_cancel_right F G
  refine hF ▸ h.add_coboundary (ψ := -ψ) (G := -G) fun t x ↦ ?_
  simp only [neg_apply, intervalIntegral.integral_neg, ← hψ t x]
  ring

end Compact

end Flow
