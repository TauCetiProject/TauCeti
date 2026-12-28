/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
import TauCeti.Dynamics.Ergodic.Action.Koopman
import TauCeti.Topology.UniformSpace.ArithmeticProgression

/-!
# Mixing of a real flow and of its time maps

Let `ℝ` act on a probability space `(X, μ)`, measurably in both variables and preserving `μ`. The
flow is mixing when the correlations `μ(A ∩ (t +ᵥ ·)⁻¹' B)` tend to `μ(A) μ(B)` as `|t| → ∞`, that
is, along `cocompact ℝ`. By invariance of `μ` the correlation of `(A, B)` at time `-t` is that of
`(B, A)` at time `t`, so it is equivalent to let `t → ∞` only
(`TauCeti.addMixingAlong_real_cocompact_iff_atTop`).

For `t ≠ 0` the flow is mixing exactly when the single map `x ↦ t +ᵥ x` is
(`TauCeti.addMixingAlong_real_cocompact_iff_isMixingOfOrder_one`). In particular mixing of one
time map with nonzero time, such as the time-`1` map, gives mixing of every time-`t` map with
`t ≠ 0`. The analogous statement for
ergodicity fails: the translation flow on `ℝ / ℤ` is ergodic, and its time-`1` map is the identity.
Here the correlations are uniformly continuous in time, so their limit is determined by the values
along the progressions `n t + r`, and these are correlations of the time-`t` map between `A` and
`(r +ᵥ ·)⁻¹' B`.

## Main results

* `TauCeti.addMixingAlong_real_cocompact_iff_atTop`: mixing as `|t| → ∞` and as `t → ∞` agree.
* `TauCeti.addMixingAlong_real_cocompact_iff_isMixingOfOrder_one`: a flow is mixing if and only if
  its time-`t` map is strongly mixing, for any `t ≠ 0`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] {μ : Measure X}
  [VAddInvariantMeasure ℝ X μ]

/-- **One-sided and two-sided mixing agree.** A flow is mixing along `cocompact ℝ`, that is, as
`|t| → ∞`, if and only if it is mixing as `t → ∞`. -/
theorem addMixingAlong_real_cocompact_iff_atTop :
    AddMixingAlong ℝ X μ (cocompact ℝ) ↔ AddMixingAlong ℝ X μ atTop := by
  rw [cocompact_eq_atBot_atTop, addMixingAlong_sup_iff, ← map_neg_atTop,
    Filter.map_neg, addMixingAlong_neg_iff, and_self]

variable [MeasurableVAdd₂ ℝ X] [IsProbabilityMeasure μ]

/-- A flow that is mixing along the positive multiples of one time `t > 0` is mixing. -/
private theorem addMixingAlong_atTop_of_map_nsmul {t : ℝ} (ht : 0 < t)
    (h : AddMixingAlong ℝ X μ (map (fun n : ℕ ↦ n • t) atTop)) : AddMixingAlong ℝ X μ atTop := by
  refine addMixingAlong_iff.2 fun A B hA hB ↦ ?_
  have hcont : UniformContinuous fun s : ℝ ↦ μ.real (A ∩ (s +ᵥ ·) ⁻¹' B) := by
    simpa only [inter_comm A] using
      uniformContinuous_measureReal_preimage_vadd_inter μ hB (measure_ne_top μ B) A
  refine hcont.tendsto_atTop_of_forall_tendsto_nat_mul_add ht fun r _ ↦ ?_
  -- The correlation of `(A, B)` at time `n t + r` is that of `(A, (r +ᵥ ·)⁻¹' B)` at time `n t`.
  have hr := h.tendsto hA (measurable_const_vadd r hB)
  rw [(measurePreserving_vadd r μ).measureReal_preimage hB.nullMeasurableSet] at hr
  refine (tendsto_map'_iff.1 hr).congr fun n ↦ ?_
  simp only [Function.comp_apply, preimage_preimage, ← add_vadd, nsmul_eq_mul, add_comm r]

/-- **Mixing of a flow and of its time maps.** For `t ≠ 0`, a measurable flow preserving a
probability measure is mixing if and only if its time-`t` map is strongly mixing. In particular
this holds for the time-`1` map, and strong mixing of one time-`t` map with `t ≠ 0` implies that of
all of them. -/
theorem addMixingAlong_real_cocompact_iff_isMixingOfOrder_one {t : ℝ} (ht : t ≠ 0) :
    AddMixingAlong ℝ X μ (cocompact ℝ) ↔ IsMixingOfOrder (t +ᵥ · : X → X) μ 1 := by
  rw [isMixingOfOrder_one_vadd_iff]
  refine ⟨fun h ↦ h.mono ?_, fun h ↦ addMixingAlong_real_cocompact_iff_atTop.2 ?_⟩
  · rw [cocompact_eq_atBot_atTop]
    rcases ht.lt_or_gt with ht | ht
    · exact (tendsto_id.atTop_nsmul_neg_const ht).trans le_sup_left
    · exact (tendsto_id.atTop_nsmul_const ht).trans le_sup_right
  · rcases ht.lt_or_gt with ht | ht
    · refine addMixingAlong_atTop_of_map_nsmul (neg_pos.2 ht) ?_
      rw [← addMixingAlong_neg_iff, ← Filter.map_neg, map_map]
      simpa [Function.comp_def] using h
    · exact addMixingAlong_atTop_of_map_nsmul ht h

end TauCeti
