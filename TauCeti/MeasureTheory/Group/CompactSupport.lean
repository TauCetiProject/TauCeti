/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Continuous functions for invariant measures infinite on some compact set

A continuous function with nonzero Bochner integral has a nonempty open superlevel set
of finite measure. Finitely many translates cover any compact set. The measurable space
need not be the Borel space. Here the superlevel set is null-measurable by integrability,
and left invariance gives the required identities for its translates.
-/

public section

open MeasureTheory

namespace MeasureTheory

/-- An invariant measure infinite on a compact set gives every continuous function
zero totalized integral. A nonzero integral would force finiteness on compact sets. -/
@[to_additive
/-- A continuous function has zero totalized integral against an additive left-invariant
measure that is infinite on some compact set. -/]
theorem integral_eq_zero_of_not_isFiniteMeasureOnCompacts_of_isMulLeftInvariant
    {G F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} [μ.IsMulLeftInvariant]
    (hμ : ¬IsFiniteMeasureOnCompacts μ) {f : G → F} (hf : Continuous f) :
    (∫ x, f x ∂μ) = 0 := by
  by_contra h
  have hi := Integrable.of_integral_ne_zero h
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero h
  have hp := half_pos (norm_pos_iff.2 hx)
  let U := {y | ‖f x‖ / 2 < ‖f y‖}
  have ho : IsOpen U := isOpen_lt continuous_const hf.norm
  have hxU : x ∈ U := half_lt_self (norm_pos_iff.2 hx)
  have hfin : μ U < ⊤ := hi.measure_norm_gt_lt_top hp
  have hu : NullMeasurableSet U μ :=
    hi.aestronglyMeasurable.norm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  refine hμ ⟨fun K hK ↦ ?_⟩
  obtain ⟨s, hs⟩ := compact_covered_by_mul_left_translates hK
    (show (interior U).Nonempty from ho.interior_eq.symm ▸ (show U.Nonempty from ⟨x, hxU⟩))
  refine (measure_mono hs).trans_lt (measure_biUnion_lt_top s.finite_toSet fun y _ ↦ ?_)
  have he := map_mul_left_eq_self μ y
  have hm : AEMeasurable (y * ·) μ := by
    by_contra hn
    have hne : μ ≠ 0 := fun h0 ↦ h (by simp [h0])
    -- For a non-a.e.-measurable map the default pushforward of a nonzero measure
    -- is a Dirac mass, contradicting infinitude on a compact set.
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hn hne] at he
    exact hμ (he ▸ inferInstance)
  rwa [Measure.measure_preimage_of_map_eq_self he hm hu]

end MeasureTheory
