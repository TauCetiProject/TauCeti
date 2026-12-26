/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Recurrence inside a prescribed measurable set

At a point where the orbit map is open, returns to neighborhoods of the point
lift to elements of the monoid near its identity. The conservative map need not
come from the action. For a transitive action with finite invariant volume,
recurrence forces a continuous nonnegative real character that is trivial
on stabilizers to be trivial on the group.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory.Conservative

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] {ν : Measure Y} {T : Y → Y}

/-- For almost every `y ∈ Q` with an open orbit map, each neighborhood `V` of the identity
gives infinitely many returns to `Q` of the form `g • y` with `g ∈ V`. -/
theorem ae_frequently_smul_return (G : Type*) [Monoid G] [TopologicalSpace G]
    [MulAction G Y]
    (hT : Conservative T ν) {Q : Set Y} (hQ : NullMeasurableSet Q ν) :
    ∀ᵐ y ∂ν, y ∈ Q → IsOpenMap (fun g : G ↦ g • y) → ∀ V ∈ 𝓝 (1 : G),
      ∃ᶠ n in atTop, T^[n] y ∈ Q ∧ ∃ g ∈ V, g • y = T^[n] y := by
  filter_upwards [hT.ae_frequently_mem_inter hQ] with y hy hyQ ho V hV
  have hm := ho.image_mem_nhds hV
  rw [one_smul] at hm
  exact hy hyQ _ hm

end MeasureTheory.Conservative

open scoped NNReal

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G]
  [TopologicalSpace X] [T2Space X] [BaireSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]
  (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] [SMulInvariantMeasure G X μ]

include μ in
/-- For a transitive action with a finite nonzero invariant measure, a continuous
character into `ℝ≥0` that is trivial on one stabilizer is trivial on the group. -/
theorem monoidHom_apply_eq_one_of_eq_one_on_stabilizer (χ : G →* ℝ≥0) (hc : Continuous χ)
    (x : X) (hker : ∀ h ∈ MulAction.stabilizer G x, χ h = 1) (g : G) : χ g = 1 := by
  have hall (y : X) (h : G) (hy : h • y = y) : χ h = 1 := by
    obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq G x y
    have hc := hker (c⁻¹ * h * c) (by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hy, inv_smul_smul])
    rwa [map_mul, map_mul, mul_comm (χ c⁻¹), mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, mul_one] at hc
  have hle (a : G) : χ a ≤ 1 := by
    by_contra! ha
    have hv : {b : G | χ b < χ a} ∈ 𝓝 (1 : G) :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa)
    obtain ⟨y, hy⟩ := ((measurePreserving_smul a μ).conservative.ae_frequently_smul_return
      G MeasurableSet.univ.nullMeasurableSet).exists
    have hr := hy (mem_univ y) (isOpenMap_smul_of_sigmaCompact y) _ hv
    obtain ⟨n, ⟨_, b, hb, he⟩, hn⟩ := (hr.and_eventually
      (eventually_gt_atTop 0)).exists
    rw [smul_iterate] at he
    have hstab : χ (b⁻¹ * a ^ n) = 1 := hall y _ (by
      rw [mul_smul, ← show b • y = a ^ n • y from he, inv_smul_smul])
    have heq : χ a ^ n = χ b := by
      rw [← map_pow, ← mul_inv_cancel_left b (a ^ n), map_mul, hstab, mul_one]
    exact (show χ b < χ a from hb).not_ge (heq ▸ le_self_pow₀ ha.le hn.ne')
  apply le_antisymm (hle g)
  calc
    1 = χ g * χ g⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ χ g := mul_le_of_le_one_right zero_le (hle g⁻¹)

end MeasureTheory
