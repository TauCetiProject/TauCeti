/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Cylinders and measurability of maps into Baire space

A criterion for measurability of a map `t : X → ℕ → ℕ` into Baire space, phrased through the
cylinders `PiNat.cylinder w n` of sequences agreeing with `w` below `n`, and the fact that the
cylinders around a point shrink to that point.

## Main results

* `PiNat.iInter_cylinder`: the cylinders around `x` intersect to `{x}`.
* `PiNat.measurable_of_measurableSet_inter_preimage_cylinder`: a map `t : X → ℕ → ℕ` that is
  constant off a set `A` is measurable if `A ∩ t ⁻¹' cylinder w n` is measurable for every `w` and
  `n`.
-/

public section

open Set

namespace PiNat

/-- The cylinders around a point of a sequence space shrink to that point. -/
theorem iInter_cylinder {E : ℕ → Type*} (x : ∀ n, E n) : ⋂ n, cylinder x n = {x} := by
  ext y
  simp only [mem_iInter, mem_cylinder_iff, mem_singleton_iff]
  exact ⟨fun h ↦ funext fun i ↦ h (i + 1) i i.lt_succ_self, fun h _ _ _ ↦ h ▸ rfl⟩

/-- A map `t : X → ℕ → ℕ` into Baire space is measurable if it is constant off a set `A` and the
points of `A` whose image lies in any given cylinder form a measurable set. -/
theorem measurable_of_measurableSet_inter_preimage_cylinder {X : Type*} [MeasurableSpace X]
    {A : Set X} {t : X → ℕ → ℕ} {c : ℕ → ℕ} (hcyl : ∀ w n, MeasurableSet (A ∩ t ⁻¹' cylinder w n))
    (htc : ∀ x ∉ A, t x = c) : Measurable t := by
  -- The cylinder of length `0` is everything, so `A` itself is measurable.
  have hA : MeasurableSet A := by simpa [cylinder_zero] using hcyl 0 0
  -- Each coordinate's level sets are countable unions of such sets, together with a part of `Aᶜ`.
  refine measurable_pi_iff.2 fun k => measurable_to_countable' fun m => ?_
  have heq : (fun x => t x k) ⁻¹' {m} =
      (⋃ v : Fin k → ℕ,
        A ∩ t ⁻¹' cylinder (fun i => if h : i < k then v ⟨i, h⟩ else m) (k + 1)) ∪
      (Aᶜ ∩ {_x | c k = m}) := by
    ext x
    by_cases hx : x ∈ A
    · simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff, hx,
        true_and, mem_compl_iff, not_true_eq_false, false_and, or_false, mem_cylinder_iff]
      refine ⟨fun h => ⟨fun i => t x i, fun i hi => ?_⟩,
        fun ⟨v, hv⟩ => by simpa using hv k k.lt_succ_self⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · simp [hi]
      · simp [h]
    · simp [hx, htc x hx, eq_comm]
  rw [heq]
  exact (MeasurableSet.iUnion fun v => hcyl _ _).union
    (hA.compl.inter (MeasurableSet.const _))

end PiNat
