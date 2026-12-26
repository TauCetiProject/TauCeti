/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Measurability of reduction modulo a period

In an Archimedean ordered additive group with its order topology, the reduction `toIcoMod hp a` of
a point modulo a period `p > 0` into the interval `[a, a + p)` is continuous away from the
countably many points `a + k • p`, so it is Borel measurable (`TauCeti.measurable_toIcoMod`).
The same holds for the reduction `toIocMod hp a` into `(a, a + p]` (`TauCeti.measurable_toIocMod`).
-/

public section

namespace TauCeti

/-- Reduction modulo `p` into `[a, a + p)` is measurable. -/
@[fun_prop]
theorem measurable_toIcoMod {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    [Archimedean α] [TopologicalSpace α] [OrderTopology α] [MeasurableSpace α] [BorelSpace α]
    {p : α} (hp : 0 < p) (a : α) : Measurable (toIcoMod hp a) := by
  refine measurable_of_countable_not_continuousAt
    ((Set.countable_range fun k : ℤ ↦ a + k • p).mono fun x hx ↦ ?_)
  have h : x ≡ a [PMOD p] := by_contra fun h ↦ hx (continuousAt_toIcoMod hp a h)
  obtain ⟨k, hk⟩ := AddCommGroup.modEq_iff_eq_add_zsmul.1 h.symm
  exact ⟨k, hk.symm⟩

/-- Reduction modulo `p` into `(a, a + p]` is measurable. -/
@[fun_prop]
theorem measurable_toIocMod {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    [Archimedean α] [TopologicalSpace α] [OrderTopology α] [MeasurableSpace α] [BorelSpace α]
    {p : α} (hp : 0 < p) (a : α) : Measurable (toIocMod hp a) := by
  refine measurable_of_countable_not_continuousAt
    ((Set.countable_range fun k : ℤ ↦ a + k • p).mono fun x hx ↦ ?_)
  have h : x ≡ a [PMOD p] := by_contra fun h ↦ hx (continuousAt_toIocMod hp a h)
  obtain ⟨k, hk⟩ := AddCommGroup.modEq_iff_eq_add_zsmul.1 h.symm
  exact ⟨k, hk.symm⟩

end TauCeti
