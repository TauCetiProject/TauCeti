/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Measurability of path variation

The total variation on a countable set of a family of strongly measurable functions is measurable
(`TauCeti.measurable_eVariationOn_of_countable`). For paths that are right-continuous on a set `s`
of a second-countable order, the variation on `s` is the variation on a countable subset of `s`,
which does not depend on the path, so it is measurable too
(`TauCeti.measurable_eVariationOn_of_isRightContinuousOn`).

Only the values at the times of `s` need to be measurable. This makes the variation of an adapted
process up to a time known at that time. The variation may be infinite, so the event that a path has
bounded variation is measurable. The values lie in an arbitrary pseudo-emetric space: strong
measurability replaces separability.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Ω α E : Type*} [MeasurableSpace Ω] [LinearOrder α] [PseudoEMetricSpace E]
  {X : α → Ω → E} {s : Set α}

/-- The variation of a random path on a countable set is measurable when the values of the path at
the points of that set are strongly measurable. -/
theorem measurable_eVariationOn_of_countable (hs : s.Countable)
    (hX : ∀ t ∈ s, StronglyMeasurable (X t)) :
    Measurable fun ω ↦ eVariationOn (X · ω) s := by
  have : Countable s := hs.to_subtype
  -- Only the first `n + 1` points of a subdivision matter, which leaves countably many of them.
  have heq (f : α → E) : eVariationOn f s = ⨆ (n : ℕ) (v : {v : Fin (n + 1) → s // Monotone v}),
      ∑ i : Fin n, edist (f (v.val i.succ)) (f (v.val i.castSucc)) := by
    refine le_antisymm (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_) (iSup₂_le fun n ⟨v, hv⟩ ↦ ?_)
    · refine le_iSup₂_of_le n ⟨fun i ↦ ⟨u i, hus i⟩, fun i j hij ↦ hu hij⟩ ?_
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ edist (f (u (i + 1))) (f (u i))) n).ge
    · let u (i : ℕ) : α := v (Fin.ofNat (n + 1) (min i n))
      have hu : Monotone u := fun i j hij ↦ hv <| by
        simp only [Fin.le_def, Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
        exact min_le_min_right n hij
      have hsum := eVariationOn.sum_le (f := f) (n := n) hu fun i ↦ (v _).property
      rw [← Fin.sum_univ_eq_sum_range fun i ↦ edist (f (u (i + 1))) (f (u i))] at hsum
      refine (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_).trans hsum
      have hsucc : Fin.ofNat (n + 1) (min (i + 1) n) = i.succ := by
        ext
        simp only [Fin.val_ofNat, Fin.val_succ]
        rw [Nat.mod_eq_of_lt (by lia), min_eq_left (by lia)]
      have hcast : Fin.ofNat (n + 1) (min i n) = i.castSucc := by
        ext
        simp only [Fin.val_ofNat, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by lia), min_eq_left (by lia)]
      simp only [u, hsucc, hcast]
  simp only [heq]
  exact .iSup fun n ↦ .iSup fun v ↦ Finset.measurable_sum _ fun i _ ↦
    ((hX _ (v.val i.succ).property).edist (hX _ (v.val i.castSucc).property)).measurable

/-- The variation on `s` of a random path that is right-continuous on `s` is measurable when the
values of the path at the points of `s` are strongly measurable. -/
theorem measurable_eVariationOn_of_isRightContinuousOn [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] (hX : ∀ t ∈ s, StronglyMeasurable (X t))
    (hc : ∀ ω, IsRightContinuousOn (X · ω) s) :
    Measurable fun ω ↦ eVariationOn (X · ω) s := by
  obtain ⟨d, hds, hdc, hd⟩ := IsRightContinuousOn.exists_countable_eVariationOn_eq (M := E) s
  simpa only [hd _ (hc _)] using
    measurable_eVariationOn_of_countable hdc fun t ht ↦ hX t (hds ht)

end TauCeti
