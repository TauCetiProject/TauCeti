/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Frontier

/-!
# Trapping near the limit of a stable orbit

Suppose a real flow has a continuous strict Lyapunov function. Near a point `x`, forward
orbits in the closure of its stable set stay in any prescribed neighbourhood whose frontier
is compact and contains no rest point. Indeed, on the part of the frontier in that closure
the Lyapunov function is strictly larger than its value at `x`, uniformly by compactness.
The backward statement applies to the unstable set.

This lets one recognize a global stable set near an isolated rest point by a local condition
on the whole forward orbit, even when the ambient space is noncompact.
-/

public section

open Filter Set Topology

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ} {x : X} {K : Set X}

/-- A strict Lyapunov function is strictly larger than its limiting level on the closure
of the stable set away from rest points. -/
theorem lt_of_mem_closure_stableSet (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y)
    {y : X} (hy : y ∈ closure (φ.stableSet x)) (hne : ¬ ∀ t, φ t y = y) :
    f x < f y := by
  have hm : ∃ t > 0, φ t y ≠ y := by
    by_contra! h
    exact hne (apply_eq_self_of_forall_pos h)
  obtain ⟨t, ht, hty⟩ := hm
  have hy' := (φ.isInvariant_stableSet x t).closure (φ.continuous_toFun t) hy
  exact (le_of_mem_closure_stableSet_of_antitone hf
    (fun z _ ↦ antitone_apply_of_lt hlt z) hy').trans_lt (hlt y t ht hty)

/-- Reversing time and negating a strict Lyapunov function preserves strict decrease
along nonconstant orbits. -/
theorem lt_reverse_neg {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {g : X → β} (hlt : ∀ y t, 0 < t → φ t y ≠ y → g (φ t y) < g y)
    (y : X) (t : ℝ) (ht : 0 < t) (hne : φ.reverse t y ≠ y) :
    (-g) (φ.reverse t y) < (-g) y := by
  rw [Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff, reverse_apply]
  simpa only [map_apply_map_neg] using hlt (φ (-t) y) t ht (by
    rw [map_apply_map_neg]
    exact Ne.symm hne)

/-- A strict Lyapunov function is strictly smaller than its limiting level on the closure
of the unstable set away from rest points. -/
theorem lt_of_mem_closure_unstableSet (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y)
    {y : X} (hy : y ∈ closure (φ.unstableSet x)) (hne : ¬ ∀ t, φ t y = y) :
    f y < f x := by
  rw [← stableSet_reverse] at hy
  exact neg_lt_neg_iff.mp (lt_of_mem_closure_stableSet (f := -f) hf.neg
    (lt_reverse_neg hlt) hy fun hfix ↦ hne fun t ↦ by
      simpa only [reverse_apply, neg_neg] using hfix (-t))

/-- Near `x`, forward orbits in the closure of its stable set cannot leave a neighbourhood
with compact frontier free of rest points, provided the flow has a strict Lyapunov function. -/
theorem eventually_mapsTo_Ici_of_mem_closure_stableSet (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y)
    (hx : K ∈ 𝓝 x) (hK : IsCompact (frontier K))
    (hrest : ∀ y ∈ frontier K, ¬ ∀ t, φ t y = y) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (φ.stableSet x) → MapsTo (fun t ↦ φ t y) (Ici 0) K := by
  have hgap : ∀ᶠ y in 𝓝 x, ∀ z ∈ frontier K ∩ closure (φ.stableSet x), f y < f z := by
    refine (hK.inter_right isClosed_closure).eventually_forall_of_forall_eventually ?_
    intro z hz
    exact (hf.comp continuous_fst).continuousAt.eventually_lt
      (hf.comp continuous_snd).continuousAt (lt_of_mem_closure_stableSet hf hlt hz.2 (hrest z hz.1))
  filter_upwards [hx, hgap] with y hy hfy
  intro hy'
  rw [mapsTo_iff_image_subset]
  have hc : Continuous (fun t ↦ φ t y) := φ.continuous continuous_id continuous_const
  refine (isPreconnected_Ici.image _ hc.continuousOn).subset_of_disjoint_frontier
    (disjoint_left.2 ?_) ⟨y, ⟨0, self_mem_Ici, φ.map_zero_apply y⟩, hy⟩
  rintro _ ⟨t, ht, rfl⟩ hfront
  have hmem := (φ.isInvariant_stableSet x t).closure (φ.continuous_toFun t) hy'
  have hle := antitone_apply_of_lt hlt y (mem_Ici.mp ht)
  exact (hfy _ ⟨hfront, hmem⟩).not_ge (by simpa only [map_zero_apply] using hle)

/-- Near `x`, backward orbits in the closure of the unstable set stay inside a neighbourhood
with compact frontier free of rest points. -/
theorem eventually_mapsTo_Iic_of_mem_closure_unstableSet (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y)
    (hx : K ∈ 𝓝 x) (hK : IsCompact (frontier K))
    (hrest : ∀ y ∈ frontier K, ¬ ∀ t, φ t y = y) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (φ.unstableSet x) → MapsTo (fun t ↦ φ t y) (Iic 0) K := by
  have h := eventually_mapsTo_Ici_of_mem_closure_stableSet (f := -f) hf.neg
    (lt_reverse_neg hlt) hx hK
    (fun z hz hfix ↦ hrest z hz fun t ↦ by simpa only [reverse_apply, neg_neg] using hfix (-t))
  rw [stableSet_reverse] at h
  filter_upwards [h] with y hy
  intro hy' t ht
  simpa only [reverse_apply, neg_neg] using hy hy' (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))

end Flow
