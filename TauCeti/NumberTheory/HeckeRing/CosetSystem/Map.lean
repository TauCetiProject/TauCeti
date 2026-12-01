/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Transport of double coset representatives

A group homomorphism with kernel contained in `K` sends a system of left coset representatives
of `HgK` to a system for the double coset of the image subgroups. This lets one sum over the
local representatives before or after embedding a local group into an adelic group.
-/

public section

open DoubleCoset

/-- A homomorphism whose kernel lies in `K` sends a coset system for `HgK` to one for its image. -/
theorem Subgroup.IsCosetSystem.map {G G' ι : Type*} [Group G] [Group G']
    {H K : Subgroup G} {g : G} {r : ι → G} (hr : H.IsCosetSystem K g r)
    (f : G →* G') (hf : f.ker ≤ K) :
    (H.map f).IsCosetSystem (K.map f) (f g) (f ∘ r) := by
  obtain ⟨hinj, hcov⟩ := Subgroup.isCosetSystem_iff_injective_and_range_eq.mp hr
  refine Subgroup.isCosetSystem_iff_injective_and_range_eq.mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · apply hinj (QuotientGroup.eq.mpr ?_)
    have h := QuotientGroup.eq.mp hij
    rw [Function.comp_apply, Function.comp_apply, ← map_inv, ← map_mul,
      ← Subgroup.mem_comap, Subgroup.comap_map_eq_self hf] at h
    exact h
  · have himage : f '' doubleCoset g H K = doubleCoset (f g) (H.map f) (K.map f) := by
      simpa only [Subgroup.coe_map] using image_doubleCoset f g (H : Set G) (K : Set G)
    rw [← himage, Set.image_image]
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨r i, hr.mem_doubleCoset i, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hcov.ge ⟨x, hx, rfl⟩
      refine ⟨i, QuotientGroup.eq.mpr ?_⟩
      simpa only [Function.comp_apply, ← map_inv, ← map_mul] using
        Subgroup.mem_map_of_mem f (QuotientGroup.eq.mp hi)
