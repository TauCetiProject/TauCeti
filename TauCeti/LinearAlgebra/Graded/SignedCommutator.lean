/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Signed commutators of homogeneous linear maps

For endomorphisms of degrees `k` and `j`, both compositions have degree `k + j`.
Their signed commutator `d ∘ₗ s - c • (s ∘ₗ d)` therefore has the same degree for
either sign `c : ℤˣ`. The submodules need not form a direct sum.
-/

public section

namespace LinearMap

/-- Evaluation of the commutator with sign `c`. -/
theorem sub_smul_comp_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u v : Module.End R M) (c : ℤˣ) (x : M) :
    (u ∘ₗ v - c • (v ∘ₗ u)) x = u (v x) - c • v (u x) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]

/-- The signed commutator has degree the sum of the shifts. -/
theorem IsHomogeneous.comp_sub_smul_comp {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommSemigroup ι] {𝒜 : ι → Submodule R M} {d s : Module.End R M}
    {k j : ι} (hd : IsHomogeneous d 𝒜 𝒜 k) (hs : IsHomogeneous s 𝒜 𝒜 j) (c : ℤˣ) :
    IsHomogeneous (d ∘ₗ s - c • (s ∘ₗ d)) 𝒜 𝒜 (k + j) := by
  refine IsHomogeneous.sub ?_ ?_
  · rw [add_comm k j]
    exact hd.comp hs
  · refine isHomogeneous_def.2 ?_
    intro p x hx
    rw [LinearMap.smul_apply, Units.smul_def]
    apply Submodule.smul_of_tower_mem
    exact (hs.comp hd).map_mem hx

end LinearMap
