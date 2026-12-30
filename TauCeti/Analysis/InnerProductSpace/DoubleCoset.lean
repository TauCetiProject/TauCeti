/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# Double cosets of a stabilizer and inner products

Let a group `G` act by isometries commuting with the scalars on a real or complex inner product
space, whose norm may be a seminorm, and let `K_η` be the stabilizer of a vector `η`. The number
`⟪η, g η⟫` depends only on the double coset `K_η g K_η`. If moreover `K_η` acts transitively on the
vectors with a given norm and a given inner product with `η`, then `⟪η, g η⟫` determines the double
coset.

## Main results

* `TauCeti.exists_mul_mul_eq_iff_inner_of_forall_exists_smul_eq`: under this transitivity
  hypothesis, `h ∈ K_η g K_η` exactly when `⟪η, g η⟫ = ⟪η, h η⟫`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- **Double cosets of a stabilizer.** Let `G` act by isometries commuting with the scalars
on a real or complex inner product space, whose norm may be a seminorm, and suppose that any two
vectors `x`, `y` with `⟪η, x⟫ = ⟪η, y⟫` and `‖x‖ = ‖y‖` are related by an element of the stabilizer
`K_η` of `η`. Then `h` lies in the double coset `K_η g K_η` exactly when `⟪η, g η⟫ = ⟪η, h η⟫`. -/
theorem exists_mul_mul_eq_iff_inner_of_forall_exists_smul_eq {𝕜 V G : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Group G] [MulAction G V]
    [SMulCommClass G 𝕜 V] [IsIsometricSMul G V] {η : V}
    (hη : ∀ x y : V, ⟪η, x⟫_𝕜 = ⟪η, y⟫_𝕜 → ‖x‖ = ‖y‖ → ∃ k ∈ MulAction.stabilizer G η, k • x = y)
    (g h : G) :
    (∃ k₁ ∈ MulAction.stabilizer G η, ∃ k₂ ∈ MulAction.stabilizer G η, h = k₁ * g * k₂) ↔
      ⟪η, g • η⟫_𝕜 = ⟪η, h • η⟫_𝕜 := by
  -- `h ∈ K_η g K_η` exactly when `h η` and `g η` lie in one `K_η`-orbit
  have hdc := orbitRel_smul_iff_mem_doubleCoset_stabilizer (MulAction.stabilizer G η) η h g
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset,
    SetLike.mem_coe] at hdc
  rw [← hdc]
  constructor
  · rintro ⟨⟨k, hk⟩, hkg⟩
    rw [Subgroup.mk_smul] at hkg
    rw [← hkg, ← inner_smul_smul_of_isIsometricSMul (𝕜 := 𝕜) k η,
      MulAction.mem_stabilizer_iff.mp hk]
  · intro hinner
    obtain ⟨k, hk, hkg⟩ := hη _ _ hinner
      (by simp only [norm_eq_sqrt_re_inner (𝕜 := 𝕜), inner_smul_smul_of_isIsometricSMul])
    exact ⟨⟨k, hk⟩, by rwa [Subgroup.mk_smul]⟩

end TauCeti
