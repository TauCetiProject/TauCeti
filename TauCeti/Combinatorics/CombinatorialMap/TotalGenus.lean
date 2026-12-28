/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Component

/-!
# Total genus of a combinatorial map

Deleting an edge can split a component or remove it altogether. To compare genera across
such operations, count one Euler contribution of two per component. The resulting
`totalGenus` is the sum of the genera of the connected components, including the empty
sum for a map without darts.
-/

public section

namespace TauCeti.CombinatorialMap

variable {D : Type*} [Finite D] (M : CombinatorialMap D)

/-- The total genus of a finite map with `c` components and Euler characteristic `χ`
is `c - χ / 2`. -/
noncomputable def totalGenus : ℕ :=
  ((Nat.card M.ConnectedComponent : ℤ) - M.eulerChar / 2).toNat

/-- Euler's formula for a possibly disconnected map. -/
theorem two_mul_totalGenus :
    2 * (M.totalGenus : ℤ) = 2 * Nat.card M.ConnectedComponent - M.eulerChar := by
  obtain ⟨k, hk⟩ := M.even_eulerChar
  have := M.eulerChar_le_two_mul_card_connectedComponent
  unfold totalGenus
  omega

/-- On a connected map the total genus agrees with the genus. -/
theorem IsConnected.totalGenus_eq_genus {M : CombinatorialMap D} (hM : M.IsConnected) :
    M.totalGenus = M.genus := by
  have h := M.two_mul_totalGenus
  rw [M.isConnected_iff_card_connectedComponent_eq_one.mp hM] at h
  have := hM.two_sub_two_mul_genus
  omega

/-- Total genus is additive over the connected components of a map. -/
theorem totalGenus_eq_sum_genus_component [Fintype M.ConnectedComponent] :
    M.totalGenus = ∑ c, (M.component c).genus := by
  have h := M.two_mul_totalGenus
  rw [M.eulerChar_eq_sum_component] at h
  simp only [← fun c ↦ (M.isConnected_component c).two_sub_two_mul_genus,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, Nat.card_eq_fintype_card] at h
  omega

/-- Total genus vanishes exactly when every component is planar. -/
theorem totalGenus_eq_zero_iff :
    M.totalGenus = 0 ↔ ∀ c, (M.component c).IsPlanar := by
  rw [← M.eulerChar_eq_two_mul_card_connectedComponent_iff]
  have := M.two_mul_totalGenus
  omega

end TauCeti.CombinatorialMap
