/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Preimages of sets of left cosets under `g ↦ g⁻¹ K`

For a subgroup `K` of a group `G`, the map `g ↦ g⁻¹ K` from `G` to `G ⧸ K` has the right cosets
`K g` as its fibres (`QuotientGroup.mk_inv_eq_mk_inv_iff`), so it identifies the right cosets of `K`
with the points of `G ⧸ K`. This file describes the preimage `Subgroup.invCosetPreimage K Z` of a
subset `Z` of `G ⧸ K` under this map; its elements are the `x` with `x⁻¹ K ∈ Z`
(`Subgroup.mem_invCosetPreimage`). The preimage of the base point is `K`
(`Subgroup.mem_invCosetPreimage_singleton_one_iff`). Every preimage is stable under left
multiplication by `K` (`Subgroup.mul_mem_invCosetPreimage_left_iff`), and under right multiplication
by a subgroup `Q` if `Z` is stable under `Q` (`Subgroup.mul_mem_invCosetPreimage_right_iff`).

These preimages are the domains of functions `f` on `G` with `f (k g) = σ(k) f(g)`, for a
representation `σ` of `K`, regarded as sections over `Z`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The preimage of a subset `Z` of `G ⧸ K` under the map `g ↦ g⁻¹ K`, whose fibres are the cosets
`K g`. -/
def invCosetPreimage (K : Subgroup G) (Z : Set (G ⧸ K)) : Set G :=
  (fun g : G ↦ ((g⁻¹ : G) : G ⧸ K)) ⁻¹' Z

/-- An element `x` of `G` lies in the preimage of `Z` exactly when the coset `x⁻¹ K` lies in `Z`. -/
@[simp]
theorem mem_invCosetPreimage {K : Subgroup G} {Z : Set (G ⧸ K)} {x : G} :
    x ∈ K.invCosetPreimage Z ↔ ((x⁻¹ : G) : G ⧸ K) ∈ Z :=
  (Iff.rfl)

/-- `Subgroup.invCosetPreimage` as a preimage, for lemmas about preimages under a map. -/
theorem invCosetPreimage_def (K : Subgroup G) (Z : Set (G ⧸ K)) :
    K.invCosetPreimage Z = (fun g : G ↦ ((g⁻¹ : G) : G ⧸ K)) ⁻¹' Z :=
  (rfl)

-- Not a `simp` lemma: `simp` already proves it from `Subgroup.mem_invCosetPreimage` and
-- `QuotientGroup.mk_eq_one_iff`.
/-- The preimage of the base point of `G ⧸ K` under `g ↦ g⁻¹ K` is `K`. -/
theorem mem_invCosetPreimage_singleton_one_iff {K : Subgroup G} {x : G} :
    x ∈ K.invCosetPreimage {((1 : G) : G ⧸ K)} ↔ x ∈ K := by
  simp

/-- The preimage of a subset of `G ⧸ K` is stable under left multiplication by `K`. -/
theorem mul_mem_invCosetPreimage_left_iff (K : Subgroup G) (k : K) {x : G} {Z : Set (G ⧸ K)} :
    (k * x : G) ∈ K.invCosetPreimage Z ↔ x ∈ K.invCosetPreimage Z := by
  have h : (((k * x : G)⁻¹ : G) : G ⧸ K) = ((x⁻¹ : G) : G ⧸ K) := by simp
  rw [mem_invCosetPreimage, mem_invCosetPreimage, h]

/-- The preimage of a `Q`-stable subset of `G ⧸ K` is stable under right multiplication by `Q`. -/
theorem mul_mem_invCosetPreimage_right_iff {K Q : Subgroup G} (Z : SubMulAction Q (G ⧸ K)) {x : G}
    {q : Q} :
    x * q ∈ K.invCosetPreimage (Z : Set (G ⧸ K)) ↔ x ∈ K.invCosetPreimage (Z : Set (G ⧸ K)) := by
  have h : (((x * q)⁻¹ : G) : G ⧸ K) = q⁻¹ • ((x⁻¹ : G) : G ⧸ K) := by
    rw [mul_inv_rev, Subgroup.smul_def, Subgroup.coe_inv, MulAction.Quotient.smul_coe, smul_eq_mul]
  rw [mem_invCosetPreimage, mem_invCosetPreimage, h]
  exact Z.smul_mem_iff' q⁻¹

end Subgroup

namespace QuotientGroup

/-- The left cosets of `x⁻¹` and `y⁻¹` agree exactly when the right cosets `K x` and `K y` do. -/
@[to_additive /-- The left cosets of `-x` and `-y` agree exactly when the right cosets `K + x` and
`K + y` do. -/]
theorem mk_inv_eq_mk_inv_iff {G : Type*} [Group G] {K : Subgroup G} {x y : G} :
    ((x⁻¹ : G) : G ⧸ K) = ((y⁻¹ : G) : G ⧸ K) ↔ x * y⁻¹ ∈ K := by
  rw [QuotientGroup.eq, inv_inv]

end QuotientGroup
