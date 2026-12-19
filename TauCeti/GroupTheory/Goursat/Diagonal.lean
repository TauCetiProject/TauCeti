/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Group

/-!
# Pairs of group elements whose quotient lies in a normal subgroup

Let `G` be a group and let `N` be a normal subgroup of `G`.
The pairs `(a, b)` in `G × G` with `a⁻¹ * b ∈ N` are the pairs with equal
images in `G ⧸ N`. They form the equalizer `MonoidHom.eqLocus` of the two
quotient maps `G × G → G ⧸ N`, which is a subgroup of `G × G`.
This file shows that this subgroup is the product of the diagonal subgroup
`{(c, c)}` and the subgroup `N × {1}`.
It also shows that the diagonal meets `N × {1}` only in the identity element.

## Main results

* `TauCeti.Subgroup.coe_pairSubgroup`: the equalizer is the set of products
  `(c, c) * (n, 1)` with `n ∈ N`.
* `TauCeti.Subgroup.diagonal_inter_eq_singleton_one`: the diagonal meets
  `N × {1}` only in `1`.
-/

public section

namespace TauCeti.Subgroup

variable {G : Type*} [Group G]

/-- For a normal subgroup `N`, the equalizer of the two quotient maps `G × G → G ⧸ N`
consists of the pairs `(a, b)` with `a⁻¹ * b ∈ N`. These pairs are exactly the products
`(c, c) * (n, 1)` with `n ∈ N`.
The left factor is the diagonal.
The right factor is `N × {1}`. -/
theorem coe_pairSubgroup (N : Subgroup G) [N.Normal] :
    ((((QuotientGroup.mk' N).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' N).comp (MonoidHom.snd G G)) : Subgroup (G × G)) : Set (G × G)) =
      {p | ∃ c : G, ∃ n ∈ N, p = (c, c) * (n, 1)} := by
  ext ⟨a, b⟩
  -- The equalizer membership is equality of the images in `G ⧸ N`, which is `QuotientGroup.eq`.
  have hmem : ((a, b) : G × G) ∈
      ((QuotientGroup.mk' N).comp (MonoidHom.fst G G)).eqLocus
        ((QuotientGroup.mk' N).comp (MonoidHom.snd G G)) ↔ a⁻¹ * b ∈ N :=
    QuotientGroup.eq (s := N)
  rw [SetLike.mem_coe, hmem]
  change a⁻¹ * b ∈ N ↔ ∃ c : G, ∃ n ∈ N, ((a, b) : G × G) = (c, c) * (n, 1)
  constructor
  · intro h
    refine ⟨b, b⁻¹ * a, ?_, ?_⟩
    · have hinv : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by
        rw [mul_inv_rev, inv_inv]
      rw [hinv]
      exact N.inv_mem h
    · exact Prod.ext (by simp) (by simp)
  · rintro ⟨c, n, hn, hp⟩
    have ha : a = c * n := by simpa using congrArg Prod.fst hp
    have hb : b = c := by simpa using congrArg Prod.snd hp
    have hcancel : a⁻¹ * b = n⁻¹ := by
      rw [ha, hb]
      simp [mul_inv_rev]
    rw [hcancel]
    exact N.inv_mem hn

/-- The diagonal subgroup `{(c, c)}` meets `N × {1}` only in the identity element. -/
theorem diagonal_inter_eq_singleton_one (N : Subgroup G) :
    {p : G × G | ∃ c : G, p = (c, c)} ∩ {p : G × G | p.1 ∈ N ∧ p.2 = 1} = {1} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨c, hc⟩, -, hb⟩
    have h1 : a = c := congrArg Prod.fst hc
    have h2 : b = c := congrArg Prod.snd hc
    have hb' : b = 1 := hb
    have hc1 : c = 1 := h2.symm.trans hb'
    rw [Set.mem_singleton_iff]
    exact Prod.ext (h1.trans hc1) hb'
  · intro h
    rw [Set.mem_singleton_iff] at h
    have ha : a = 1 := congrArg Prod.fst h
    have hb : b = 1 := congrArg Prod.snd h
    refine Set.mem_inter ⟨1, ?_⟩ ⟨?_, hb⟩
    · rw [ha, hb]
    · rw [ha]
      exact N.one_mem

end TauCeti.Subgroup
