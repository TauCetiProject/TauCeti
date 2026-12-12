/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Pulling back a coset through a group homomorphism

A nonempty pullback of a left coset is a left coset of the pulled-back subgroup. We give the
formula using a point of the pullback, as needed when restricting integrals to cosets.
A coset stabilizer can likewise be written as the preimage of a left coset under right
multiplication, which lets one use the topology of the left coset to study the stabilizer.
-/

public section

open scoped Pointwise

namespace MonoidHom

/-- If `a * φ g ∈ K`, the set of `x` with `a * φ x ∈ K` is the left coset of `K.comap φ`
represented by `g`. Neither `K` nor `K.comap φ` needs to be normal. -/
theorem setOf_mul_mem_subgroup_eq_smul_comap {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (K : Subgroup H) {a : H} {g : G} (hg : a * φ g ∈ K) :
    {x | a * φ x ∈ K} = g • (K.comap φ : Set G) := by
  ext x
  rw [mem_leftCoset_iff]
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv]
  constructor
  · intro hx
    simpa [mul_assoc] using K.mul_mem (K.inv_mem hg) hx
  · intro hx
    simpa [mul_assoc] using K.mul_mem hg hx

end MonoidHom

/-- The elements of `H` fixing `g J` are exactly those whose right translates by `g` lie in
`g J`. -/
theorem Subgroup.stabilizer_quotient_mk_eq_preimage {G : Type*} [Group G]
    (J H : Subgroup G) (g : G) :
    (MulAction.stabilizer H (g : G ⧸ J) : Set H) =
      (fun h : H ↦ (h : G) * g) ⁻¹' (g • (J : Set G)) := by
  rw [← QuotientGroup.eq_class_eq_leftCoset J g]
  ext h
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    MulAction.Quotient.smul_coe, smul_eq_mul, Set.mem_preimage, Set.mem_ofPred_eq]
