/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
-- Non-public: `TauCeti.smul_quotientGroup_mk_eq_self_iff` is used only inside a proof.
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Pulling back a coset through a group homomorphism

A nonempty pullback of a left coset is a left coset of the pulled-back subgroup. We give the
formula using a point of the pullback, as needed when restricting integrals to cosets.
A coset stabilizer can likewise be written as the preimage of a left coset under right
multiplication, which lets one use the topology of the left coset to study the stabilizer.
For a group identified with a product `G₁ × G₂` via `e : G₁ × G₂ ≃* G`,
`MulEquiv.sndCosetStabilizer` defines the stabilizer in a subgroup `Γ ≤ G` of a left coset `x K` in
the second factor.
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

namespace MulEquiv

/-- The stabilizer in `Γ ≤ G` of the left coset `x K` in the second factor of `e : G₁ × G₂ ≃* G`:
the stabilizer of `x K` for the action of `Γ` on `G₂ ⧸ K` through the second component of `e⁻¹`. -/
def sndCosetStabilizer {G₁ G₂ G : Type*} [Group G₁] [Group G₂] [Group G] (e : G₁ × G₂ ≃* G)
    (Γ : Subgroup G) (K : Subgroup G₂) (x : G₂) : Subgroup Γ :=
  letI : MulAction Γ (G₂ ⧸ K) := MulAction.compHom (G₂ ⧸ K)
    ((MonoidHom.snd G₁ G₂).comp (e.symm.toMonoidHom.comp Γ.subtype))
  MulAction.stabilizer Γ (x : G₂ ⧸ K)

/-- Membership in `sndCosetStabilizer`: `γ` stabilizes `x K` iff `x⁻¹ (e⁻¹ γ)₂ x ∈ K`. -/
@[simp] theorem mem_sndCosetStabilizer_iff {G₁ G₂ G : Type*} [Group G₁] [Group G₂] [Group G]
    (e : G₁ × G₂ ≃* G) (Γ : Subgroup G) (K : Subgroup G₂) (x : G₂) (γ : Γ) :
    γ ∈ e.sndCosetStabilizer Γ K x ↔ x⁻¹ * (e.symm γ).2 * x ∈ K :=
  -- `γ` acts on `G₂ ⧸ K` as `(e.symm γ).2`, by definition of the action in `sndCosetStabilizer`.
  TauCeti.smul_quotientGroup_mk_eq_self_iff K (e.symm γ).2 x

end MulEquiv
