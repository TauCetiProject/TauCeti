/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.GroupAction
public import TauCeti.Geometry.Lie.Subgroup.SpaceStabilizer

/-!
# The largest invariant subspace inside a given subspace

A vector belongs to this subspace if and only if each of its
conjugates by a member of the group belongs to the given subspace.
-/

@[expose] public section

open Set

namespace Subgroup

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E] {P : Subgroup Eˣ}
  {D M : Submodule R E} {g : Eˣ}

section

/-- The largest subspace of `M` invariant under conjugation by `P`. -/
def invariantCore (P : Subgroup Eˣ) (M : Submodule R E) : Submodule R E :=
  letI := DistribMulAction.compHom E ((Units.conjLinear R).comp P.subtype)
  letI : SMulCommClass P R E := ⟨fun p ↦ map_smul (Units.conjLinear R p.val)⟩
  M.invariantCore P

/-- Membership in the invariant core is the conjunction of all conjugation tests. -/
theorem mem_invariantCore {x : E} :
    x ∈ invariantCore P M ↔ ∀ p ∈ P, Units.conjLinear R p x ∈ M := by
  let := DistribMulAction.compHom E ((Units.conjLinear R).comp P.subtype)
  let : SMulCommClass P R E := ⟨fun p ↦ map_smul (Units.conjLinear R p.val)⟩
  change x ∈ M.invariantCore P ↔ _
  rw [Submodule.mem_invariantCore]
  exact ⟨fun h p hp ↦ h ⟨p, hp⟩, fun h p ↦ h p p.property⟩

/-- The invariant core lies in the original submodule. -/
theorem invariantCore_le (P : Subgroup Eˣ) (M : Submodule R E) :
    invariantCore P M ≤ M := by
  let := DistribMulAction.compHom E ((Units.conjLinear R).comp P.subtype)
  let : SMulCommClass P R E := ⟨fun p ↦ map_smul (Units.conjLinear R p.val)⟩
  exact M.invariantCore_le P

/-- Every member of `P` preserves the core. -/
theorem le_spaceStabilizer_core (P : Subgroup Eˣ) (M : Submodule R E) :
    P ≤ spaceStabilizer (invariantCore P M) := by
  let := DistribMulAction.compHom E ((Units.conjLinear R).comp P.subtype)
  let : SMulCommClass P R E := ⟨fun p ↦ map_smul (Units.conjLinear R p.val)⟩
  have h (p : P) (x) (hx : x ∈ M.invariantCore P) := Submodule.smul_mem_invariantCore p hx
  exact fun p hp ↦ ⟨h ⟨p, hp⟩, h ⟨_, P.inv_mem hp⟩⟩

end

/-- A normalizer of `P` that preserves `M` preserves its invariant core. -/
theorem mem_spaceStabilizer_core (hn : g ∈ Subgroup.normalizer (P : Set Eˣ))
    (hg : g ∈ spaceStabilizer M) : g ∈ spaceStabilizer (invariantCore P M) := by
  have h (a) (ha : a ∈ Subgroup.normalizer (P : Set Eˣ)) (hm : a ∈ spaceStabilizer M)
      (x) (hx : x ∈ invariantCore P M) : Units.conjLinear R a x ∈ invariantCore P M := by
    refine mem_invariantCore.mpr fun p hp ↦ ?_
    have ht := hm.1 _ (mem_invariantCore.mp hx _ ((Subgroup.mem_normalizer_iff''.mp ha p).mp hp))
    rw [← mul_apply_eq_comp, ← map_mul] at ht ⊢
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using ht
  exact ⟨h g hn hg, h _ (inv_mem hn) (inv_mem hg)⟩

/-- An element that preserves each summand preserves their sum. -/
theorem mem_spaceStabilizer_sup (hd : g ∈ spaceStabilizer D) (hm : g ∈ spaceStabilizer M) :
    g ∈ spaceStabilizer (D ⊔ M) := by
  have h (a) (ha : a ∈ spaceStabilizer D) (hb : a ∈ spaceStabilizer M) (x)
      (hx : x ∈ D ⊔ M) : Units.conjLinear R a x ∈ D ⊔ M := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, ha.1 y hy, _, hb.1 z hz, rfl⟩
  exact ⟨h g hd hm, h _ (inv_mem hd) (inv_mem hm)⟩

end Subgroup
