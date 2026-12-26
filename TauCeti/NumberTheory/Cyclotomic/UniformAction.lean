/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Topology.Algebra.UniformMulAction

/-!
# Cyclotomic characters on completions and their integer rings

Crystalline periods use the action on the integers of a completed algebraic closure,
whereas the Galois character is computed on the algebraic closure itself. The two
comparisons below pass through the character of the completed field. A subring integrally
closed in the ambient domain contains all its roots of unity. Completion
preserves the character when the original domain already has all the required roots.
-/

public section

open UniformSpace

variable {p : ℕ} [Fact p.Prime] {G A : Type*} [Group G] [CommRing A] [IsDomain A]
  [MulSemiringAction G A]

/-- Restricting an action to a stable subring integrally closed in the ambient domain
preserves its cyclotomic character. -/
@[simp]
theorem Subring.cyclotomicCharacter_eq (S : Subring A) [IsIntegrallyClosedIn S A]
    [IsInvariantSubring G S] (g : G) :
    cyclotomicCharacter S p (MulSemiringAction.toRingEquiv G S g) =
      cyclotomicCharacter A p (MulSemiringAction.toRingEquiv G A g) := by
  refine (TauCeti.cyclotomicCharacter_eq_of_injective p (f := S.subtype)
    Subtype.val_injective (fun _ t _ ↦ (map_smul (IsInvariantSubring.subtypeHom G S) g t).symm)
    fun h i ↦ ?_).symm
  obtain ⟨ζ, hζ⟩ := h i
  have hmem : ζ ∈ S := Subring.mem_of_pow_mem_of_isIntegrallyClosedIn
    (pow_pos (Fact.out : p.Prime).pos i) (by rw [hζ.pow_eq_one]; exact S.one_mem)
  exact ⟨⟨ζ, hmem⟩, hζ.of_map_of_injective (f := S.subtype) Subtype.val_injective⟩

/-- Extending a uniformly continuous action to the completion preserves its cyclotomic
character if the domain already contains primitive roots at every level. -/
@[simp]
theorem UniformSpace.Completion.cyclotomicCharacter_eq [UniformSpace A] [T0Space A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [UniformContinuousConstSMul G A]
    [IsDomain (Completion A)] [∀ i, HasEnoughRootsOfUnity A (p ^ i)] (g : G) :
    cyclotomicCharacter (Completion A) p (MulSemiringAction.toRingEquiv G (Completion A) g) =
      cyclotomicCharacter A p (MulSemiringAction.toRingEquiv G A g) :=
  TauCeti.cyclotomicCharacter_eq_of_injective p (f := Completion.coeRingHom)
    (Completion.coe_injective _) (fun _ t _ ↦ (Completion.coe_smul g t).symm)
    (fun _ _ ↦ HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _)
