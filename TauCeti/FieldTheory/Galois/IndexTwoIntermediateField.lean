/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic

/-!
# Intermediate fields of relative degree two

An intermediate field over which a Galois extension has degree two is the fixed field of a
single nontrivial automorphism.

## Main results

* `IntermediateField.exists_algEquiv_ne_one_forall_mem_iff`: the elements of such an intermediate
  field are exactly those fixed by one nontrivial automorphism.
-/

public section

namespace IntermediateField

/-- If `K / E` is Galois and `K / F` has degree two for an intermediate field `F`, then the
elements of `F` are exactly the elements fixed by a single nontrivial automorphism of `K / E`. -/
theorem exists_algEquiv_ne_one_forall_mem_iff {E K : Type*} [Field E] [Field K] [Algebra E K]
    [IsGalois E K] [FiniteDimensional E K] (F : IntermediateField E K)
    (hF : Module.finrank F K = 2) :
    ∃ σ : K ≃ₐ[E] K, σ ≠ 1 ∧ ∀ x, x ∈ F ↔ σ x = x := by
  have hcard : Nat.card F.fixingSubgroup = 2 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, hF]
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : F.fixingSubgroup)).1 hcard
  refine ⟨y, fun h ↦ hy (Subtype.ext h), fun x ↦ ⟨?_, ?_⟩⟩
  · intro hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 y.property x hx
  · intro hx
    rw [← IsGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
    intro f hf
    by_cases h1 : (⟨f, hf⟩ : F.fixingSubgroup) = 1
    · have : f = 1 := congrArg Subtype.val h1
      simp [this]
    · have hfy : f = y := congrArg Subtype.val (huniq ⟨f, hf⟩ h1)
      rw [hfy, hx]

end IntermediateField
