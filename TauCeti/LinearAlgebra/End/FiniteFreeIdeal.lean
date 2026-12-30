/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.LinearAlgebra.Contraction
import TauCeti.RingTheory.Idempotents.Corner.Retract

/-!
# Endomorphisms factoring through finite free modules

The ideal used to define a contraction algebra is the image of the dual tensor map.
When the base ring is a summand, its projection idempotent generates this ideal.
-/

public section

open TensorProduct

namespace Module.End

variable (R M : Type*) [CommSemiring R] [AddCommGroup M] [Module R M]

/-- The two-sided ideal of endomorphisms factoring through some finite free module. -/
def finiteFreeIdeal : TwoSidedIdeal (End R M) := by
  refine TwoSidedIdeal.mk' (LinearMap.range (dualTensorHom R M M) : Set (End R M))
    (Submodule.zero_mem _) (Submodule.add_mem _) ?_ ?_ ?_
  · intro f hf
    obtain ⟨n, u, v, rfl⟩ := mem_range_dualTensorHom_iff.mp hf
    exact mem_range_dualTensorHom_iff.mpr ⟨n, u, -v, rfl⟩
  · intro f g hg
    obtain ⟨n, u, v, rfl⟩ := mem_range_dualTensorHom_iff.mp hg
    exact mem_range_dualTensorHom_iff.mpr ⟨n, u, f ∘ₗ v, rfl⟩
  · intro f g hf
    obtain ⟨n, u, v, rfl⟩ := mem_range_dualTensorHom_iff.mp hf
    exact mem_range_dualTensorHom_iff.mpr ⟨n, u ∘ₗ g, v, rfl⟩

variable {R M}

/-- Membership in the finite free ideal is detected by the dual tensor map. -/
theorem mem_finiteFreeIdeal_iff {f : End R M} :
    f ∈ finiteFreeIdeal R M ↔ f ∈ LinearMap.range (dualTensorHom R M M) := by
  rw [finiteFreeIdeal, TwoSidedIdeal.mem_mk']
  rfl

/-- A splitting of a copy of the base ring gives a single idempotent generator for the
finite free ideal. In particular this applies to the first summand of `R × N`. -/
theorem finiteFreeIdeal_eq_span {i : R →ₗ[R] M} {p : M →ₗ[R] R} (h : p ∘ₗ i = .id) :
    finiteFreeIdeal R M = TwoSidedIdeal.span {(i ∘ₗ p : End R M)} := by
  apply le_antisymm
  · intro f hf
    replace hf := mem_finiteFreeIdeal_iff.mp hf
    obtain ⟨t, rfl⟩ := hf
    induction t using TensorProduct.inductionOn with
    | tmul φ m =>
      rw [dualTensorHom_tmul_eq_smulRight]
      exact TauCeti.comp_mem_span_comp h (LinearMap.id.smulRight m) φ
    | add s t hs ht =>
      rw [map_add]
      exact TwoSidedIdeal.add_mem _ hs ht
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    apply mem_finiteFreeIdeal_iff.mpr
    refine ⟨p ⊗ₜ[R] i 1, LinearMap.ext fun x ↦ ?_⟩
    rw [dualTensorHom_apply, LinearMap.comp_apply, ← map_smul, smul_eq_mul, mul_one]

end Module.End
