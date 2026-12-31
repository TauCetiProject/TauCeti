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

## References

* W. Donovan and M. Wemyss, *Noncommutative deformations and flops*,
  arXiv:1309.0698, Definitions 2.9 and 2.12 (the contraction algebra).
-/

public section

open TensorProduct

namespace TauCeti

variable (R M : Type*) [CommSemiring R] [AddCommGroup M] [Module R M]

/-- The two-sided ideal of endomorphisms factoring through some finite free module. -/
def finiteFreeIdeal : TwoSidedIdeal (Module.End R M) := by
  refine TwoSidedIdeal.mk' (LinearMap.range (dualTensorHom R M M) : Set (Module.End R M))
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
theorem mem_finiteFreeIdeal_iff_mem_range_dualTensorHom {f : Module.End R M} :
    f ∈ finiteFreeIdeal R M ↔ f ∈ LinearMap.range (dualTensorHom R M M) := by
  rw [finiteFreeIdeal, TwoSidedIdeal.mem_mk']
  rfl

/-- An endomorphism belongs to the finite free ideal exactly when it factors through
a finite power of the base semiring. -/
theorem mem_finiteFreeIdeal_iff {f : Module.End R M} :
    f ∈ finiteFreeIdeal R M ↔
      ∃ (n : ℕ) (u : M →ₗ[R] Fin n → R) (v : (Fin n → R) →ₗ[R] M), v ∘ₗ u = f :=
  mem_finiteFreeIdeal_iff_mem_range_dualTensorHom.trans mem_range_dualTensorHom_iff

/-- A factorization through a finite projective module suffices for membership.
In particular the intermediate module can be any finite free module. -/
theorem comp_mem_finiteFreeIdeal {F : Type*} [AddCommMonoid F] [Module R F]
    [Module.Finite R F] [Module.Projective R F] (u : M →ₗ[R] F) (v : F →ₗ[R] M) :
    v ∘ₗ u ∈ finiteFreeIdeal R M := by
  have hv : v ∈ LinearMap.range (dualTensorHom R F M) := by
    rw [← toLinearMap_dualTensorHomEquiv]
    exact (dualTensorHomEquiv R F M).surjective v
  obtain ⟨n, a, b, rfl⟩ := mem_range_dualTensorHom_iff.mp hv
  exact mem_finiteFreeIdeal_iff.mpr ⟨n, a ∘ₗ u, b, rfl⟩

/-- A splitting of a copy of the base ring gives a single idempotent generator for the
finite free ideal. In particular this applies to the first summand of `R × N`. -/
theorem finiteFreeIdeal_eq_span {i : R →ₗ[R] M} {p : M →ₗ[R] R} (h : p ∘ₗ i = .id) :
    finiteFreeIdeal R M = TwoSidedIdeal.span {(i ∘ₗ p : Module.End R M)} := by
  apply le_antisymm
  · intro f hf
    replace hf := mem_finiteFreeIdeal_iff_mem_range_dualTensorHom.mp hf
    obtain ⟨t, rfl⟩ := hf
    induction t using TensorProduct.inductionOn with
    | tmul φ m =>
      rw [dualTensorHom_tmul_eq_smulRight, ← LinearMap.toSpanSingleton_comp]
      exact comp_mem_span_comp h _ φ
    | add s t hs ht =>
      rw [map_add]
      exact TwoSidedIdeal.add_mem _ hs ht
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    exact comp_mem_finiteFreeIdeal p i

end TauCeti
