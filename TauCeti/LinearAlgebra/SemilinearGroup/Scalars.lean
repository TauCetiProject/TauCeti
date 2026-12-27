/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Ring.Action.ConjAct

/-!
# The normalizer of the scalar group

The semilinear group is the normalizer of the nonzero scalar multiplications in
the group of additive automorphisms. In particular, taking a finite field as a
one-dimensional space over itself gives the normalizer of a Singer cycle.
The characterization also works over a division ring and in arbitrary dimension.
-/

public section

namespace TauCeti

open Subgroup DistribMulAction

section

variable (K : Type*) [Semiring K] (V : Type*) [AddCommGroup V] [Module K V]

/-- Multiplication by a unit is semilinear for the inner automorphism it induces. -/
theorem range_toModuleAut_le_semilinearGroup :
    (toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range ≤ semilinearGroup K V := by
  rintro _ ⟨a, rfl⟩
  rw [mem_semilinearGroup_iff]
  refine ⟨Units.conjRingEquiv a, fun c v ↦ ?_⟩
  simp [Units.smul_def, ← mul_smul, mul_assoc]

/-- Semilinear automorphisms normalize the group of multiplications by units. -/
theorem semilinearGroup_le_normalizer_range_toModuleAut :
    semilinearGroup K V ≤ normalizer ((toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range :
      Set (V ≃ₗ[ℤ] V)) := by
  apply le_normalizer_iff.mpr
  rintro f hf _ ⟨a, rfl⟩
  obtain ⟨σ, hσ⟩ := (mem_semilinearGroup_iff K V).mp hf
  refine ⟨Units.map σ.toMonoidHom a, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext v
  simp [Units.smul_def, hσ]

/-- The scalar subgroup is normal in the semilinear group. -/
instance normal_range_toModuleAut_subgroupOf :
    ((toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range.subgroupOf (semilinearGroup K V)).Normal :=
  normal_subgroupOf_of_le_normalizer (semilinearGroup_le_normalizer_range_toModuleAut K V)

end

/-- The scalar subgroup of a vector space over a finite field is cyclic. -/
instance isCyclic_range_toModuleAut (K : Type*) [Field K] [Finite K] (V : Type*)
    [AddCommGroup V] [Module K V] :
    IsCyclic (toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range :=
  isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)

variable (K : Type*) [DivisionRing K] (V : Type*) [AddCommGroup V] [Module K V]

private theorem exists_smul_of_mem_normalizer {f : V ≃ₗ[ℤ] V}
    (hf : f ∈ normalizer ((toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range : Set (V ≃ₗ[ℤ] V)))
    (c : K) : ∃ d : K, ∀ v : V, f (c • v) = d • f v := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  let ρ : Kˣ →* (V ≃ₗ[ℤ] V) := toModuleAut ℤ V
  obtain ⟨a, ha⟩ := (mem_normalizer_iff.mp hf (ρ (Units.mk0 c hc))).mp
    ⟨_, rfl⟩
  refine ⟨a, fun v ↦ ?_⟩
  simpa [ρ, Units.smul_def] using
    LinearEquiv.congr_fun (eq_mul_inv_iff_mul_eq.mp ha).symm v

/-- **Normalizer of the scalar group**, in particular of a Singer cycle over a finite field.
An additive automorphism normalizes the nonzero scalars exactly when it is semilinear. -/
theorem normalizer_range_toModuleAut :
    normalizer ((toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range : Set (V ≃ₗ[ℤ] V)) =
      semilinearGroup K V := by
  refine le_antisymm ?_ (semilinearGroup_le_normalizer_range_toModuleAut K V)
  intro f hf
  rw [mem_semilinearGroup_iff]
  cases subsingleton_or_nontrivial V
  · exact ⟨1, fun _ _ ↦ Subsingleton.elim ..⟩
  -- Conjugating by f and its inverse gives inverse permutations of the scalars.
  choose σ hσ using exists_smul_of_mem_normalizer K V hf
  choose τ hτ using exists_smul_of_mem_normalizer K V (inv_mem hf)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hi := smul_left_injective K (f.map_ne_zero_iff.mpr hv)
  refine ⟨{ toFun := σ
            invFun := τ
            left_inv := fun c ↦ smul_left_injective K hv ?_
            right_inv := fun c ↦ hi ?_
            map_mul' := fun a b ↦ hi ?_
            map_add' := fun a b ↦ hi ?_ }, hσ⟩
  · simpa [← hσ] using (hτ (σ c) (f v)).symm
  · simpa [← hσ] using congrArg f (hτ c (f v)).symm
  · dsimp only
    rw [← hσ]
    simp [mul_smul, hσ]
  · dsimp only
    rw [← hσ]
    simp [add_smul, hσ]

end TauCeti
