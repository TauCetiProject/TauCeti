/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Subgroups
public import TauCeti.GroupTheory.SpecificGroups.Affine.Primitive
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Affine maps with scalar linear part

Over a ring `K`, the action of `TauCeti.AffineGroup K` identifies it with the
ℤ-affine automorphisms of `K` whose linear part is multiplication on the
left by a unit. This realizes the sharply doubly transitive group of an affine
line over a field inside the affine semilinear group, with the same scalars
as in the description of the latter by its linear parts.
-/

public section

open AffineEquiv DistribMulAction MulAction

namespace TauCeti.AffineGroup

/-- Identify the one-dimensional affine group with the ℤ-affine
automorphisms whose linear parts are left multiplications by units. -/
noncomputable def mulEquivComapLinearHom (K : Type*) [Ring K] :
    AffineGroup K ≃* (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K) := by
  let H := (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
    (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)
  let φ : AffineGroup K → H := fun g ↦
    ⟨ofLinearEquiv (toModuleAut ℤ K g.right) 0 g.left.toAdd, by
      rw [Subgroup.mem_comap, linearHom_apply, linear_ofLinearEquiv]
      exact ⟨_, rfl⟩⟩
  have hφ (g : AffineGroup K) (x : K) : φ g • x = g • x := by
    simp [φ, Subgroup.smul_def, AffineEquiv.smul_def, ofLinearEquiv_apply,
      AffineGroup.smul_def, Units.smul_def, add_comm]
  have hmul (g h : AffineGroup K) : φ (g * h) = φ g * φ h := by
    apply eq_of_smul_eq_smul (α := K)
    intro x
    rw [mul_smul, hφ, hφ, hφ, mul_smul]
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩, hmul⟩
  · intro g h he
    apply eq_of_smul_eq_smul (α := K)
    intro x
    rw [← hφ, ← hφ, he]
  · intro f
    have hf := f.property
    rw [Subgroup.mem_comap, linearHom_apply] at hf
    obtain ⟨a, ha⟩ := hf
    refine ⟨⟨Multiplicative.ofAdd (f.val 0), a⟩, Subtype.ext (AffineEquiv.ext fun x ↦ ?_)⟩
    rw [f.val.apply_eq_linear_vsub_vadd 0 x, ← ha]
    simp [φ, ofLinearEquiv_apply]

/-- The underlying affine equivalence has translation part `g.left` and
linear part given by the action of `g.right`. -/
@[simp] theorem coe_mulEquivComapLinearHom_apply {K : Type*} [Ring K] (g : AffineGroup K) :
    (mulEquivComapLinearHom K g : K ≃ᵃ[ℤ] K) =
      ofLinearEquiv (toModuleAut ℤ K g.right) 0 g.left.toAdd := (rfl)

/-- The identification intertwines the actions on the ring via the identity. -/
@[simp] theorem mulEquivComapLinearHom_smul {K : Type*} [Ring K] (g : AffineGroup K) (x : K) :
    mulEquivComapLinearHom K g • x = g • x := by
  simp [Subgroup.smul_def, AffineEquiv.smul_def,
    ofLinearEquiv_apply, AffineGroup.smul_def, Units.smul_def, add_comm]

/-- The inverse identification preserves evaluation. -/
@[simp] theorem mulEquivComapLinearHom_symm_smul {K : Type*} [Ring K]
    (f : (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) (x : K) :
    (mulEquivComapLinearHom K).symm f • x = f • x := by
  rw [← mulEquivComapLinearHom_smul, MulEquiv.apply_symm_apply]

/-- The translation coordinate of the inverse identification is the image of zero. -/
@[simp] theorem toAdd_mulEquivComapLinearHom_symm_left {K : Type*} [Ring K]
    (f : (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) :
    ((mulEquivComapLinearHom K).symm f).left.toAdd = (f : K ≃ᵃ[ℤ] K) 0 := by
  rw [← smul_zero_eq_toAdd_left, mulEquivComapLinearHom_symm_smul, Subgroup.smul_def,
    AffineEquiv.smul_def]

/-- The unit coordinate of the inverse identification is the linear part evaluated at one. -/
@[simp] theorem coe_mulEquivComapLinearHom_symm_right {K : Type*} [Ring K]
    (f : (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) :
    (((mulEquivComapLinearHom K).symm f).right : K) = (f : K ≃ᵃ[ℤ] K).linear 1 := by
  rw [coe_right_eq_smul_one_sub_smul_zero, mulEquivComapLinearHom_symm_smul,
    mulEquivComapLinearHom_symm_smul]
  simpa [Subgroup.smul_def, AffineEquiv.smul_def] using
    (f.val.toAffineMap.linear_apply_vsub 1 0).symm

/-- Affine maps over ℤ with nonzero scalar linear part act doubly transitively. -/
instance isMultiplyPretransitive_two_comap_linearHom_range_toModuleAut
    (K : Type*) [DivisionRing K] :
    IsMultiplyPretransitive ((toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) K 2 := by
  let e := mulEquivComapLinearHom K
  let f : K →ₑ[e] K := ⟨id, fun g x ↦ (mulEquivComapLinearHom_smul g x).symm⟩
  exact (IsPretransitive.of_embedding_congr e.surjective
    (f := f) Function.bijective_id).mp inferInstance

/-- Over a ring without zero divisors the action on distinct ordered pairs is free. -/
instance isCancelSMul_embedding_two_comap_linearHom_range_toModuleAut (K : Type*) [Ring K]
    [NoZeroDivisors K] :
    IsCancelSMul ((toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) (Fin 2 ↪ K) := by
  refine IsCancelSMul.of_smul_eq (M := AffineGroup K) (mulEquivComapLinearHom K).symm
    (MulEquiv.injective _) ?_
  intro g x
  ext i
  rw [smul_apply, mulEquivComapLinearHom_symm_smul, smul_apply]

end TauCeti.AffineGroup
