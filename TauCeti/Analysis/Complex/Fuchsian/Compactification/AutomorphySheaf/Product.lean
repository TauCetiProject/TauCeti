/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Basic

/-!
# Multiplication of automorphy sheaves on the compactified quotient

Pointwise multiplication gives a pairing over the holomorphic structure sheaf on every open
set, compatible with restriction. It adds weights but need not identify the tensor product
with the target line bundle: a product of two local generators may vanish at a cusp.
-/

public noncomputable section

open CategoryTheory MulAction Opposite Set TopologicalSpace UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm
open TauCeti (holomorphicStructureSheaf)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {Γ' : Subgroup SL(2, ℝ)}
  (hΓ : Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) ≤ Γ)

local notation "A" => automorphySheafOfModules hΓ
local notation "E" => automorphySheafOfModulesSectionsEquiv hΓ

/-- The bilinear multiplication pairing of weights `k` and `l` over an open set `U`. -/
def automorphySheafMul (k l : ℤ) (U : Opens Γ.CompactifiedQuotient) :
    let R := (holomorphicStructureSheaf 𝓘(ℂ) Γ.CompactifiedQuotient).obj.obj (op U)
    (A k).val.obj (op U) →ₗ[R] (A l).val.obj (op U) →ₗ[R] (A (k + l)).val.obj (op U) := by
  let m : (A k).val.obj (op U) → (A l).val.obj (op U) → (A (k + l)).val.obj (op U) :=
    fun F G ↦ (E (k + l) U).symm
      ⟨(E k U F : ℍ → ℂ) * (E l U G : ℍ → ℂ), mem_automorphySections_iff.mpr
        ((isAutomorphySection_coe _).mul (isAutomorphySection_coe _) Subset.rfl)⟩
  have eval (F : (A k).val.obj (op U)) (G : (A l).val.obj (op U)) (τ : ℍ) :
      (E (k + l) U (m F G) : ℍ → ℂ) τ = (E k U F : ℍ → ℂ) τ * (E l U G : ℍ → ℂ) τ := by
    simp [m]
  have ext (F G : (A (k + l)).val.obj (op U))
      (h : ∀ τ : ℍ, ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U →
        (E (k + l) U F : ℍ → ℂ) τ = (E (k + l) U G : ℍ → ℂ) τ) : F = G := by
    apply (E (k + l) U).injective
    refine Subtype.ext (funext fun τ ↦ ?_)
    by_cases ht : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U
    · exact h τ ht
    exact ((isAutomorphySection_coe _).eq_zero_of_notMem τ ht).trans
      ((isAutomorphySection_coe _).eq_zero_of_notMem τ ht).symm
  refine LinearMap.mk₂ _ m ?_ ?_ ?_ ?_
  all_goals
    intros
    apply ext
    intro τ ht
    simp only [eval, map_add, Submodule.coe_add, Pi.add_apply,
      automorphySheafOfModulesSectionsEquiv_smul_apply hΓ _ _ _ ht]
    ring

/-- Evaluating the pairing on the upper half-plane gives the pointwise product. -/
theorem automorphySheafMul_apply (k l : ℤ) (U : Opens Γ.CompactifiedQuotient)
    (F : (A k).val.obj (op U)) (G : (A l).val.obj (op U)) :
    (E (k + l) U (automorphySheafMul hΓ k l U F G) : ℍ → ℂ) =
      (E k U F : ℍ → ℂ) * (E l U G : ℍ → ℂ) := by
  simp [automorphySheafMul]

/-- Restricting a product agrees with multiplying the two restricted sections. -/
theorem automorphySheafMul_map (k l : ℤ) {U V : Opens Γ.CompactifiedQuotient}
    (h : V ⟶ U)
    (F : (A k).val.obj (op U)) (G : (A l).val.obj (op U)) :
    (automorphySheafOfModules hΓ (k + l)).val.map h.op (automorphySheafMul hΓ k l U F G) =
      automorphySheafMul hΓ k l V ((automorphySheafOfModules hΓ k).val.map h.op F)
        ((automorphySheafOfModules hΓ l).val.map h.op G) := by
  apply (E (k + l) V).injective
  apply Subtype.ext
  erw [automorphySheafOfModulesSectionsEquiv_map, automorphySheafMul_apply,
    automorphySheafMul_apply, automorphySheafOfModulesSectionsEquiv_map,
    automorphySheafOfModulesSectionsEquiv_map]
  exact indicator_mul _ (E k U F : ℍ → ℂ) (E l U G : ℍ → ℂ)

end Subgroup.CompactifiedQuotient
