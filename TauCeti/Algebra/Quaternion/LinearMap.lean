/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
import TauCeti.Analysis.Quaternion.Complex.Coords

/-!
# Morphisms of left Hamilton modules

A complex-linear map between left Hamilton modules is quaternion-linear exactly when it
commutes with the second generator. The complex actions must be the restrictions of the
quaternion actions. The proof uses the right complex coordinates of a quaternion.
-/

public section

namespace Quaternion

local notation "𝐣" => (⟨0, 0, 1, 0⟩ : ℍ)

variable {V W : Type*} [AddCommMonoid V] [AddCommMonoid W] [Module ℍ V] [Module ℍ W]

/-- An additive map respects all Hamilton scalars if and only if it respects complex
scalars and the action of the second generator. -/
theorem map_smul_iff_complex_and_j (f : V →+ W) :
    (∀ (q : ℍ) (x : V), f (q • x) = q • f x) ↔
      (∀ (z : ℂ) (x : V), f ((z : ℍ) • x) = (z : ℍ) • f x) ∧
        ∀ x : V, f (𝐣 • x) = 𝐣 • f x := by
  refine ⟨fun h ↦ ⟨fun z ↦ h z, h 𝐣⟩, ?_⟩
  rintro ⟨hc, hj⟩ q x
  rw [eq_coeComplex_add_j_mul q]
  simp only [add_smul, mul_smul, map_add, hc, hj]

variable [Module ℂ V] [Module ℂ W]
  (hV : ∀ (z : ℂ) (x : V), (z : ℍ) • x = z • x)
  (hW : ∀ (z : ℂ) (y : W), (z : ℍ) • y = z • y)

/-- Restricting scalars identifies Hamilton-linear maps with complex-linear maps that
intertwine the second generator. The hypotheses allow existing complex module structures. -/
def linearMapEquivCommuteJ :
    (V →ₗ[ℍ] W) ≃ {f : V →ₗ[ℂ] W // ∀ x : V, f (𝐣 • x) = 𝐣 • f x} where
  toFun f :=
    ⟨{ toFun := f
       map_add' := map_add f
       map_smul' := fun z x ↦ by
         rw [RingHom.id_apply, ← hV, ← hW, map_smul] },
      fun x ↦ map_smul f 𝐣 x⟩
  invFun f :=
    { toFun := f.val
      map_add' := map_add f.val
      map_smul' := by
        apply (map_smul_iff_complex_and_j f.val.toAddMonoidHom).mpr
        refine ⟨?_, f.property⟩
        intro z x
        simp only [LinearMap.toAddMonoidHom_coe, hV, hW, map_smul] }
  left_inv f := LinearMap.ext fun _ ↦ rfl
  right_inv f := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- Restriction preserves values. -/
@[simp] theorem linearMapEquivCommuteJ_apply (f : V →ₗ[ℍ] W) (x : V) :
    (linearMapEquivCommuteJ hV hW f).val x = f x := (rfl)

/-- Recovering the quaternion-linear map preserves its values. -/
@[simp] theorem linearMapEquivCommuteJ_symm_apply
    (f : {f : V →ₗ[ℂ] W // ∀ x : V, f (𝐣 • x) = 𝐣 • f x}) (x : V) :
    (linearMapEquivCommuteJ hV hW).symm f x = f.val x := (rfl)

end Quaternion
