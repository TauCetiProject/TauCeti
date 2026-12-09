/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Lie.TropicalVertex.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Integral tangent characters of the tropical vertex Lie algebra

For a finite free lattice and coefficients flat over `ℤ`, such as a `ℚ`-algebra, scalar extension
of the integral annihilator of a tangent vector recovers its coefficient-valued tangent characters.
This identifies the character module of a positive homogeneous piece with the tensor product
of its integral tangent characters and the coefficient algebra. It includes the zero vector,
whose annihilator is the entire dual lattice.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.TropicalVertex

open TauCeti.Module.Dual (baseChangeAddMonoidHomEquiv)

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (R : Type*) [CommRing R]

private theorem comap_tangentCharacters [Module.Flat ℤ R] (v : Λ) :
    (tangentCharacters R v).comap (baseChangeAddMonoidHomEquiv R).toLinearMap =
      (LinearMap.ker (Module.Dual.eval ℤ Λ v)).baseChange R := by
  let eval := Module.Dual.eval ℤ Λ v
  have he : (LinearMap.applyₗ' R (R := ℕ) v).comp
        ((addMonoidHomLequivNat R).toLinearMap.comp (baseChangeAddMonoidHomEquiv R).toLinearMap) =
      (TensorProduct.AlgebraTensorModule.rid ℤ R R).toLinearMap.comp
        (LinearMap.baseChange R eval) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    simp [eval, ← Int.cast_smul_eq_zsmul R, mul_comm]
  rw [← LinearMap.ker_baseChange_of_flat R]
  ext x
  rw [Submodule.mem_comap, mem_tangentCharacters, LinearMap.mem_ker]
  have hx : baseChangeAddMonoidHomEquiv R x v =
      TensorProduct.AlgebraTensorModule.rid ℤ R R (LinearMap.baseChange R eval x) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.applyₗ'_apply_apply,
      addMonoidHomLequivNat_apply, AddMonoidHom.coe_toNatLinearMap] using LinearMap.congr_fun he x
  rw [LinearEquiv.coe_toLinearMap, hx]
  exact map_eq_zero_iff _ (TensorProduct.AlgebraTensorModule.rid ℤ R R).injective

/-- Over flat coefficients, the `R`-valued characters annihilating `v` are the scalar extension
of the integral characters annihilating `v`. In particular this applies to `ℚ`-algebras. -/
def tangentCharactersEquiv [Module.Flat ℤ R] (v : Λ) :
    R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ v) ≃ₗ[R] tangentCharacters R v :=
  (Submodule.toBaseChange.toLinearEquiv R _).trans
    ((LinearEquiv.ofEq _ _ (comap_tangentCharacters R v).symm).trans
      ((baseChangeAddMonoidHomEquiv R).ofSubmodule' _))

/-- The extension of a pure tensor is the coefficient times the integral character. -/
@[simp]
theorem tangentCharactersEquiv_tmul [Module.Flat ℤ R] (v w : Λ) (r : R)
    (m : LinearMap.ker (Module.Dual.eval ℤ Λ v)) :
    (tangentCharactersEquiv R v (r ⊗ₜ[ℤ] m)).val w = r * (m.val w : R) := by
  simp [tangentCharactersEquiv]

variable {Γ : Type*} [AddCommMonoid Γ] (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

/-- In a nonzero allowed degree, the homogeneous fields are the extension of scalars of
the integral annihilator of the spatial degree. -/
def gradingLatticeEquiv [Module.Flat ℤ R] {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) :
    R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ (ρ n)) ≃ₗ[R] grading (R := R) d ρ n :=
  (tangentCharactersEquiv R (ρ n)).trans
    ((LinearEquiv.ofEq _ _ (Submodule.ext fun _ ↦
      mem_tangentCharacters.trans (mem_characters_of_mem d ρ hn hn₀).symm)).trans
      (gradingEquiv (R := R) d ρ n))

/-- The lattice description gives the field whose character is the extended integral character. -/
@[simp]
theorem coe_gradingLatticeEquiv [Module.Flat ℤ R] {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0)
    (x : R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ (ρ n))) :
    (gradingLatticeEquiv R d ρ hn hn₀ x).val =
      single d ρ n ⟨(tangentCharactersEquiv R (ρ n) x).val,
        (mem_characters_of_mem d ρ hn hn₀).mpr (mem_tangentCharacters.mp
          (tangentCharactersEquiv R (ρ n) x).property)⟩ := by
  simp only [gradingLatticeEquiv, LinearEquiv.trans_apply, coe_gradingEquiv]
  exact congrArg (single d ρ n) (Subtype.ext (LinearEquiv.coe_ofEq_apply _ _))

end TauCeti.TropicalVertex
