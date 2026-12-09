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

For a finite free lattice, scalar extension of the integral annihilator of a tangent vector
recovers its module of coefficient-valued tangent characters. This identifies the character
module of a positive homogeneous piece with the tensor product of its integral tangent
characters and the coefficient algebra. It includes the zero vector, whose annihilator is the
entire dual lattice.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.TropicalVertex

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (R : Type*) [CommRing R]

private def scalarCharacterEquiv : R ⊗[ℤ] Module.Dual ℤ Λ ≃ₗ[R] (Λ →+ R) :=
  TauCeti.Module.Dual.baseChangeLinearMapEquiv ≪≫ₗ (addMonoidHomLequivInt R).symm

private theorem scalarCharacterEquiv_tmul (r : R) (m : Module.Dual ℤ Λ) (v : Λ) :
    scalarCharacterEquiv R (r ⊗ₜ[ℤ] m) v = r * (m v : R) := by
  simp [scalarCharacterEquiv]

private theorem comap_tangentCharacters [Module.Flat ℤ R] (v : Λ) :
    (tangentCharacters R v).comap (scalarCharacterEquiv R).toLinearMap =
      (LinearMap.ker (Module.Dual.eval ℤ Λ v)).baseChange R := by
  let eval := Module.Dual.eval ℤ Λ v
  have he : (LinearMap.applyₗ' R (R := ℕ) v).comp
        ((addMonoidHomLequivNat R).toLinearMap.comp (scalarCharacterEquiv R).toLinearMap) =
      (TensorProduct.AlgebraTensorModule.rid ℤ R R).toLinearMap.comp
        (LinearMap.baseChange R eval) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    simp [eval, scalarCharacterEquiv_tmul, ← Int.cast_smul_eq_zsmul R, mul_comm]
  rw [← LinearMap.ker_baseChange_of_flat R]
  ext x
  rw [Submodule.mem_comap, mem_tangentCharacters, LinearMap.mem_ker]
  have hx : scalarCharacterEquiv R x v =
      TensorProduct.AlgebraTensorModule.rid ℤ R R (LinearMap.baseChange R eval x) :=
    LinearMap.congr_fun he x
  rw [LinearEquiv.coe_toLinearMap, hx]
  exact map_eq_zero_iff _ (TensorProduct.AlgebraTensorModule.rid ℤ R R).injective

/-- Over flat coefficients, the `R`-valued characters annihilating `v` are the scalar extension
of the integral characters annihilating `v`. In particular this applies to `ℚ`-algebras. -/
def tangentCharactersEquiv [Module.Flat ℤ R] (v : Λ) :
    R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ v) ≃ₗ[R] tangentCharacters R v :=
  (Submodule.toBaseChange.toLinearEquiv R _).trans
    ((LinearEquiv.ofEq _ _ (comap_tangentCharacters R v).symm).trans
      ((scalarCharacterEquiv R).ofSubmodule' _))

/-- The extension of a pure tensor is the coefficient times the integral character. -/
@[simp]
theorem tangentCharactersEquiv_tmul [Module.Flat ℤ R] (v w : Λ) (r : R)
    (m : LinearMap.ker (Module.Dual.eval ℤ Λ v)) :
    (tangentCharactersEquiv R v (r ⊗ₜ[ℤ] m)).val w = r * (m.val w : R) := by
  simp [tangentCharactersEquiv, scalarCharacterEquiv_tmul]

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
theorem coe_gradingLatticeEquiv [Module.Flat ℤ R] {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0)
    (x : R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ (ρ n))) :
    (gradingLatticeEquiv R d ρ hn hn₀ x).val =
      single d ρ n ⟨(tangentCharactersEquiv R (ρ n) x).val,
        (mem_characters_of_mem d ρ hn hn₀).mpr (mem_tangentCharacters.mp
          (tangentCharactersEquiv R (ρ n) x).property)⟩ := by
  simp [gradingLatticeEquiv]
  congr 1

end TauCeti.TropicalVertex
