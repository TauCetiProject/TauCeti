/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Bounded polynomial coefficient filtrations

This file identifies finitely supported coefficient sequences concentrated in
degrees at most `N` with arrays indexed by `Fin (N + 1)`.  It then transports
that filtration to the native `PolynomialModule` coefficient equivalence.

The construction is the finite-dimensional algebraic input used by the chosen
principal-map argument in Gannon, section 3.2, equation (23) and Theorem 3.2.
-/

public noncomputable section

namespace TauCeti.VectorValuedModularForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Coefficient sequences supported in degrees at most `N`. -/
abbrev boundedCoefficientFinsupp (N : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (ℕ →₀ V) :=
  Finsupp.supported V ℂ {n | n ≤ N}

/-- The order-preserving identification of naturals at most `N` with `Fin (N + 1)`. -/
private def natLeEquivFin (N : ℕ) : {n : ℕ | n ≤ N} ≃ Fin (N + 1) where
  toFun n := ⟨n, Nat.lt_succ_of_le n.property⟩
  invFun i := ⟨i, Nat.le_of_lt_succ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical coefficient evaluation on a bounded finitely supported sequence. -/
def boundedCoefficientEquiv (N : ℕ) :
    boundedCoefficientFinsupp N V ≃ₗ[ℂ] (Fin (N + 1) → V) :=
  Finsupp.supportedEquivFinsupp {n : ℕ | n ≤ N} ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℂ V {n : ℕ | n ≤ N} ≪≫ₗ
      LinearEquiv.piCongrLeft ℂ (fun _ : Fin (N + 1) ↦ V) (natLeEquivFin N)

/-- The forward bounded-coefficient equivalence evaluates the original sequence. -/
@[simp]
theorem boundedCoefficientEquiv_apply (N : ℕ) (p : boundedCoefficientFinsupp N V)
    (i : Fin (N + 1)) : boundedCoefficientEquiv N p i = p.val i := by
  rfl

/-- The inverse bounded-coefficient equivalence has the prescribed coefficient below the bound. -/
@[simp]
theorem boundedCoefficientEquiv_symm_apply_of_le (N n : ℕ) (h : n ≤ N)
    (a : Fin (N + 1) → V) :
    ((boundedCoefficientEquiv N).symm a : ℕ →₀ V) n =
      a ⟨n, Nat.lt_succ_of_le h⟩ := by
  have hread := congrFun ((boundedCoefficientEquiv N).apply_symm_apply a)
    ⟨n, Nat.lt_succ_of_le h⟩
  simpa only [boundedCoefficientEquiv_apply] using hread

/-- The inverse bounded-coefficient equivalence vanishes strictly above the bound. -/
@[simp]
theorem boundedCoefficientEquiv_symm_apply_of_lt (N n : ℕ) (h : N < n)
    (a : Fin (N + 1) → V) :
    ((boundedCoefficientEquiv N).symm a : ℕ →₀ V) n = 0 := by
  exact (Finsupp.mem_supported' ℂ _).1 ((boundedCoefficientEquiv N).symm a).property n (by simpa)

/-- Membership in the bounded sequence space is exactly coefficient vanishing above `N`. -/
theorem mem_boundedCoefficientFinsupp_iff (N : ℕ) (p : ℕ →₀ V) :
    p ∈ boundedCoefficientFinsupp N V ↔ ∀ n, N < n → p n = 0 := by
  simpa [boundedCoefficientFinsupp, not_le] using
    (Finsupp.mem_supported' (R := ℂ) (s := {n : ℕ | n ≤ N}) p)

/-- Native polynomial-module elements whose coefficients vanish above `N`. -/
def boundedPolynomialModule (N : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (PolynomialModule ℂ V) :=
  (boundedCoefficientFinsupp N V).comap (PolynomialModule.coeffLinearEquiv ℂ ℂ).toLinearMap

/-- A bounded polynomial-module element, viewed as a bounded coefficient sequence. -/
private def boundedPolynomialCoeffEquiv (N : ℕ) :
    boundedPolynomialModule N V ≃ₗ[ℂ] boundedCoefficientFinsupp N V :=
  (PolynomialModule.coeffLinearEquiv ℂ ℂ).submoduleMap (boundedPolynomialModule N V) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      simpa [boundedPolynomialModule] using
        Submodule.map_comap_eq_of_surjective
          (PolynomialModule.coeffLinearEquiv ℂ ℂ).surjective
          (boundedCoefficientFinsupp N V))

/-- Canonical coefficient evaluation on a bounded native polynomial module. -/
def boundedPolynomialEquiv (N : ℕ) :
    boundedPolynomialModule N V ≃ₗ[ℂ] (Fin (N + 1) → V) :=
  boundedPolynomialCoeffEquiv N ≪≫ₗ boundedCoefficientEquiv N

/-- Polynomial-module membership is exactly coefficient vanishing above `N`. -/
theorem mem_boundedPolynomialModule_iff (N : ℕ) (p : PolynomialModule ℂ V) :
    p ∈ boundedPolynomialModule N V ↔ ∀ n, N < n → p.coeff n = 0 := by
  exact mem_boundedCoefficientFinsupp_iff N p.coeff

/-- The polynomial forward equivalence reads the native coefficient at the index. -/
@[simp]
theorem boundedPolynomialEquiv_apply (N : ℕ) (p : boundedPolynomialModule N V)
    (i : Fin (N + 1)) : boundedPolynomialEquiv N p i = p.val.coeff i := by
  rfl

/-- The inverse polynomial equivalence has the prescribed coefficient below the bound. -/
@[simp]
theorem boundedPolynomialEquiv_symm_coeff_of_le (N n : ℕ) (h : n ≤ N)
    (a : Fin (N + 1) → V) :
    ((boundedPolynomialEquiv N).symm a).val.coeff n = a ⟨n, Nat.lt_succ_of_le h⟩ := by
  exact boundedCoefficientEquiv_symm_apply_of_le N n h a

/-- The inverse polynomial equivalence vanishes strictly above the bound. -/
@[simp]
theorem boundedPolynomialEquiv_symm_coeff_of_lt (N n : ℕ) (h : N < n)
    (a : Fin (N + 1) → V) :
    ((boundedPolynomialEquiv N).symm a).val.coeff n = 0 := by
  exact boundedCoefficientEquiv_symm_apply_of_lt N n h a

/-- The constant stage is canonically equivalent to its single coefficient. -/
def boundedPolynomialConstantEquiv : boundedPolynomialModule 0 V ≃ₗ[ℂ] V where
  toFun p := boundedPolynomialEquiv (V := V) 0 p 0
  invFun v := (boundedPolynomialEquiv (V := V) 0).symm fun _ ↦ v
  left_inv p := by
    apply (boundedPolynomialEquiv (V := V) 0).injective
    rw [(boundedPolynomialEquiv (V := V) 0).apply_symm_apply]
    funext i
    exact Fin.eq_zero i ▸ rfl
  right_inv v := by
    exact congrFun ((boundedPolynomialEquiv (V := V) 0).apply_symm_apply (fun _ ↦ v)) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bounded polynomial modules are finite-dimensional when the coefficient space is. -/
noncomputable instance boundedPolynomialModuleFiniteDimensional (N : ℕ)
    [Module.Finite ℂ V] : Module.Finite ℂ (boundedPolynomialModule N V) :=
  Module.Finite.of_injective (boundedPolynomialEquiv N).toLinearMap
    (boundedPolynomialEquiv N).injective

/-- For `d`-component coefficients, the bounded stage has dimension `d * (N + 1)`. -/
theorem finrank_boundedVectorPolynomialModule (d N : ℕ) :
    Module.finrank ℂ (boundedPolynomialModule N (Fin d → ℂ)) = d * (N + 1) := by
  rw [LinearEquiv.finrank_eq (boundedPolynomialEquiv N), Module.finrank_pi_fintype,
    Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

/-- With no coefficient coordinates, the bounded polynomial module is the zero submodule. -/
theorem boundedVectorPolynomialModule_zero_dim (N : ℕ) :
    boundedPolynomialModule N (Fin 0 → ℂ) = ⊥ := by
  ext p
  constructor
  · intro _
    rw [Submodule.mem_bot]
    apply PolynomialModule.coeff_injective
    ext n i
    exact Fin.elim0 i
  · intro hp
    rw [Submodule.mem_bot] at hp
    subst p
    exact Submodule.zero_mem _

end TauCeti.VectorValuedModularForm
