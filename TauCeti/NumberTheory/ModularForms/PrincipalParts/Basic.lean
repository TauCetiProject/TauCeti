/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import Mathlib.RepresentationTheory.Basic

/-!
# Gauged components and the weak vector-valued function space

For a vector-valued function `F : ℍ → Fin d → ℂ`, an invertible cusp basis `B` and cusp
exponents, `TauCeti.VectorValuedModularForm.gaugedComponent` is the component of `B ∘ F`
multiplied by the exponential gauge `exp(-2πi λᵢ τ)`. The exponents may be nonreal.

`TauCeti.VectorValuedModularForm.weakFunctionSpace ρ k B exponents` is the complex subspace of
holomorphic functions that are modular of weight `k` for `ρ`, whose gauged components are
`1`-periodic with meromorphic cusp functions. Multiplication by the modular invariant `j`
preserves it (`TauCeti.VectorValuedModularForm.j_smul_mem_weakFunctionSpace`), and
`TauCeti.VectorValuedModularForm.jLinearMap` is that multiplication on any subspace closed
under it.

## References

* Terry Gannon, The theory of vector-valued modular forms for the modular group,
  §3.2, equation (23) and Theorem 3.2.
-/

public noncomputable section

open scoped UpperHalfPlane MatrixGroups Manifold
open ModularForm

namespace TauCeti.VectorValuedModularForm

variable {d : ℕ}

/-- The `i`-th component in cusp basis `B`, multiplied by the exponential gauge
`exp(-2πi λᵢ τ)`. -/
def gaugedComponent (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) (i : Fin d) : ℍ → ℂ :=
  fun τ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * exponents i * (τ : ℂ)) * B (F τ) i

/-- Evaluation of a gauged component unfolds to its defining exponential factor. -/
@[simp]
theorem gaugedComponent_apply (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (exponents : Fin d → ℂ) (F : ℍ → Fin d → ℂ) (i : Fin d) (τ : ℍ) :
    gaugedComponent B exponents F i τ =
      Complex.exp (-(2 * Real.pi * Complex.I) * exponents i * (τ : ℂ)) * B (F τ) i := by
  rw [gaugedComponent]

/-- With zero cusp exponents, the gauge of the constant function with value
`B⁻¹v` is the constant function with value `v`. -/
@[simp]
theorem gaugedComponent_zero_exponents_const
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → ℂ) (i : Fin d) :
    gaugedComponent B (fun _ ↦ 0) (fun _ ↦ B.symm v) i = fun _ ↦ v i := by
  ext τ
  simp [gaugedComponent]

/-- The zero actual function has zero gauged components. -/
@[simp]
theorem gaugedComponent_zero (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (exponents : Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (0 : ℍ → Fin d → ℂ) i = 0 := by
  ext τ
  simp [gaugedComponent]

/-- Addition of actual functions commutes with the fixed gauge. -/
@[simp]
theorem gaugedComponent_add (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F G : ℍ → Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (F + G) i =
      gaugedComponent B exponents F i + gaugedComponent B exponents G i := by
  ext τ
  simp [gaugedComponent, mul_add]

/-- Complex scalar multiplication of actual functions commutes with the gauge. -/
@[simp]
theorem gaugedComponent_smul (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (a : ℂ) (F : ℍ → Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (a • F) i = a • gaugedComponent B exponents F i := by
  ext τ
  simp [gaugedComponent, mul_left_comm]

/-- Multiplication by a scalar function commutes with the cusp basis and gauge. -/
theorem gaugedComponent_mul (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (f : ℍ → ℂ) (F : ℍ → Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (fun τ ↦ f τ • F τ) i = f * gaugedComponent B exponents F i := by
  ext τ
  simp [gaugedComponent, mul_left_comm]

/-- Componentwise holomorphy, weight-`k` covariance under `ρ`, `1`-periodicity of each gauged
component, and meromorphy of its cusp function at `0`. -/
def WeakFunctionProperties
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) : Prop :=
    (∀ i, MDiff (fun τ ↦ F τ i)) ∧
    (∀ γ i, (fun τ ↦ F τ i) ∣[k] γ = fun τ ↦ ρ γ (F τ) i) ∧
    (∀ i, Function.Periodic
      (gaugedComponent B exponents F i ∘ _root_.UpperHalfPlane.ofComplex) 1) ∧
    ∀ i, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction 1
      (gaugedComponent B exponents F i)) 0

private theorem weakFunctionProperties_zero
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ) :
    WeakFunctionProperties ρ k B exponents 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      exact mdifferentiable_const
    · intro γ i
      ext τ
      simp only [SL_slash_apply, Pi.zero_apply, map_zero, zero_mul]
    · intro i
      rw [gaugedComponent_zero]
      intro z
      rfl
    · intro i
      rw [gaugedComponent_zero]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_const (0 : ℂ)
private theorem weakFunctionProperties_add
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F G : ℍ → Fin d → ℂ) (hF : WeakFunctionProperties ρ k B exponents F)
    (hG : WeakFunctionProperties ρ k B exponents G) :
    WeakFunctionProperties ρ k B exponents (F + G) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hF.1 i).add (hG.1 i)
    · intro γ i
      -- Expose pointwise addition before using the slash-addition lemma.
      change ((fun τ ↦ F τ i) + fun τ ↦ G τ i) ∣[k] γ = _
      rw [SlashAction.add_slash, hF.2.1 γ i, hG.2.1 γ i]
      ext τ
      simp
    · intro i
      rw [gaugedComponent_add]
      exact (hF.2.2.1 i).add (hG.2.2.1 i)
    · intro i
      rw [gaugedComponent_add]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_add (hF.2.2.2 i) (hG.2.2.2 i)
private theorem weakFunctionProperties_smul
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (c : ℂ) (F : ℍ → Fin d → ℂ) (hF : WeakFunctionProperties ρ k B exponents F) :
    WeakFunctionProperties ρ k B exponents (c • F) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hF.1 i).const_smul c
    · intro γ i
      -- Expose the pointwise scalar action before using the slash-smul lemma.
      change (c • fun τ ↦ F τ i) ∣[k] γ = _
      rw [SL_smul_slash, hF.2.1 γ i]
      ext τ
      simp
    · intro i
      rw [gaugedComponent_smul]
      intro z
      exact congrArg (fun a : ℂ ↦ c • a) (hF.2.2.1 i z)
    · intro i
      rw [gaugedComponent_smul]
      have heq : c • gaugedComponent B exponents F i =
          (fun _ : ℍ ↦ c) * gaugedComponent B exponents F i := by
        ext τ
        rfl
      rw [heq]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (UpperHalfPlane.meromorphicAt_cuspFunction_const c) (hF.2.2.2 i)

/-- The full weak vector-valued function space in a chosen cusp gauge. -/
def weakFunctionSpace
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ) :
    Submodule ℂ (ℍ → Fin d → ℂ) where
  carrier := {F | WeakFunctionProperties ρ k B exponents F}
  zero_mem' := weakFunctionProperties_zero ρ k B exponents
  add_mem' hF hG := weakFunctionProperties_add ρ k B exponents _ _ hF hG
  smul_mem' c F hF := weakFunctionProperties_smul ρ k B exponents c F hF

/-- Membership in the actual weak-function space is exactly the bundled
holomorphy, covariance, periodic-gauge and meromorphic-cusp predicate. -/
theorem mem_weakFunctionSpace_iff
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) :
    F ∈ weakFunctionSpace ρ k B exponents ↔
      (∀ i, MDiff (fun τ ↦ F τ i)) ∧
      (∀ γ i, (fun τ ↦ F τ i) ∣[k] γ = fun τ ↦ ρ γ (F τ) i) ∧
      (∀ i, Function.Periodic
        (gaugedComponent B exponents F i ∘ _root_.UpperHalfPlane.ofComplex) 1) ∧
      ∀ i, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction 1
        (gaugedComponent B exponents F i)) 0 :=
  Iff.rfl

/-- The actual modular invariant preserves the full weak vector-valued space.
Both the group covariance and the meromorphic cusp condition are preserved. -/
theorem j_smul_mem_weakFunctionSpace
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) (hF : F ∈ weakFunctionSpace ρ k B exponents) :
    (fun τ ↦ TauCeti.ModularForm.j τ • F τ) ∈ weakFunctionSpace ρ k B exponents := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact TauCeti.ModularForm.j_mdifferentiable.mul (hF.1 i)
  · intro γ i
    have hj : TauCeti.ModularForm.j ∣[(0 : ℤ)] γ = TauCeti.ModularForm.j := by
      ext τ
      simp [SL_slash_apply]
    -- Expose pointwise multiplication so the public slash-product API applies.
    change (TauCeti.ModularForm.j * fun τ ↦ F τ i) ∣[k] γ = _
    rw [← zero_add k, mul_slash_SL2, hj, hF.2.1 γ i]
    ext τ
    simp
  · intro i
    rw [gaugedComponent_mul]
    exact TauCeti.ModularForm.periodic_j_comp_ofComplex.mul (hF.2.2.1 i)
  · intro i
    rw [gaugedComponent_mul]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j (hF.2.2.2 i)

/-- Multiplication by the modular invariant `j` as a complex-linear map on `W`.
The hypothesis `hJ` says that `W` is closed under this multiplication;
`j_smul_mem_weakFunctionSpace` supplies it for `weakFunctionSpace`. -/
def jLinearMap (W : Submodule ℂ (ℍ → Fin d → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    W →ₗ[ℂ] W where
  toFun F := ⟨fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ, hJ F⟩
  map_add' F G := by
    apply Subtype.ext
    ext τ i
    simp [mul_add]
  map_smul' c F := by
    apply Subtype.ext
    ext τ i
    simp [mul_left_comm]

/-- Multiplication by `j` evaluated as an actual vector-valued function. -/
@[simp]
theorem jLinearMap_apply (W : Submodule ℂ (ℍ → Fin d → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (F : W) (τ : ℍ) :
    (jLinearMap W hJ F : ℍ → Fin d → ℂ) τ =
      TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ := by
  simp only [jLinearMap, LinearMap.coe_mk, AddHom.coe_mk]

end TauCeti.VectorValuedModularForm
