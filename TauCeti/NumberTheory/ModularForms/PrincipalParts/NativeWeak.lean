/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Native weak forms and their actual-function carrier

Vector-valued weak forms have holomorphic rows, the representation-valued modular
transformation law, and exponential bounds above a positive height on each vertical strip.
They form a complex submodule of functions, the domain for principal-part extraction.

See Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
arXiv:1310.4458, Definition 2.1, for the transformation law and the weak cusp condition.
-/

noncomputable section

public section

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

/-- A complex `d`-dimensional representation of the full integral modular group. -/
abbrev Rep (d : ℕ) := SL(2, ℤ) →* GL (Fin d) ℂ

/-- The functions on the upper half-plane with values in `ℂ^d`. -/
abbrev Values (d : ℕ) := ℍ → Fin d → ℂ

/-- The analytic, modular-covariance, and cusp-growth conditions for a weak
vector-valued modular form of integral weight `k` and representation `ρ`. -/
def NativeWeak {d : ℕ} (k : ℤ) (ρ : Rep d) (F : Values d) : Prop :=
  (∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ => F τ j) ∧
  (∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
    ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
      ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ)) ∧
  ∀ j, ∀ a b C : ℝ, 0 < C → ∃ A B : ℝ, ∀ τ : ℍ,
    a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im)

/-- Characterize native weak membership by its three defining fields. -/
theorem nativeWeak_iff {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d} :
    NativeWeak k ρ F ↔
  (∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ => F τ j) ∧
  (∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
    ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
      ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ)) ∧
  ∀ j, ∀ a b C : ℝ, 0 < C → ∃ A B : ℝ, ∀ τ : ℍ,
    a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im) := by
  rfl

/-- Construct a native weak form from its three defining fields. -/
theorem NativeWeak.of_holomorphic_of_smul_of_growth
    {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d}
    (hhol : ∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ ↦ F τ j)
    (hsmul : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
        ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ))
    (hgrowth : ∀ j, ∀ a b C : ℝ, 0 < C → ∃ A B : ℝ, ∀ τ : ℍ,
      a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im)) :
    NativeWeak k ρ F :=
  ⟨hhol, hsmul, hgrowth⟩

/-- Every component of a native weak form is holomorphic. -/
theorem NativeWeak.mdifferentiable {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d}
    (hF : NativeWeak k ρ F) (j : Fin d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ F τ j) :=
  hF.1 j

/-- A native weak form obeys its representation-valued modular law. -/
theorem NativeWeak.smul_eq {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d}
    (hF : NativeWeak k ρ F) (γ : SL(2, ℤ)) (τ : ℍ) :
    F (γ • τ) =
      ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
        ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ) :=
  hF.2.1 γ τ

/-- Each component has an exponential bound on a closed vertical strip above a positive
height. The constants may depend on the strip and the height. -/
theorem NativeWeak.exists_strip_exp_bound
    {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d}
    (hF : NativeWeak k ρ F) (j : Fin d) (a b C : ℝ) (hC : 0 < C) :
    ∃ A B : ℝ, ∀ τ : ℍ,
      a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im) :=
  hF.2.2 j a b C hC

/-- A submodule whose elements are exactly the native weak forms of weight `k` and
representation `ρ`. -/
def ExactWeakCarrier {d : ℕ} (k : ℤ) (ρ : Rep d)
    (W : Submodule ℂ (Values d)) : Prop := ∀ F, F ∈ W ↔ NativeWeak k ρ F

/-- Specify the weak-form carrier by membership of actual functions. -/
theorem exactWeakCarrier_iff {d : ℕ} {k : ℤ} {ρ : Rep d} {W : Submodule ℂ (Values d)} :
    ExactWeakCarrier k ρ W ↔ ∀ F, F ∈ W ↔ NativeWeak k ρ F := Iff.rfl

private theorem exp_mul_le_abs_mul_exp {A B B' y : ℝ} (hy : 0 ≤ y) (hB : B ≤ B') :
    A * Real.exp (B * y) ≤ |A| * Real.exp (B' * y) :=
  mul_le_mul (le_abs_self A) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB hy))
    (Real.exp_pos _).le (abs_nonneg A)

/-- Read membership in an exact actual weak carrier. -/
theorem ExactWeakCarrier.mem_iff {d : ℕ} {k : ℤ} {ρ : Rep d}
    {W : Submodule ℂ (Values d)} (hW : ExactWeakCarrier k ρ W) (F : Values d) :
    F ∈ W ↔ NativeWeak k ρ F := hW F

/-- The zero function is a native weak form. -/
@[simp]
theorem nativeWeak_zero {d : ℕ} (k : ℤ) (ρ : Rep d) :
    NativeWeak k ρ (0 : Values d) := by
  refine ⟨fun _ ↦ mdifferentiable_const, ?_, ?_⟩
  · intro γ τ
    simp
  · intro j a b C _hC
    exact ⟨0, 0, fun τ _ha _hb _hτ ↦ by simp⟩

/-- Native weak forms are closed under addition. -/
theorem nativeWeak_add {d : ℕ} {k : ℤ} {ρ : Rep d} {F G : Values d}
    (hF : NativeWeak k ρ F) (hG : NativeWeak k ρ G) : NativeWeak k ρ (F + G) := by
  rcases hF with ⟨hFd, hFc, hFg⟩
  rcases hG with ⟨hGd, hGc, hGg⟩
  refine ⟨fun j ↦ (hFd j).add (hGd j), ?_, ?_⟩
  · intro γ τ
    simp only [Pi.add_apply, hFc γ τ, hGc γ τ, Matrix.mulVec_add, smul_add]
  · intro j a b C hC
    obtain ⟨AF, BF, hF⟩ := hFg j a b C hC
    obtain ⟨AG, BG, hG⟩ := hGg j a b C hC
    refine ⟨|AF| + |AG|, |BF| + |BG|, fun τ ha hb hτ ↦ ?_⟩
    have him : 0 ≤ τ.im := le_of_lt τ.im_pos
    have hBF : BF ≤ |BF| + |BG| :=
      (le_abs_self BF).trans (le_add_of_nonneg_right (abs_nonneg BG))
    have hBG : BG ≤ |BF| + |BG| :=
      (le_abs_self BG).trans (le_add_of_nonneg_left (abs_nonneg BF))
    calc
      ‖(F + G) τ j‖ ≤ ‖F τ j‖ + ‖G τ j‖ := norm_add_le _ _
      _ ≤ AF * Real.exp (BF * τ.im) + AG * Real.exp (BG * τ.im) :=
        add_le_add (hF τ ha hb hτ) (hG τ ha hb hτ)
      _ ≤ |AF| * Real.exp ((|BF| + |BG|) * τ.im) +
          |AG| * Real.exp ((|BF| + |BG|) * τ.im) :=
        add_le_add (exp_mul_le_abs_mul_exp him hBF) (exp_mul_le_abs_mul_exp him hBG)
      _ = (|AF| + |AG|) * Real.exp ((|BF| + |BG|) * τ.im) := by ring

/-- Native weak forms are closed under scalar multiplication. -/
theorem nativeWeak_smul {d : ℕ} {k : ℤ} {ρ : Rep d} (c : ℂ) {F : Values d}
    (hF : NativeWeak k ρ F) : NativeWeak k ρ (c • F) := by
  rcases hF with ⟨hFd, hFc, hFg⟩
  refine ⟨fun j ↦ by
    -- Write scalar multiplication pointwise in the function-product form used by MDiff.mul.
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((fun _ : ℍ ↦ c) * fun τ ↦ F τ j)
    exact mdifferentiable_const.mul (hFd j), ?_, ?_⟩
  · intro γ τ
    simp only [Pi.smul_apply, hFc γ τ, Matrix.mulVec_smul, smul_comm c _]
  · intro j a b C hC
    obtain ⟨A, B, hF⟩ := hFg j a b C hC
    refine ⟨‖c‖ * |A|, |B|, fun τ ha hb hτ ↦ ?_⟩
    have him : 0 ≤ τ.im := le_of_lt τ.im_pos
    calc
      ‖(c • F) τ j‖ = ‖c‖ * ‖F τ j‖ := by rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
      _ ≤ ‖c‖ * (A * Real.exp (B * τ.im)) :=
        mul_le_mul_of_nonneg_left (hF τ ha hb hτ) (norm_nonneg c)
      _ ≤ ‖c‖ * (|A| * Real.exp (|B| * τ.im)) := by
        exact mul_le_mul_of_nonneg_left
          (exp_mul_le_abs_mul_exp him (le_abs_self B)) (norm_nonneg c)
      _ = (‖c‖ * |A|) * Real.exp (|B| * τ.im) := by ring

/-- The weak forms of weight `k` and representation `ρ` form a complex submodule. -/
theorem weakSpace_exists {d : ℕ} (k : ℤ) (ρ : Rep d) :
    ∃ W : Submodule ℂ (Values d), ExactWeakCarrier k ρ W := by
  let W : Submodule ℂ (Values d) := {
    carrier := {F | NativeWeak k ρ F}
    zero_mem' := nativeWeak_zero k ρ
    add_mem' := nativeWeak_add
    smul_mem' := nativeWeak_smul
  }
  exact ⟨W, fun F ↦ Iff.rfl⟩

end TauCeti.PrincipalPartsOfVectorValuedModularForms
