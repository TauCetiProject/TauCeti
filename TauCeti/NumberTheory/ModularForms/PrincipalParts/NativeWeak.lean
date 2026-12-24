/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported

public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-! # Native weak forms and their actual-function carrier -/

noncomputable section

public section

open UpperHalfPlane Matrix
open scoped BigOperators MatrixGroups Manifold ModularForm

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
theorem NativeWeak.iff_fields {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d} :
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

/-- Every component of a native weak form has exponential growth on closed strips. -/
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

/-- Read membership in an exact actual weak carrier. -/
theorem ExactWeakCarrier.mem_iff {d : ℕ} {k : ℤ} {ρ : Rep d}
    {W : Submodule ℂ (Values d)} (hW : ExactWeakCarrier k ρ W) (F : Values d) :
    F ∈ W ↔ NativeWeak k ρ F := hW F

private theorem nativeWeak_zero {d : ℕ} (k : ℤ) (ρ : Rep d) :
    NativeWeak k ρ (0 : Values d) := by
  refine ⟨fun _ ↦ mdifferentiable_const, ?_, ?_⟩
  · intro γ τ
    simp
  · intro j a b C _hC
    exact ⟨0, 0, fun τ _ha _hb _hτ ↦ by simp⟩

private theorem nativeWeak_add {d : ℕ} {k : ℤ} {ρ : Rep d} {F G : Values d}
    (hF : NativeWeak k ρ F) (hG : NativeWeak k ρ G) : NativeWeak k ρ (F + G) := by
  rcases hF with ⟨hFd, hFc, hFg⟩
  rcases hG with ⟨hGd, hGc, hGg⟩
  refine ⟨fun j ↦ (hFd j).add (hGd j), ?_, ?_⟩
  · intro γ τ
    rw [Pi.add_apply, hFc γ τ, hGc γ τ]
    let a : ℂ := (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k
    let M : Matrix (Fin d) (Fin d) ℂ := ρ γ
    change a • (M *ᵥ F τ) + a • (M *ᵥ G τ) = a • (M *ᵥ (F τ + G τ))
    rw [Matrix.mulVec_add, smul_add]
  · intro j a b C hC
    obtain ⟨AF, BF, hF⟩ := hFg j a b C hC
    obtain ⟨AG, BG, hG⟩ := hGg j a b C hC
    refine ⟨|AF| + |AG|, |BF| + |BG|, fun τ ha hb hτ ↦ ?_⟩
    have him : 0 ≤ τ.im := le_of_lt τ.im_pos
    have hBF : BF * τ.im ≤ (|BF| + |BG|) * τ.im :=
      mul_le_mul_of_nonneg_right
        ((le_abs_self BF).trans (le_add_of_nonneg_right (abs_nonneg BG))) him
    have hBG : BG * τ.im ≤ (|BF| + |BG|) * τ.im :=
      mul_le_mul_of_nonneg_right
        ((le_abs_self BG).trans (le_add_of_nonneg_left (abs_nonneg BF))) him
    calc
      ‖(F + G) τ j‖ ≤ ‖F τ j‖ + ‖G τ j‖ := norm_add_le _ _
      _ ≤ AF * Real.exp (BF * τ.im) + AG * Real.exp (BG * τ.im) :=
        add_le_add (hF τ ha hb hτ) (hG τ ha hb hτ)
      _ ≤ |AF| * Real.exp ((|BF| + |BG|) * τ.im) +
          |AG| * Real.exp ((|BF| + |BG|) * τ.im) := by
        apply add_le_add
        · exact mul_le_mul (le_abs_self AF) (Real.exp_le_exp.mpr hBF)
            (Real.exp_pos _).le (abs_nonneg AF)
        · exact mul_le_mul (le_abs_self AG) (Real.exp_le_exp.mpr hBG)
            (Real.exp_pos _).le (abs_nonneg AG)
      _ = (|AF| + |AG|) * Real.exp ((|BF| + |BG|) * τ.im) := by ring

private theorem nativeWeak_smul {d : ℕ} {k : ℤ} {ρ : Rep d} (c : ℂ) {F : Values d}
    (hF : NativeWeak k ρ F) : NativeWeak k ρ (c • F) := by
  rcases hF with ⟨hFd, hFc, hFg⟩
  refine ⟨fun j ↦ by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((fun _ : ℍ ↦ c) * fun τ ↦ F τ j)
    exact mdifferentiable_const.mul (hFd j), ?_, ?_⟩
  · intro γ τ
    rw [Pi.smul_apply, hFc γ τ]
    let a : ℂ := (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k
    let M : Matrix (Fin d) (Fin d) ℂ := ρ γ
    change c • (a • (M *ᵥ F τ)) = a • (M *ᵥ (c • F τ))
    rw [Matrix.mulVec_smul]
    simp only [smul_smul]
    rw [mul_comm c]
  · intro j a b C hC
    obtain ⟨A, B, hF⟩ := hFg j a b C hC
    refine ⟨‖c‖ * |A|, |B|, fun τ ha hb hτ ↦ ?_⟩
    have him : 0 ≤ τ.im := le_of_lt τ.im_pos
    have hB : B * τ.im ≤ |B| * τ.im :=
      mul_le_mul_of_nonneg_right (le_abs_self B) him
    calc
      ‖(c • F) τ j‖ = ‖c‖ * ‖F τ j‖ := by
        change ‖c * F τ j‖ = _
        exact norm_mul c (F τ j)
      _ ≤ ‖c‖ * (A * Real.exp (B * τ.im)) :=
        mul_le_mul_of_nonneg_left (hF τ ha hb hτ) (norm_nonneg c)
      _ ≤ ‖c‖ * (|A| * Real.exp (|B| * τ.im)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (le_abs_self A) (Real.exp_le_exp.mpr hB)
            (Real.exp_pos _).le (abs_nonneg A)) (norm_nonneg c)
      _ = (‖c‖ * |A|) * Real.exp (|B| * τ.im) := by ring

/-- The actual weak-form dictionary is closed under the complex vector-space operations. -/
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
