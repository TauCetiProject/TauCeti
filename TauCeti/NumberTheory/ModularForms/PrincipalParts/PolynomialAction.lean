/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.Slash
public import TauCeti.NumberTheory.ModularForms.WeakForm.LevelOne

/-!
# Polynomial action on vector-valued weak modular forms

The canonical space `vectorWeakForms k ρ` is a module over `ℂ[X]`, with `X` acting by
pointwise multiplication by `j`. Scalar weak forms act on vector-valued weak forms, adding their
weight while preserving holomorphy, covariance and exponential bounds on every vertical
half-strip of positive height.
-/

public noncomputable section

open Complex Matrix Polynomial
open scoped Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k r : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}

/-- Scalar multiplication by a weak form adds its weight to a vector-valued weak form. -/
theorem IsVectorWeakForm.smul_of_isWeakForm {F : ℍ → ι → ℂ} (hF : IsVectorWeakForm k ρ F)
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ r f) :
    IsVectorWeakForm (r + k) ρ fun τ ↦ f τ • F τ where
  mdifferentiable i := hf.mdifferentiable.mul (hF.mdifferentiable i)
  slash_eq γ i := by
    funext τ
    simpa only [Pi.smul_apply] using
      VectorValuedModularForm.smul_slash_eq_mulVec τ
        (congrFun (hf.slash_eq γ (Subgroup.mem_top γ)) τ)
        (fun i ↦ congrFun (hF.slash_eq γ i) τ) i
  exists_bound i a b c hc := by
    obtain ⟨B, hB⟩ := hf.exists_isBigO_exp 1
    rw [SlashAction.slash_one] at hB
    obtain ⟨A, hA⟩ := UpperHalfPlane.exists_bound_of_isBigO_exp
      hf.mdifferentiable.continuous hB a b c hc
    obtain ⟨C, D, hC⟩ := hF.exists_bound i a b c hc
    refine ⟨|A| * |C|, B + D, fun τ ha hb hτ ↦ ?_⟩
    calc ‖(f τ • F τ) i‖ = ‖f τ‖ * ‖F τ i‖ := norm_mul _ _
      _ ≤ (|A| * Real.exp (B * τ.im)) * (|C| * Real.exp (D * τ.im)) := by
        gcongr
        · exact (hA τ ha hb hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        · exact (hC τ ha hb hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
      _ = |A| * |C| * Real.exp ((B + D) * τ.im) := by
        rw [add_mul, Real.exp_add]
        ring

/-- Polynomials act on the canonical weak-form space by evaluation at `j`. -/
instance : SMul ℂ[X] (vectorWeakForms k ρ) where
  smul P F := ⟨fun τ ↦ aeval (ModularForm.j τ) P • F.val τ,
    mem_vectorWeakForms_iff.mpr <| by
      simpa only [zero_add] using
        IsVectorWeakForm.smul_of_isWeakForm (r := 0) (mem_vectorWeakForms_iff.mp F.property)
          (by simpa only [Polynomial.aeval_pi_apply] using isWeakForm_j.aeval P)⟩

/-- The polynomial action on weak forms evaluates the polynomial at `j`. -/
@[simp]
theorem coe_smul_polynomial (P : ℂ[X]) (F : vectorWeakForms k ρ) :
    (↑(P • F) : ℍ → ι → ℂ) = fun τ ↦ aeval (ModularForm.j τ) P • F.val τ := rfl

/-- The polynomial module structure on the existing complex vector space of weak forms. -/
instance : Module ℂ[X] (vectorWeakForms k ρ) where
  one_smul F := Subtype.ext <| by funext τ i; simp
  mul_smul P Q F := Subtype.ext <| by funext τ i; simp [map_mul, mul_assoc]
  smul_add P F G := Subtype.ext <| by funext τ i; simp [mul_add]
  smul_zero P := Subtype.ext <| by funext τ i; simp
  add_smul P Q F := Subtype.ext <| by funext τ i; simp [map_add, add_mul]
  zero_smul F := Subtype.ext <| by funext τ i; simp

/-- Constant polynomials act through the canonical complex scalar action. -/
@[simp]
theorem C_smul (c : ℂ) (F : vectorWeakForms k ρ) : Polynomial.C c • F = c • F :=
  Subtype.ext <| by funext τ i; simp

/-- The complex and polynomial actions on weak forms form a scalar tower. -/
instance : IsScalarTower ℂ ℂ[X] (vectorWeakForms k ρ) where
  smul_assoc c P F := by
    rw [Polynomial.smul_eq_C_mul, mul_smul, C_smul]

end TauCeti.PrincipalPartsOfVectorValuedModularForms
