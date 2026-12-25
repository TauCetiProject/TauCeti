/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Vector-valued weak modular forms

A vector-valued weak form has holomorphic components on the upper half-plane, transforms
under the full modular group and has at most exponential growth after slashing at every cusp.
Polynomials act by pointwise multiplication after evaluating at the modular invariant `j`.
-/

public noncomputable section

open Complex Matrix Polynomial
open scoped Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace TauCeti

/-- A vector-valued weak form of weight `w` for the matrix action `σ`: a function with holomorphic
components satisfying `F (γ • τ) = (cτ + d)ʷ σ(γ) F(τ)`, every component of which grows at most
exponentially at every cusp. -/
@[ext]
structure VectorWeakForm (d : ℕ) (w : ℤ) (σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ) where
  /-- The vector-valued function. -/
  toFun : ℍ → Fin d → ℂ
  /-- Every component is holomorphic on the upper half-plane. -/
  mdifferentiable_entry : ∀ i, MDiff fun τ ↦ toFun τ i
  /-- The weight-`w` transformation law for the matrix action `σ`. -/
  transform : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    toFun (γ • τ) = UpperHalfPlane.denom γ τ ^ w • (σ γ *ᵥ toFun τ)
  /-- Every component grows at most exponentially at every cusp. -/
  exists_isBigO_exp : ∀ (i : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
    ((fun τ ↦ toFun τ i) ∣[w] g) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-- Every component of a vector-valued weak form is a weak form for the trivial group. -/
theorem VectorWeakForm.isWeakForm_bot {d : ℕ} {w : ℤ} {σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ}
    (F : VectorWeakForm d w σ) (i : Fin d) : IsWeakForm ⊥ w fun τ ↦ F.toFun τ i :=
  ⟨F.mdifferentiable_entry i, fun g hg ↦ by rw [Subgroup.mem_bot.mp hg, SlashAction.slash_one],
    F.exists_isBigO_exp i⟩

namespace VectorWeakForm

variable {d : ℕ} {w : ℤ} {σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ} (F : VectorWeakForm d w σ)

instance : Zero (VectorWeakForm d w σ) where
  zero :=
    { toFun := 0
      mdifferentiable_entry := fun _ ↦ mdifferentiable_const
      transform := by simp
      exists_isBigO_exp := fun _ ↦ (isWeakForm_zero (Γ := ⊥)).exists_isBigO_exp }

instance : Add (VectorWeakForm d w σ) where
  add F G :=
    { toFun := F.toFun + G.toFun
      mdifferentiable_entry := fun i ↦ (F.mdifferentiable_entry i).add (G.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        simp only [Pi.add_apply, F.transform, G.transform, mulVec_add, smul_add]
      exists_isBigO_exp := fun i ↦
        ((F.isWeakForm_bot i).add (G.isWeakForm_bot i)).exists_isBigO_exp }

@[simp] theorem zero_toFun : (0 : VectorWeakForm d w σ).toFun = 0 := rfl

@[simp] theorem add_toFun (G : VectorWeakForm d w σ) : (F + G).toFun = F.toFun + G.toFun := rfl

instance : SMul ℕ (VectorWeakForm d w σ) where
  smul := nsmulRec

@[simp] theorem nsmul_toFun (n : ℕ) : (n • F).toFun = n • F.toFun := by
  induction n with
  | zero =>
      change (0 : VectorWeakForm d w σ).toFun = 0 • F.toFun
      simp only [zero_toFun, zero_nsmul]
  | succ n hn =>
      change (n • F + F).toFun = (n + 1) • F.toFun
      rw [add_toFun, hn, succ_nsmul]

instance : AddCommMonoid (VectorWeakForm d w σ) :=
  Function.Injective.addCommMonoid VectorWeakForm.toFun (fun _ _ ↦ VectorWeakForm.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ nsmul_toFun _ _)

instance : SMul ℂ[X] (VectorWeakForm d w σ) where
  smul P F :=
    { toFun := fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ
      mdifferentiable_entry := fun i ↦
        (Polynomial.mdifferentiable_aeval_j P).mul (F.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        rw [F.transform, ModularForm.j_smul_SL2Z, mulVec_smul, smul_comm]
      exists_isBigO_exp := fun i ↦ by
        have hslash (g : SL(2, ℤ)) :
            (fun τ : ℍ ↦ aeval (ModularForm.j τ) P) ∣[(0 : ℤ)] g =
              fun τ ↦ aeval (ModularForm.j τ) P := by
          rw [ModularForm.SL_slash_zero]
          funext τ
          simp only [ModularForm.j_smul_SL2Z]
        have hP : IsWeakForm ⊤ 0 fun τ : ℍ ↦ aeval (ModularForm.j τ) P := by
          refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr
            ⟨Polynomial.mdifferentiable_aeval_j P, fun g _ ↦ hslash g, fun g ↦
              ⟨1, one_pos, ?_, ?_⟩⟩
          · rw [hslash, Nat.cast_one]
            intro z
            exact congrArg (fun w ↦ aeval w P) (ModularForm.periodic_j_comp_ofComplex z)
          · rw [hslash, Nat.cast_one]
            exact Polynomial.meromorphicAt_cuspFunction_aeval_j P
        simpa only [zero_add, Pi.mul_def, Pi.smul_apply, smul_eq_mul] using
          ((hP.mono bot_le).mul (F.isWeakForm_bot i)).exists_isBigO_exp }

@[simp] theorem smul_toFun (P : ℂ[X]) :
    (P • F).toFun = fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ := rfl

instance : Module ℂ[X] (VectorWeakForm d w σ) where
  one_smul F := VectorWeakForm.ext <| by funext τ i; simp
  mul_smul P Q F := VectorWeakForm.ext <| by funext τ i; simp [map_mul, mul_assoc]
  smul_add P F G := VectorWeakForm.ext <| by funext τ i; simp [mul_add]
  smul_zero P := VectorWeakForm.ext <| by funext τ i; simp
  add_smul P Q F := VectorWeakForm.ext <| by funext τ i; simp [map_add, add_mul]
  zero_smul F := VectorWeakForm.ext <| by funext τ i; simp

/-- Complex scalar multiplication of vector-valued weak forms. -/
instance : SMul ℂ (VectorWeakForm d w σ) where
  smul c F := Polynomial.C c • F

@[simp] theorem complex_smul_toFun (c : ℂ) : (c • F).toFun = c • F.toFun := by
  funext τ
  change Polynomial.aeval (ModularForm.j τ) (Polynomial.C c) • F.toFun τ = c • F.toFun τ
  rw [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

instance : Module ℂ (VectorWeakForm d w σ) :=
  Module.compHom (VectorWeakForm d w σ) (Polynomial.C : ℂ →+* Polynomial ℂ)

end VectorWeakForm

end TauCeti
