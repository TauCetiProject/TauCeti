/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Evaluation of differential forms on smooth vector fields

A smooth vector-valued form applied to a tuple of smooth fields gives a smooth function.
Bundling that function allows its derivatives to enter subsequent component calculations.
For scalar functions, the alternating evaluation of the second exterior derivative gives
commutation of the directional derivatives in commuting directions.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace SmoothForm

variable {k : ℕ}

/-- The coefficient of a smooth form on an ordered tuple of smooth vector fields. -/
def evalFields (η : SmoothForm I M F k)
    (V : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ :=
  ⟨fun x ↦ η.val x (fun i ↦ V i x), fun x ↦
    (Trivial.contMDiffAt_mk_iff.mp ((η.contMDiff x).continuousAlternatingMap_bundle_apply
      (v := fun i y ↦ V i y) fun i ↦ (V i).contMDiff x)).2⟩

@[simp]
theorem evalFields_apply (η : SmoothForm I M F k)
    (V : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    evalFields η V x = η.val x (fun i ↦ V i x) :=
  (rfl)

variable (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

theorem evalFields_one (b : SmoothForm I M F 1) (x : M) :
    evalFields b ![X] x = b.val x ![X x] := by
  rw [evalFields_apply]
  congr 1
  funext i
  fin_cases i
  rfl

theorem evalFields_two (η : SmoothForm I M F 2) (x : M) :
    evalFields η ![X, Y] x = η.val x ![X x, Y x] := by
  rw [evalFields_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exchanging the two directions reverses the sign of a two-form component. -/
theorem evalFields_swap (η : SmoothForm I M F 2) :
    evalFields η ![X, Y] = -evalFields η ![Y, X] := by
  ext x
  rw [ContMDiffMap.coe_neg, Pi.neg_apply, evalFields_two, evalFields_two]
  exact (η.val x).apply_vecCons_swap (Y x) (X x)

end SmoothForm

/-- Smooth vector fields with vanishing Lie bracket induce commuting derivations. This
holds for every model with corners, with no completeness assumption on the model space. -/
theorem vectorFieldDerivation_comm_of_mlieBracket_eq_zero
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : ∀ x, mlieBracket I X Y x = 0)
    (f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation X (vectorFieldDerivation Y f) =
      vectorFieldDerivation Y (vectorFieldDerivation X f) := by
  let df := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  have he (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun y ↦ df.val y ![Z y]) = vectorFieldDerivation Z f := by
    funext y
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
    unfold df
    rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
  have hd : mextDeriv df.val = 0 := by
    unfold df
    rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  ext x
  have h := SmoothForm.mextDeriv_apply_one (φ := df)
    (X.contMDiff.mdifferentiable (by simp) x) (Y.contMDiff.mdifferentiable (by simp) x)
  rw [hd, Pi.zero_apply, zero_apply, he, he, hX,
    (df.val x).map_coord_zero 0 (Matrix.cons_val_zero _ _), sub_zero] at h
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  exact sub_eq_zero.mp h.symm

end TauCeti
