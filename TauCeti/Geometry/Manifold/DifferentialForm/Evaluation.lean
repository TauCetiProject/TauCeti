/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Evaluation of differential forms on smooth vector fields

A smooth vector-valued form applied to a tuple of smooth fields gives a smooth function.
Bundling that function allows its derivatives to enter subsequent component calculations.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F]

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

section

variable (V : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

@[simp]
theorem evalFields_zero : evalFields (0 : SmoothForm I M F k) V = 0 := by
  ext x
  simp

@[simp]
theorem evalFields_add (η θ : SmoothForm I M F k) :
    evalFields (η + θ) V = evalFields η V + evalFields θ V := by
  ext x
  simp

@[simp]
theorem evalFields_neg (η : SmoothForm I M F k) :
    evalFields (-η) V = -evalFields η V := by
  ext x
  simp

@[simp]
theorem evalFields_smul (c : ℝ) (η : SmoothForm I M F k) :
    evalFields (c • η) V = c • evalFields η V := by
  ext x
  simp

end

variable (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

theorem evalFields_one (b : SmoothForm I M F 1) (x : M) :
    evalFields b ![X] x = b.val x ![X x] := by
  rw [evalFields_apply]
  congr 1
  exact (FinVec.map_eq (fun Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ Z x) ![X]).symm

theorem evalFields_two (η : SmoothForm I M F 2) (x : M) :
    evalFields η ![X, Y] x = η.val x ![X x, Y x] := by
  rw [evalFields_apply]
  congr 1
  exact (FinVec.map_eq (fun Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ Z x) ![X, Y]).symm

/-- Exchanging the two directions reverses the sign of a two-form component. -/
theorem evalFields_swap (η : SmoothForm I M F 2) :
    evalFields η ![X, Y] = -evalFields η ![Y, X] := by
  ext x
  rw [ContMDiffMap.coe_neg, Pi.neg_apply, evalFields_two, evalFields_two]
  exact (η.val x).apply_vecCons_swap (Y x) (X x)

@[simp]
theorem evalFields_self (η : SmoothForm I M F 2) :
    evalFields η ![X, X] = 0 := by
  ext x
  rw [evalFields_two]
  exact (η.val x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

end SmoothForm

end TauCeti
