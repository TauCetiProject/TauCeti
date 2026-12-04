/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Energy
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Checks for the energy identity

* Transport `∂ₜu + a ∂ₓu = 0` with constant `a`: the energy matrix vanishes, so the identity is
  `∂ₜ(u²) + a ∂ₓ(u²) = 2 u (∂ₜu + a ∂ₓu)`.
* Symmetry is needed in `∂ⱼ⟪Aʲu, u⟫ = ⟪(∂ⱼAʲ)u, u⟫ + 2⟪Aʲ∂ⱼu, u⟫`: for the constant Jordan block
  `A = [[0, 1], [0, 0]]` and `u(x) = (1, x)`, the left side is `∂ₓ(u₁u₂) = 1` while
  `2⟪A∂ₓu, u⟫ = 2`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.Examples

/-- Transport with constant speed `a`. -/
noncomputable def transportSystem (a : ℝ) : LinearSystem 1 1 :=
  ⟨fun _ _ ↦ 1, fun _ _ _ ↦ a • 1, fun _ _ ↦ 0⟩

/-- The time coefficient of transport is `1`. -/
@[simp] theorem transportSystem_A0 (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).A0 t x = 1 := by
  rw [transportSystem]

/-- The spatial coefficient of transport with speed `a` is `a • 1`. -/
@[simp] theorem transportSystem_A (a : ℝ) (j : Fin 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).A j t x = a • 1 := by
  rw [transportSystem]

/-- The zeroth-order coefficient of transport is `0`. -/
@[simp] theorem transportSystem_B (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).B t x = 0 := by
  rw [transportSystem]

/-- The energy matrix of transport with constant speed vanishes. -/
theorem transportSystem_energyMatrix (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).energyMatrix t x = 0 := by
  ext p q
  simp [LinearSystem.energyMatrix_def, transportSystem]

example (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
    (hut : DifferentiableAt ℝ (fun s ↦ u s x) t) (hux : DifferentiableAt ℝ (u t) x) :
    deriv (fun s ↦ u s x ⬝ᵥ u s x) t +
        fderiv ℝ (fun y ↦ a * (u t y ⬝ᵥ u t y)) x (EuclideanSpace.single 0 1) =
      2 * (u t x ⬝ᵥ (deriv (fun s ↦ u s x) t +
        a • fderiv ℝ (u t) x (EuclideanSpace.single 0 1))) := by
  have h := (transportSystem a).energy_identity (u := u) (t := t) (x := x)
    (fun _ _ ↦ by simp [transportSystem]) (fun _ _ _ ↦ by simp [transportSystem]) hut hux
    (by simp [transportSystem, isSymm_one]) (fun _ ↦ (isSymm_one.smul a))
  have h0 : (fun s ↦ u s x ⬝ᵥ ((transportSystem a).A0 s x *ᵥ u s x)) =
      fun s ↦ u s x ⬝ᵥ u s x :=
    funext fun s ↦ by rw [transportSystem, one_mulVec]
  have h1 : (fun y ↦ u t y ⬝ᵥ ((transportSystem a).A 0 t y *ᵥ u t y)) =
      fun y ↦ a * (u t y ⬝ᵥ u t y) :=
    funext fun y ↦ by rw [transportSystem, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Fin.sum_univ_one, h0, h1, transportSystem_energyMatrix, zero_mulVec, dotProduct_zero,
    zero_add] at h
  rw [h, LinearSystem.apply_def, Fin.sum_univ_one]
  simp only [transportSystem, one_mulVec, smul_mulVec, zero_mulVec, add_zero]

/-- The constant Jordan block `[[0, 1], [0, 0]]`. -/
def jordanBlock : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The vector field `u(x) = (1, x)` on the line. -/
noncomputable def jordanField (y : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ := ![1, y 0]

/-- The derivative of `u(x) = (1, x)` is `v ↦ (0, v)`. -/
theorem hasFDerivAt_jordanField (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt jordanField
      ((ContinuousLinearMap.pi ![0, EuclideanSpace.proj (0 : Fin 1)]) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] Fin 2 → ℝ) x := by
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · simpa [jordanField] using hasFDerivAt_const (1 : ℝ) x
  · simpa [jordanField] using (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x)

example (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ jordanField y ⬝ᵥ (jordanBlock *ᵥ jordanField y)) x
        (EuclideanSpace.single 0 1) = 1 ∧
      2 * (jordanField x ⬝ᵥ (jordanBlock *ᵥ
        fderiv ℝ jordanField x (EuclideanSpace.single 0 1))) = 2 := by
  have hq : (fun y ↦ jordanField y ⬝ᵥ (jordanBlock *ᵥ jordanField y)) =
      ⇑(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    ext y
    simp [jordanField, jordanBlock, dotProduct, Fin.sum_univ_two, mulVec]
  rw [hq, ContinuousLinearMap.fderiv, (hasFDerivAt_jordanField x).fderiv]
  constructor
  · simp
  · simp [jordanField, jordanBlock, dotProduct, Fin.sum_univ_two, mulVec]

end TauCeti.SymmetricHyperbolic.Examples
