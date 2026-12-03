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
* Constant symmetric coefficients with `B = 0` and `F = 0`: the energy matrix vanishes, and the
  integrated energy identity shows that `∫ ⟪A⁰u, u⟫` is conserved by every classical solution
  vanishing outside a fixed ball.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.Examples

/-- Transport with constant speed `a`. -/
noncomputable def transportSystem (a : ℝ) : LinearSystem 1 1 :=
  ⟨fun _ _ ↦ 1, fun _ _ _ ↦ a • 1, fun _ _ ↦ 0⟩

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

/-- The system with constant coefficients `A⁰` and `Aʲ` and no zeroth-order term. -/
def constSystem {n N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    LinearSystem n N :=
  ⟨fun _ _ ↦ A0, fun j _ _ ↦ A j, fun _ _ ↦ 0⟩

/-- The energy matrix of a system with constant coefficients and no zeroth-order term vanishes. -/
theorem constSystem_energyMatrix {n N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℝ)
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (constSystem A0 A).energyMatrix t x = 0 := by
  ext p q
  simp [LinearSystem.energyMatrix_def, constSystem]

/-- For constant symmetric coefficients, `B = 0` and `F = 0`, the energy `∫ ⟪A⁰u, u⟫` of a classical
solution vanishing outside a fixed ball is conserved. -/
theorem constSystem_integral_dotProduct_A0_eq {n N : ℕ} {A0 : Matrix (Fin N) (Fin N) ℝ}
    {A : Fin n → Matrix (Fin N) (Fin N) ℝ} (hA0 : A0.IsSymm) (hA : ∀ j, (A j).IsSymm)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {T R : ℝ}
    (hu : (constSystem A0 A).IsClassicalSolution 0 T u)
    (hR : ∀ s ∈ Set.Icc 0 T, ∀ x, R < ‖x‖ → u s x = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ x, u t x ⬝ᵥ (A0 *ᵥ u t x) = ∫ x, u 0 x ⬝ᵥ (A0 *ᵥ u 0 x) := by
  have h := hu.integral_dotProduct_A0_sub_eq (by simpa [constSystem] using contDiff_const)
    (fun j _ _ ↦ by simpa [constSystem] using contDiff_const) (fun _ _ _ ↦ hA0)
    (fun j _ _ _ ↦ hA j) hR ht
  simp only [constSystem_energyMatrix] at h
  simpa [constSystem, sub_eq_zero] using h

end TauCeti.SymmetricHyperbolic.Examples
