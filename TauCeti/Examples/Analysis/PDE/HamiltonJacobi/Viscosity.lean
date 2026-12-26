/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Examples of viscosity solutions of a Hamilton–Jacobi equation

Worked cases of `TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity` for the equation
`−∂ₜu + ‖Dₓu‖ = 0`.

* Solving the equation almost everywhere does not make a function a viscosity solution. On a real
  normed space `E`, the function `w(t, x) = min(0, ‖x‖ − (T − t))` is Lipschitz
  (`lipschitzWith_aeSolution`). If `E` is nontrivial, `w` satisfies `−∂ₜw + ‖Dₓw‖ = 0` wherever it
  is differentiable (`neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution`), hence almost everywhere if
  `E` is also finite-dimensional
  (`ae_differentiableAt_and_neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution`). But for `0 < T` it
  is not a viscosity supersolution on `(0, T) × E`
  (`not_isHamiltonJacobiViscositySupersolution_aeSolution`): at `(T / 2, 0)` the test function
  `φ(t, x) = t − T` touches it from below, with `∂ₜφ = 1` and `Dₓφ = 0`, and `−1 + 0 < 0`.
* In one space dimension, on the strip `Ω = (0, 2) × ℝ`, a covector `p` on `ℝ` is read as the
  number `p 1`, so the Hamiltonian is `H(x, p) = |p 1|`. The affine function
  `u(t, x) = x − (2 − t)` is a classical, hence a viscosity, solution
  (`isHamiltonJacobiViscositySolution_affine`), while `u(t, x) = x + (2 − t)` is not even a
  viscosity subsolution (`not_isHamiltonJacobiViscositySubsolution_affine`), since
  `−∂ₜu + |∂ₓu| = 2` there.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.2.
-/

public section

noncomputable section

namespace TauCeti.HamiltonJacobiViscosityExample

open Set Filter MeasureTheory
open scoped Topology

/-! ### A Lipschitz solution almost everywhere which is not a viscosity solution -/

section AeSolution

variable {E : Type*} [NormedAddCommGroup E] {T : ℝ}

/-- The function `w(t, x) = min(0, ‖x‖ − (T − t))` on `ℝ × E`. -/
def aeSolution (T : ℝ) (z : ℝ × E) : ℝ :=
  min 0 (‖z.2‖ - (T - z.1))

theorem aeSolution_def (z : ℝ × E) : aeSolution T z = min 0 (‖z.2‖ - (T - z.1)) :=
  (rfl)

/-- The function `w(t, x) = min(0, ‖x‖ − (T − t))` is `2`-Lipschitz. -/
theorem lipschitzWith_aeSolution : LipschitzWith 2 (aeSolution (E := E) T) := by
  have := ((lipschitzWith_one_norm.comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℝ × E → _))).sub
    ((LipschitzWith.const T).sub LipschitzWith.prod_fst)).const_min 0
  exact this.weaken (by norm_num)

variable [NormedSpace ℝ E]

/-- On a nontrivial space, the function `w(t, x) = min(0, ‖x‖ − (T − t))` satisfies
`−∂ₜw + ‖Dₓw‖ = 0` wherever it is differentiable. -/
theorem neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution [Nontrivial E] {z : ℝ × E}
    (hz : DifferentiableAt ℝ (aeSolution T) z) :
    -timeFDeriv (aeSolution T) z.1 z.2 + ‖spatialFDeriv (𝕜 := ℝ) (aeSolution T) z.2 z.1‖ = 0 := by
  rcases le_or_gt (T - z.1) ‖z.2‖ with h | h
  · -- `w` attains its maximum `0` at `z`, so its derivative vanishes there.
    have hmax : IsLocalMax (aeSolution T) z := Eventually.of_forall fun w ↦ by
      simp only [aeSolution_def, min_eq_left (sub_nonneg.2 h)]
      exact min_le_left _ _
    simp [spatialFDeriv_def, hmax.fderiv_eq_zero]
  -- Near `z`, `w` is `‖x‖ − (T − t)`, so the norm is differentiable at `z.2`, and its derivative
  -- there has norm `1`.
  have heq : aeSolution T =ᶠ[𝓝 z] fun w ↦ ‖w.2‖ - (T - w.1) := by
    have hc : Continuous fun w : ℝ × E ↦ ‖w.2‖ - (T - w.1) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (sub_neg.2 h)] with w hw
    exact min_eq_right hw.le
  have hN : DifferentiableAt ℝ (‖·‖) z.2 := by
    simpa using ((hz.congr_of_eventuallyEq heq.symm).comp z.2
      ((differentiableAt_const z.1).prodMk differentiableAt_id)).add_const (T - z.1)
  have hD : HasFDerivAt (fun w : ℝ × E ↦ ‖w.2‖ - (T - w.1)) _ z :=
    (hN.hasFDerivAt.comp z hasFDerivAt_snd).sub
      ((hasFDerivAt_const (𝕜 := ℝ) T z).sub hasFDerivAt_fst)
  rw [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta, heq.fderiv_eq, hD.fderiv]
  have hcomp : ((fderiv ℝ (‖·‖) z.2).comp (ContinuousLinearMap.snd ℝ ℝ _) -
      (0 - ContinuousLinearMap.fst ℝ ℝ _)).comp (ContinuousLinearMap.inr ℝ ℝ _) =
      fderiv ℝ (‖·‖) z.2 := by
    ext v
    simp
  rw [hcomp, norm_fderiv_norm hN]
  simp

/-- On a nontrivial finite-dimensional space, for every additive Haar measure `μ` on `ℝ × E`, the
function `w(t, x) = min(0, ‖x‖ − (T − t))` is differentiable and satisfies `−∂ₜw + ‖Dₓw‖ = 0` at
`μ`-almost every point. -/
theorem ae_differentiableAt_and_neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution [Nontrivial E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure (ℝ × E))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ (aeSolution T) z ∧
      -timeFDeriv (aeSolution T) z.1 z.2 + ‖spatialFDeriv (𝕜 := ℝ) (aeSolution T) z.2 z.1‖ = 0 :=
  lipschitzWith_aeSolution.ae_differentiableAt.mono fun _ hz ↦
    ⟨hz, neg_timeFDeriv_add_norm_spatialFDeriv_aeSolution hz⟩

/-- For `0 < T`, the function `w(t, x) = min(0, ‖x‖ − (T − t))` is not a viscosity supersolution of
`−∂ₜw + ‖Dₓw‖ = 0` on `(0, T) × E`: the test function `φ(t, x) = t − T` touches it from below at
`(T / 2, 0)`, where `−∂ₜφ + ‖Dₓφ‖ = −1 < 0`. -/
theorem not_isHamiltonJacobiViscositySupersolution_aeSolution (hT : 0 < T) :
    ¬ IsHamiltonJacobiViscositySupersolution (fun _ p ↦ ‖p‖) (Ioo 0 T ×ˢ univ)
      (aeSolution (E := E) T) := by
  intro h
  have hmin : IsMinOn (fun w ↦ aeSolution T w - (w.1 - T)) (Ioo 0 T ×ˢ univ)
      (T / 2, (0 : E)) := fun w hw ↦ by
    have := hw.1.2
    simp only [mem_ofPred_eq, aeSolution_def, norm_zero]
    rcases min_cases 0 (‖w.2‖ - (T - w.1)) with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
      rw [h₁] <;> rw [min_eq_right (by linarith)] <;> linarith [norm_nonneg w.2]
  have hle := h.zero_le (contDiff_fst.sub contDiff_const)
    ⟨⟨half_pos hT, half_lt_self hT⟩, mem_univ _⟩ hmin.isLocalMinOn
  norm_num [spatialFDeriv_def, fderiv_sub_const, fderiv_fst] at hle

end AeSolution

/-! ### Classical solutions in one space dimension -/

/-- The Hamiltonian `H(x, p) = |p|` in one space dimension, with the covector `p` read as the
number `p 1`. -/
def absHamiltonian (_x : ℝ) (p : ℝ →L[ℝ] ℝ) : ℝ :=
  |p 1|

@[simp]
theorem absHamiltonian_apply (x : ℝ) (p : ℝ →L[ℝ] ℝ) : absHamiltonian x p = |p 1| :=
  (rfl)

/-- The strip `(0, 2) × ℝ` of space-time. -/
def strip : Set (ℝ × ℝ) :=
  Ioo 0 2 ×ˢ univ

theorem isOpen_strip : IsOpen strip :=
  isOpen_Ioo.prod isOpen_univ

@[simp]
theorem mem_strip {z : ℝ × ℝ} : z ∈ strip ↔ z.1 ∈ Ioo 0 2 := by
  simp [strip]

/-- If `u` has derivative `L` at `z`, then `−∂ₜu + |∂ₓu|` at `z` is `−L(1, 0) + |L(0, 1)|`. -/
theorem neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt {u : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {z : ℝ × ℝ} (hu : HasFDerivAt u L z) :
    -timeFDeriv u z.1 z.2 + absHamiltonian z.2 (spatialFDeriv u z.2 z.1) =
      -L (1, 0) + |L (0, 1)| := by
  rw [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta, hu.fderiv, absHamiltonian_apply]
  simp

/-- The affine function `u(t, x) = x − (2 − t)` is a viscosity solution of `−∂ₜu + |∂ₓu| = 0` on
`(0, 2) × ℝ`, since it is a classical one. -/
theorem isHamiltonJacobiViscositySolution_affine :
    IsHamiltonJacobiViscositySolution absHamiltonian strip fun z ↦ z.2 - (2 - z.1) := by
  rw [isHamiltonJacobiViscositySolution_iff_of_contDiff isOpen_strip (by fun_prop)]
  intro z _
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 - (2 - z.1))
      (ContinuousLinearMap.snd ℝ ℝ ℝ - -ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_snd.sub (hasFDerivAt_fst.const_sub 2)
  rw [neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt hd]
  simp

/-- The affine function `u(t, x) = x + (2 − t)` is not a viscosity subsolution of
`−∂ₜu + |∂ₓu| = 0` on `(0, 2) × ℝ`: it is `C¹` and `−∂ₜu + |∂ₓu| = 2` everywhere. -/
theorem not_isHamiltonJacobiViscositySubsolution_affine :
    ¬ IsHamiltonJacobiViscositySubsolution absHamiltonian strip fun z ↦ z.2 + (2 - z.1) := by
  intro h
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 + (2 - z.1))
      (ContinuousLinearMap.snd ℝ ℝ ℝ + -ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) :=
    hasFDerivAt_snd.add (hasFDerivAt_fst.const_sub 2)
  have := h.neg_timeFDeriv_add_le_zero (z := (1, 0)) (by fun_prop) (mem_strip.mpr (by norm_num))
  rw [neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt hd] at this
  norm_num at this

end TauCeti.HamiltonJacobiViscosityExample
