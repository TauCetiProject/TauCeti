/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Examples of viscosity solutions of a Hamilton–Jacobi equation

Worked cases of `TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity` for the equation
`−∂ₜu + |∂ₓu| = 0` on the strip `Ω = (0, 2) × ℝ`, in one space dimension. A covector `p` on `ℝ`
is read as the number `p 1`, so the Hamiltonian is `H(x, p) = |p 1|`.

* Solving the equation almost everywhere does not make a function a viscosity solution. The
  function `w(t, x) = min(0, |x| − (2 − t))` is Lipschitz (`lipschitzWith_kinkFun`) and satisfies
  `−∂ₜw + |∂ₓw| = 0` off the lines `x = 0` and `|x| = 2 − t`
  (`neg_timeFDeriv_kinkFun_add_absHamiltonian_eq_zero`), but it is not a viscosity supersolution
  (`not_isHamiltonJacobiViscositySupersolution_kinkFun`): at `(1, 0)` the test function
  `φ(t, x) = t − 2` touches it from below, with `∂ₜφ = 1` and `∂ₓφ = 0`, and `−1 + 0 < 0`.
* The affine function `u(t, x) = x − (2 − t)` is a classical, hence a viscosity, solution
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

open Set Filter
open scoped Topology

/-- The Hamiltonian `H(x, p) = |p|` in one space dimension, with the covector `p` read as the
number `p 1`. -/
def absHamiltonian (_x : ℝ) (p : ℝ →L[ℝ] ℝ) : ℝ :=
  |p 1|

theorem absHamiltonian_apply (x : ℝ) (p : ℝ →L[ℝ] ℝ) : absHamiltonian x p = |p 1| :=
  (rfl)

/-- The strip `(0, 2) × ℝ` of space-time. -/
def strip : Set (ℝ × ℝ) :=
  Ioo 0 2 ×ˢ univ

theorem isOpen_strip : IsOpen strip :=
  isOpen_Ioo.prod isOpen_univ

theorem mem_strip {z : ℝ × ℝ} : z ∈ strip ↔ z.1 ∈ Ioo 0 2 := by
  simp [strip]

/-- If `u` has derivative `L` at `z`, then `−∂ₜu + |∂ₓu|` at `z` is `−L(1, 0) + |L(0, 1)|`. -/
theorem neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt {u : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {z : ℝ × ℝ} (hu : HasFDerivAt u L z) :
    -timeFDeriv u z.1 z.2 + absHamiltonian z.2 (spatialFDeriv u z.2 z.1) =
      -L (1, 0) + |L (0, 1)| := by
  rw [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta, hu.fderiv, absHamiltonian_apply]
  simp

/-! ### A Lipschitz solution almost everywhere which is not a viscosity solution -/

/-- The function `w(t, x) = min(0, |x| − (2 − t))`. -/
def kinkFun (z : ℝ × ℝ) : ℝ :=
  min 0 (|z.2| - (2 - z.1))

theorem kinkFun_apply (z : ℝ × ℝ) : kinkFun z = min 0 (|z.2| - (2 - z.1)) :=
  (rfl)

theorem lipschitzWith_kinkFun : LipschitzWith 2 kinkFun := by
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  simp only [kinkFun_apply, Real.dist_eq, NNReal.coe_ofNat]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  have h1 : |z.1 - z'.1| ≤ dist z z' := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : |z.2 - z'.2| ≤ dist z z' := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have h3 := abs_abs_sub_abs_le_abs_sub z.2 z'.2
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  calc |(|z.2| - (2 - z.1)) - (|z'.2| - (2 - z'.1))|
      = |(|z.2| - |z'.2|) + (z.1 - z'.1)| := by ring_nf
    _ ≤ |(|z.2| - |z'.2|)| + |z.1 - z'.1| := abs_add_le _ _
    _ ≤ 2 * dist z z' := by linarith

/-- Off the lines `x = 0` and `|x| = 2 − t`, the function `w(t, x) = min(0, |x| − (2 − t))`
satisfies `−∂ₜw + |∂ₓw| = 0`. -/
theorem neg_timeFDeriv_kinkFun_add_absHamiltonian_eq_zero {z : ℝ × ℝ} (hx : z.2 ≠ 0)
    (hk : |z.2| ≠ 2 - z.1) :
    -timeFDeriv kinkFun z.1 z.2 + absHamiltonian z.2 (spatialFDeriv kinkFun z.2 z.1) = 0 := by
  have hc : Continuous fun z : ℝ × ℝ ↦ |z.2| - (2 - z.1) := by fun_prop
  rcases hk.lt_or_gt with hlt | hgt
  · -- where `|x| < 2 − t` the function is `|x| − (2 − t)`, with derivative `(1, sign x)`
    have heq : kinkFun =ᶠ[𝓝 z] fun z ↦ |z.2| - (2 - z.1) := by
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (sub_neg.mpr hlt)]
        with w hw using min_eq_right hw.le
    have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ |z.2| - (2 - z.1))
        ((SignType.sign z.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ -
          -ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      ((hasDerivAt_abs hx).hasFDerivAt.comp z hasFDerivAt_snd |>.congr_fderiv (by ext <;> simp))
        |>.sub (hasFDerivAt_fst.const_sub 2)
    rw [neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt (hd.congr_of_eventuallyEq heq)]
    rcases hx.lt_or_gt with hneg | hpos
    · simp [_root_.sign_neg hneg]
    · simp [sign_pos hpos]
  · -- where `|x| > 2 − t` the function vanishes
    have heq : kinkFun =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt (sub_pos.mpr hgt)]
        with w hw using min_eq_left hw.le
    rw [neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt
      ((hasFDerivAt_const 0 z).congr_of_eventuallyEq heq)]
    simp

/-- The function `w(t, x) = min(0, |x| − (2 − t))` is not a viscosity supersolution of
`−∂ₜw + |∂ₓw| = 0` on `(0, 2) × ℝ`: the test function `φ(t, x) = t − 2` touches it from below at
`(1, 0)`, where `−∂ₜφ + |∂ₓφ| = −1 < 0`. -/
theorem not_isHamiltonJacobiViscositySupersolution_kinkFun :
    ¬ IsHamiltonJacobiViscositySupersolution absHamiltonian strip kinkFun := by
  intro h
  have hφ : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) :=
    hasFDerivAt_fst.sub_const 2
  have h10 : kinkFun (1, 0) = -1 := by norm_num [kinkFun_apply]
  have hmin : IsLocalMinOn (fun z ↦ kinkFun z - (z.1 - 2)) strip (1, 0) := by
    refine IsMinOn.isLocalMinOn fun z hz ↦ ?_
    have ht := (mem_strip.mp hz).2
    have hz' : z.1 - 2 ≤ kinkFun z :=
      le_min (by linarith) (by linarith [abs_nonneg z.2])
    rw [mem_ofPred_eq]
    linarith
  have := h.zero_le (contDiff_fst.sub contDiff_const) (mem_strip.mpr (by norm_num)) hmin
  rw [neg_timeFDeriv_add_absHamiltonian_of_hasFDerivAt hφ] at this
  norm_num at this

/-! ### Classical solutions -/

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
