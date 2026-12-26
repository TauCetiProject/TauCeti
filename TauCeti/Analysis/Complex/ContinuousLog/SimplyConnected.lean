/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Continuous logarithms on a simply connected space, normalized by `2πi`

A continuous nowhere zero complex function `u` on a simply connected, locally path connected space
has the form `u = exp (2πi f)` with `f` continuous
(`Continuous.exists_continuous_exp_two_pi_mul_I_eq`), and on a preconnected space `f` is unique up
to an integer constant (`Continuous.exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq`). These are
global forms of Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` and of
`TauCeti.exists_int_forall_eq_add_of_exp_eq`, in the normalization in which the ambiguity of the
logarithm is an integer. The logarithm of an entire function on a complex normed space is entire
(`Differentiable.exists_differentiable_exp_two_pi_mul_I_eq`).

## Main results

* `Continuous.exists_continuous_exp_two_pi_mul_I_eq`: existence of the logarithm.
* `Continuous.exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq`: its uniqueness up to an integer.
* `Differentiable.exists_differentiable_exp_two_pi_mul_I_eq`: an entire function without zeros on a
  complex normed space has an entire logarithm.
-/

public section

open Complex
open scoped Real

namespace Continuous

variable {X : Type*} [TopologicalSpace X]

/-- A continuous nowhere zero complex function on a simply connected, locally path connected space
has a continuous logarithm, normalized as `exp (2πi f)`. -/
theorem exists_continuous_exp_two_pi_mul_I_eq [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {u : X → ℂ} (hu : Continuous u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ f : X → ℂ, Continuous f ∧ ∀ x, exp (2 * π * I * f x) = u x := by
  obtain ⟨g, hg, hgu⟩ := exists_continuousOn_eqOn_exp_comp
    (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace isOpen_univ
    hu.continuousOn (by simpa using hu₀)
  refine ⟨fun x ↦ (2 * π * I)⁻¹ * g x, continuous_const.mul (continuousOn_univ.1 hg), fun x ↦ ?_⟩
  rw [mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact hgu (Set.mem_univ x)

/-- Two continuous functions on a preconnected space with the same exponential `exp (2πi f)` differ
by an integer. -/
theorem exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq [PreconnectedSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, exp (2 * π * I * f x) = exp (2 * π * I * g x)) : ∃ n : ℤ, ∀ x, g x = f x + n := by
  obtain ⟨n, hn⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq (u := fun x ↦ 2 * π * I * f x)
    (v := fun x ↦ 2 * π * I * g x) (by fun_prop) (by fun_prop) h
  refine ⟨n, fun x ↦ mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
  rw [hn x]
  ring

end Continuous

/-- An entire function without zeros on a complex normed space has an entire logarithm, normalized
as `exp (2πi f)`. -/
theorem Differentiable.exists_differentiable_exp_two_pi_mul_I_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {u : V → ℂ} (hu : Differentiable ℂ u) (hu₀ : ∀ z, u z ≠ 0) :
    ∃ f : V → ℂ, Differentiable ℂ f ∧ ∀ z, exp (2 * π * I * f z) = u z := by
  have : NormedSpace ℝ V := .restrictScalars ℝ ℂ V
  obtain ⟨f, hf, hfu⟩ := hu.continuous.exists_continuous_exp_two_pi_mul_I_eq hu₀
  refine ⟨f, fun z ↦ ?_, hfu⟩
  have h := TauCeti.differentiableAt_of_continuousOn_exp_comp isOpen_univ
    (L := fun z ↦ 2 * π * I * f z) (by fun_prop) (fun z _ ↦ hfu z) hu.differentiableOn
    (Set.mem_univ z)
  simpa only [inv_mul_cancel_left₀ two_pi_I_ne_zero] using h.const_mul (2 * π * I)⁻¹
