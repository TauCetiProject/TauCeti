/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Chow
public import TauCeti.Analysis.Fourier.BooleanCube.DegreeOne
public import TauCeti.Geometry.Neuromanifold.MLP.Neuron
import TauCeti.Data.Fintype.Lattice

/-!
# Chow's theorem for the single neuron

The single neuron `MLPSpec.neuron n`, read in the `±1` encoding, computes the function
`neuronSign θ`: `neuronSign θ x` is `1` where the output of the neuron at the coordinates
`walsh {i} x` is positive and `-1` elsewhere, including where the output is `0`. Lowering the bias
by less than the least positive value of the output on the cube removes its zeros without
changing `neuronSign θ`, so Chow's theorem in degree one (`TauCeti.eq_of_walshCoeff_eq`) applies:
a linear threshold function is determined among all functions with values in `[-1, 1]` by its
mean and its Walsh coefficients at the singletons.

## Main definitions

* `TauCeti.neuronSign θ`: the `±1`-valued function on the cube computed by the neuron with
  parameters `θ`, with output `0` read as `-1`.

## Main results

* `TauCeti.eq_neuronSign_of_walshCoeff_eq`: Chow's theorem for the single neuron, whose output
  may vanish on the cube.

## References

* C. K. Chow, *On the characterization of threshold functions*, Proceedings of the Second
  Annual Symposium on Switching Circuit Theory and Logical Design (1961), 34–38.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 5.1: Theorem 5.1 (Chow's theorem) with the perturbation remark
  preceding it.
-/

public section

open Finset

namespace TauCeti

section Neuron

open Neuromanifold Neuromanifold.MLPSpec

variable {n : ℕ}

/-- The `±1`-valued function on the cube computed by the single neuron with parameters `θ`:
`1` where the output at the coordinates `walsh {i} x` is positive, and `-1` elsewhere,
including where the output is `0`. -/
noncomputable def neuronSign (θ : (neuron n : MLPSpec ℝ 1).Parameters) (x : Fin n → ZMod 2) :
    ℝ :=
  if 0 < neuronOutput θ (fun i ↦ walsh {i} x) then 1 else -1

theorem neuronSign_def (θ : (neuron n : MLPSpec ℝ 1).Parameters) (x : Fin n → ZMod 2) :
    neuronSign θ x = if 0 < neuronOutput θ (fun i ↦ walsh {i} x) then 1 else -1 := (rfl)

/-- The neuron outputs `1` exactly where its output is positive. -/
@[simp]
theorem neuronSign_eq_one_iff {θ : (neuron n : MLPSpec ℝ 1).Parameters} {x : Fin n → ZMod 2} :
    neuronSign θ x = 1 ↔ 0 < neuronOutput θ (fun i ↦ walsh {i} x) := by
  rw [neuronSign_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- The neuron outputs `-1` exactly where its output is not positive. -/
@[simp]
theorem neuronSign_eq_neg_one_iff {θ : (neuron n : MLPSpec ℝ 1).Parameters}
    {x : Fin n → ZMod 2} :
    neuronSign θ x = -1 ↔ neuronOutput θ (fun i ↦ walsh {i} x) ≤ 0 := by
  rw [neuronSign_def]
  split_ifs with h
  · exact iff_of_false (by norm_num) h.not_ge
  · exact iff_of_true rfl (not_lt.mp h)

/-- Where the output of the neuron is positive, `neuronSign` is `1`. -/
theorem neuronSign_of_pos {θ : (neuron n : MLPSpec ℝ 1).Parameters} {x : Fin n → ZMod 2}
    (h : 0 < neuronOutput θ (fun i ↦ walsh {i} x)) : neuronSign θ x = 1 :=
  neuronSign_eq_one_iff.mpr h

/-- Where the output of the neuron is not positive, `neuronSign` is `-1`. -/
theorem neuronSign_of_nonpos {θ : (neuron n : MLPSpec ℝ 1).Parameters} {x : Fin n → ZMod 2}
    (h : neuronOutput θ (fun i ↦ walsh {i} x) ≤ 0) : neuronSign θ x = -1 :=
  neuronSign_eq_neg_one_iff.mpr h

/-- The function computed by a neuron is sign-valued. -/
theorem neuronSign_eq_one_or_eq_neg_one (θ : (neuron n : MLPSpec ℝ 1).Parameters)
    (x : Fin n → ZMod 2) : neuronSign θ x = 1 ∨ neuronSign θ x = -1 := by
  rw [neuronSign_def]
  split_ifs <;> simp

/-- **Chow's theorem for the single neuron.** A function `g` on the cube with values in
`[-1, 1]`, in particular a sign-valued one, whose mean and Walsh coefficients at the singletons
agree with those of the function `neuronSign θ` computed by a neuron is `neuronSign θ`. The
output of the neuron may vanish at points of the cube. -/
theorem eq_neuronSign_of_walshCoeff_eq (θ : (neuron n : MLPSpec ℝ 1).Parameters)
    {g : (Fin n → ZMod 2) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hgθ : ∀ S : Finset (Fin n), #S ≤ 1 → walshCoeff g S = walshCoeff (neuronSign θ) S) :
    g = neuronSign θ := by
  set ℓ : (Fin n → ZMod 2) → ℝ := fun x ↦ neuronOutput θ (fun i ↦ walsh {i} x) with hℓ
  -- Choose `c > 0` at most every positive value of the output `ℓ` on the cube.
  obtain ⟨c, hc, hcℓ⟩ := Finite.exists_pos_forall_le_of_pos ℓ
  -- The output lowered by `c / 2` has degree at most one, no zero, and the sign of `neuronSign θ`.
  refine eq_of_walshCoeff_eq (ℓ := fun x ↦ ℓ x - c / 2) (neuronSign_eq_one_or_eq_neg_one θ) hg
    (fun S hS ↦ ?_) (fun x ↦ ?_) hgθ
  · simp only [hℓ, neuronOutput_eq_sum, add_sub_assoc]
    exact walshCoeff_sum_mul_walsh_singleton_add_eq_zero _ _ hS
  · rcases lt_or_ge 0 (ℓ x) with hx | hx
    · rw [neuronSign_of_pos hx]
      linarith [hcℓ x hx]
    · rw [neuronSign_of_nonpos hx]
      linarith

end Neuron

end TauCeti
