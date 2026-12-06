/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.DegreeOne
public import TauCeti.Geometry.Neuromanifold.MLP.Neuron

/-!
# Chow's theorem

A sign-valued function `f` on the cube `ι → ZMod 2` that has the sign of a real function `ℓ`
of degree at most `k` (Walsh coefficients vanishing at every set of more than `k` coordinates),
with `ℓ` nonzero on the cube, is determined by its Walsh coefficients at the sets of at most `k`
coordinates: every function with values in `[-1, 1]`, in particular every sign-valued function,
with the same such coefficients is `f`. By Plancherel's identity the averages of `f ℓ` and `g ℓ`
only see these coefficients, so they agree, while pointwise `g ℓ ≤ |ℓ| = f ℓ`, with equality only
where `g = f`.

For `k = 1` this applies to the functions computed by the single neuron `MLPSpec.neuron n`,
read in the `±1` encoding: `neuronSign θ x` is `1` where the output of the neuron at the
coordinates `walsh {i} x` is positive and `-1` elsewhere, including where the output is `0`.
Lowering the bias by less than the least positive value of the output on the cube removes its
zeros without changing `neuronSign θ`, so Chow's theorem in degree one applies: a linear
threshold function is determined among all functions with values in `[-1, 1]` by its mean and
its Walsh coefficients at the singletons.

## Main definitions

* `TauCeti.neuronSign θ`: the `±1`-valued function on the cube computed by the neuron with
  parameters `θ`, with output `0` read as `-1`.

## Main results

* `TauCeti.eq_of_walshCoeff_eq`: Chow's theorem in degree `k`.
* `TauCeti.eq_neuronSign_of_walshCoeff_eq`: Chow's theorem for the single neuron, whose output
  may vanish on the cube.

## References

* C. K. Chow, *On the characterization of threshold functions*, Proceedings of the Second
  Annual Symposium on Switching Circuit Theory and Logical Design (1961), 34–38.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 5.1: Theorem 5.1 (Chow's theorem) with the perturbation remark
  preceding it, and Theorem 5.8 with Exercise 5.9 (the degree-`k` version).
-/

public section

open Finset Filter Topology
open scoped BigOperators

namespace TauCeti

section Chow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Chow's theorem in degree `k`.** Let `f` be sign-valued with the sign of a function `ℓ`
of degree at most `k`, in the sense that `0 < f x * ℓ x` at every point. Then every function `g`
with values in `[-1, 1]` whose Walsh coefficients agree with those of `f` at all sets of at most
`k` coordinates is `f`. -/
theorem eq_of_walshCoeff_eq {k : ℕ} {f g ℓ : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, |g x| ≤ 1)
    (hℓ : ∀ S : Finset ι, k < #S → walshCoeff ℓ S = 0) (hfℓ : ∀ x, 0 < f x * ℓ x)
    (hfg : ∀ S : Finset ι, #S ≤ k → walshCoeff g S = walshCoeff f S) : g = f := by
  -- By Plancherel's identity, `g ℓ` and `f ℓ` have the same average.
  have hexp : 𝔼 x, g x * ℓ x = 𝔼 x, f x * ℓ x := by
    rw [expect_mul_eq_sum_walshCoeff, expect_mul_eq_sum_walshCoeff]
    refine sum_congr rfl fun S _ ↦ ?_
    rcases le_or_gt #S k with hS | hS
    · rw [hfg S hS]
    · simp [hℓ S hS]
  -- Pointwise, `g ℓ ≤ |ℓ| = f ℓ`.
  have hle (x) : g x * ℓ x ≤ f x * ℓ x := by
    have hfx : |f x| = 1 := by rcases hf x with h | h <;> simp [h]
    calc g x * ℓ x ≤ |g x| * |ℓ x| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |f x| * |ℓ x| := by rw [hfx]; gcongr; exact hg x
      _ = f x * ℓ x := by rw [← abs_mul, abs_of_pos (hfℓ x)]
  -- Equal averages of pointwise ordered functions force equality at every point.
  funext x
  have heq : g x * ℓ x = f x * ℓ x := by
    by_contra hne
    exact (expect_lt_expect (fun y _ ↦ hle y) ⟨x, mem_univ x, (hle x).lt_of_ne hne⟩).ne hexp
  refine mul_right_cancel₀ (fun h ↦ ?_) heq
  simpa [h] using hfℓ x

end Chow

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
  -- Choose `ε > 0` below every positive value of the output `ℓ` on the cube.
  obtain ⟨ε, hεℓ, hε⟩ : ∃ ε, (∀ x, 0 < ℓ x → ε < ℓ x) ∧ 0 < ε := by
    refine ((eventually_all.2 fun x ↦ ?_).and
      (self_mem_nhdsWithin (s := Set.Ioi 0) (a := (0 : ℝ)))).exists
    by_cases hx : 0 < ℓ x
    · exact (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds |>.mono fun _ h _ ↦ h
    · exact .of_forall fun _ h ↦ absurd h hx
  -- The output lowered by `ε` has degree at most one, no zero, and the sign of `neuronSign θ`.
  refine eq_of_walshCoeff_eq (ℓ := fun x ↦ ℓ x - ε) (neuronSign_eq_one_or_eq_neg_one θ) hg
    (fun S hS ↦ ?_) (fun x ↦ ?_) hgθ
  · simp only [hℓ, neuronOutput_eq_sum, add_sub_assoc]
    exact walshCoeff_sum_mul_walsh_singleton_add_eq_zero _ _ hS
  · rw [neuronSign_def]
    split_ifs with hx
    · linarith [hεℓ x hx]
    · linarith [not_lt.mp hx]

end Neuron

end TauCeti
