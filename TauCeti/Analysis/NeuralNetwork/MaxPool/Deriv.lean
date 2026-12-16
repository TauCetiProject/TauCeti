/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.MaxPool.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The derivative of max pooling

Backpropagation through a max-pooling layer sends the cotangent of each window to the position
that attains the maximum. This file justifies that rule. For a choice `σ : κ → ι` of one position
in each window, `TauCeti.poolSelection S σ` is the continuous linear map `y ↦ (k ↦ y (σ k))` on
nonempty windows (and `0` on empty ones), the 0/1 selection matrix of `σ`.

* Off ties, max pooling is differentiable: if `σ k` is the unique maximizer of `x` on every
  nonempty window `S k`, then the Fréchet derivative of `TauCeti.maxPool S` at `x` is
  `TauCeti.poolSelection S σ`.
* Every tie-breaking rule is correct almost everywhere: if `σ x k` is any maximizer of `x` on each
  nonempty window, with no measurability assumed on `σ`, then the selection map of `σ x` is the
  derivative of max pooling at Lebesgue-almost every `x`. Indeed the entries of almost every `x`
  are pairwise distinct, and then every maximizer is unique.

At a tie the derivative may not exist: on one window `{0, 1}`, max pooling along `(t, 0)` is
`max t 0`, which has no derivative at `t = 0`.

## Main definitions

* `TauCeti.poolSelection S σ`: the selection map of a choice `σ` of one position per window.

## Main results

* `TauCeti.maxPool_eq_poolSelection`: max pooling agrees with the selection map of any choice of
  maximizers.
* `TauCeti.hasFDerivAt_maxPool`: off ties, the derivative of max pooling is the selection map of
  the maximizers.
* `TauCeti.ae_hasFDerivAt_maxPool`: for any rule choosing maximizers, the selection map is the
  derivative of max pooling at almost every input.

## References

* D. Bertoin, J. Bolte, S. Gerchinovitz and E. Pauwels, *Numerical influence of ReLU′(0) on
  backpropagation*, NeurIPS 2021, Theorem 1: the analogous almost-everywhere statement for
  backpropagation through ReLU networks.

## Prior formalizations

* B. Koonce, *Verified Deep Learning with Lean 4* (repository brettkoonce/lean4-mlir), proves the
  derivative off ties for product windows on `Fin` arrays
  (`LeanMlir/Proofs/Architectures/WindowMax.lean`, `Proofs.windowMax_flat_hasFDerivAt`).
* TorchLean (repository lean-dojo/TorchLean, `TorchLean/NN/Op/Pool.lean`) proves it for strided,
  padded and dilated pooling windows (`TorchLean.Tensor.hasFDerivAt_pool`).
-/

public section

open Finset Filter MeasureTheory Topology

namespace TauCeti

variable {ι κ : Type*} (S : κ → Finset ι)

/-- The selection map of a choice `σ : κ → ι` of one position per window: `y ↦ (k ↦ y (σ k))` on
the nonempty windows of `S`, and `0` on the empty ones. -/
noncomputable def poolSelection (σ : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    if (S k).Nonempty then ContinuousLinearMap.proj (σ k) else 0

@[simp]
theorem poolSelection_apply (σ : κ → ι) (y : ι → ℝ) (k : κ) :
    poolSelection S σ y k = if (S k).Nonempty then y (σ k) else 0 := by
  unfold poolSelection
  split_ifs <;> simp [*]

/-- Max pooling of `x` is the selection map of any choice `σ` of a maximizer of `x` in each
nonempty window, applied to `x`. -/
theorem maxPool_eq_poolSelection {x : ι → ℝ} {σ : κ → ι}
    (hσ : ∀ k, (S k).Nonempty → σ k ∈ S k ∧ ∀ i ∈ S k, x i ≤ x (σ k)) :
    maxPool S x = poolSelection S σ x := by
  ext k
  rcases (S k).eq_empty_or_nonempty with hk | hk
  · simp [hk]
  · simp only [poolSelection_apply, hk, ite_true]
    exact maxPool_eq_of_forall_le (hσ k hk).1 (hσ k hk).2

variable [Finite κ]

/-- Off ties, max pooling is differentiable with the selection map as derivative: if `σ k` is the
unique maximizer of `x` on every nonempty window `S k`, then the derivative of `maxPool S` at `x`
is `poolSelection S σ`. -/
theorem hasFDerivAt_maxPool {x : ι → ℝ} {σ : κ → ι}
    (hσ : ∀ k, (S k).Nonempty → σ k ∈ S k ∧ ∀ i ∈ S k, i ≠ σ k → x i < x (σ k)) :
    HasFDerivAt (maxPool S) (poolSelection S σ) x := by
  -- The finitely many strict inequalities persist near `x`, where `maxPool S` is linear.
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, (S k).Nonempty → ∀ i ∈ S k, i ≠ σ k → y i < y (σ k) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : (S k).Nonempty
    · refine ((eventually_all_finset (S k)).2 fun i hi => ?_).mono fun y hy _ => hy
      by_cases hi' : i = σ k
      · exact Eventually.of_forall fun _ h => (h hi').elim
      · exact ((continuous_apply i).continuousAt.eventually_lt
          (continuous_apply (σ k)).continuousAt ((hσ k hk).2 i hi hi')).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  have heq : maxPool S =ᶠ[𝓝 x] poolSelection S σ :=
    hev.mono fun y hy => maxPool_eq_poolSelection S fun k hk => ⟨(hσ k hk).1, fun i hi =>
      (eq_or_ne i (σ k)).elim (fun h => h ▸ le_rfl) fun hi' => (hy k hk i hi hi').le⟩
  exact HasFDerivAt.congr_of_eventuallyEq (poolSelection S σ).hasFDerivAt heq

/-- Any tie-breaking rule gives the derivative of max pooling almost everywhere: if `σ x k` is a
maximizer of `x` on each nonempty window `S k`, then for Lebesgue-almost every `x` the derivative
of `maxPool S` at `x` is `poolSelection S (σ x)`. No measurability of `σ` is assumed. -/
theorem ae_hasFDerivAt_maxPool [Fintype ι] (σ : (ι → ℝ) → κ → ι)
    (hσ : ∀ x k, (S k).Nonempty → σ x k ∈ S k ∧ ∀ i ∈ S k, x i ≤ x (σ x k)) :
    ∀ᵐ x, HasFDerivAt (maxPool S) (poolSelection S (σ x)) x := by
  classical
  -- The entries of almost every `x` are pairwise distinct: for `i ≠ j` the hyperplane
  -- `{x | x i = x j}` is a proper subspace, hence Lebesgue-null.
  have hinj : ∀ᵐ x : ι → ℝ, ∀ i j, x i = x j → i = j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    let f : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i - LinearMap.proj j
    have hf : LinearMap.ker f ≠ ⊤ := fun h => by
      have := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : Pi.single i (1 : ℝ) ∈ LinearMap.ker f)
      simp [f, Ne.symm hij] at this
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule volume _ hf))
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    simp [f, hx.1]
  filter_upwards [hinj] with x hx
  exact hasFDerivAt_maxPool S fun k hk => ⟨(hσ x k hk).1, fun i hi hi' =>
    ((hσ x k hk).2 i hi).lt_of_ne fun h => hi' (hx _ _ h)⟩

end TauCeti
