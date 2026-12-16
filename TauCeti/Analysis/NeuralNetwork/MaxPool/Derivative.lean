/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.MaxPool.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Probability.Independence.InfinitePi

/-!
# The derivative of max pooling

Backpropagation through a max pooling layer sends the gradient of each output to one position of
its window, a position where the window attains its maximum. This file justifies that rule.

Off ties the rule is the derivative: if each nonempty window `S k` has a unique largest entry
`x (σ k)`, then near `x` the pool of every window is the entry at `σ k`, so max pooling agrees
with the continuous linear map `poolSelection S σ : y ↦ (k ↦ y (σ k))` and has it as its Fréchet
derivative at `x`. At a tie the pool need not be differentiable (with one window `{1, 2}`, the
pool of `(t, 0)` is `max t 0`).

Ties are rare, and the rule is correct almost everywhere whatever the tie-breaking: for any choice
`σ x k` of a largest entry of `x` on each nonempty window, with no measurability assumed,
`poolSelection S (σ x)` is the derivative of max pooling at Lebesgue-almost every `x`. This is
because almost every `x : ι → ℝ` has pairwise distinct entries, and then every maximizer is
strict.

## Main definitions

* `TauCeti.poolSelection S σ`: the continuous linear map `y ↦ (k ↦ y (σ k))` on nonempty windows,
  `0` on empty ones; the `0/1` selection matrix of backpropagation through max pooling.

## Main results

* `TauCeti.hasFDerivAt_maxPool`: off ties, `maxPool S` has derivative `poolSelection S σ` at `x`.
* `TauCeti.ae_hasFDerivAt_maxPool`: for every rule `σ` picking a maximizer in each nonempty
  window, `maxPool S` has derivative `poolSelection S (σ x)` at almost every `x`.

## References

* D. Bertoin, J. Bolte, S. Gerchinovitz and E. Pauwels, *Numerical influence of ReLU′(0) on
  backpropagation*, NeurIPS 2021, arXiv:2106.12915, Theorem 1 (§2.2): the corresponding
  statement for backpropagation through ReLU networks with any value of `ReLU′(0)`.

## Prior formalizations

* B. Koonce, *Verified Deep Learning with Lean 4* (repository brettkoonce/lean4-mlir), proves the
  derivative off ties for product windows of nonempty offset sets on `Fin` arrays
  (`LeanMlir/Proofs/Architectures/WindowMax.lean`, `Proofs.windowMax_flat_hasFDerivAt`).
* TorchLean (repository lean-dojo/TorchLean, `TorchLean/NN/Op/Pool.lean`) proves it for its
  strided, padded and dilated pooling windows (`TorchLean.Tensor.hasFDerivAt_pool`).
-/

public section

open Filter MeasureTheory Topology

namespace TauCeti

variable {ι κ : Type*}

/-- The selection map of a choice `σ k` of one position per window: the continuous linear map
`y ↦ (k ↦ y (σ k))` on the nonempty windows `S k`, and `0` on the empty ones. Off ties it is the
derivative of `maxPool S` (`TauCeti.hasFDerivAt_maxPool`). -/
noncomputable def poolSelection (S : κ → Finset ι) (σ : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    if (S k).Nonempty then ContinuousLinearMap.proj (σ k) else 0

@[simp]
theorem poolSelection_apply (S : κ → Finset ι) (σ : κ → ι) (y : ι → ℝ) (k : κ) :
    poolSelection S σ y k = if (S k).Nonempty then y (σ k) else 0 := by
  simp only [poolSelection, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

/-- If `σ k` is a largest position of `y` on each nonempty window `S k`, max pooling at `y` is the
selection map of `σ` applied to `y`. -/
theorem maxPool_eq_poolSelection {S : κ → Finset ι} {σ : κ → ι} {y : ι → ℝ}
    (h : ∀ k, (S k).Nonempty → σ k ∈ S k ∧ ∀ i ∈ S k, y i ≤ y (σ k)) :
    maxPool S y = poolSelection S σ y := by
  ext k
  rw [poolSelection_apply]
  split_ifs with hk
  · exact maxPool_eq_of_forall_le (h k hk).1 (h k hk).2
  · exact maxPool_of_eq_empty (Finset.not_nonempty_iff_eq_empty.1 hk)

variable [Finite κ]

/-- **Max pooling is differentiable off ties.** If on every nonempty window `S k` the position
`σ k ∈ S k` carries the unique largest entry of `x`, then `maxPool S` has the selection map
`poolSelection S σ` as its Fréchet derivative at `x`. -/
theorem hasFDerivAt_maxPool [Finite ι] (S : κ → Finset ι) (x : ι → ℝ) (σ : κ → ι)
    (hσ : ∀ k, (S k).Nonempty → σ k ∈ S k ∧ ∀ i ∈ S k, i ≠ σ k → x i < x (σ k)) :
    HasFDerivAt (maxPool S) (poolSelection S σ) x := by
  -- The finitely many strict inequalities persist near `x`.
  have hev : ∀ᶠ y in 𝓝 x, ∀ k i, (S k).Nonempty → i ∈ S k → i ≠ σ k → y i < y (σ k) := by
    refine eventually_all.2 fun k => eventually_all.2 fun i => ?_
    by_cases h : (S k).Nonempty ∧ i ∈ S k ∧ i ≠ σ k
    · exact ((continuous_apply i).continuousAt.eventually_lt (continuous_apply (σ k)).continuousAt
        ((hσ k h.1).2 i h.2.1 h.2.2)).mono fun y hy _ _ _ => hy
    · exact Eventually.of_forall fun y h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim
  -- There, max pooling is the selection map, a continuous linear map.
  refine (poolSelection S σ).hasFDerivAt.congr_of_eventuallyEq (hev.mono fun y hy => ?_)
  refine maxPool_eq_poolSelection fun k hk => ⟨(hσ k hk).1, fun i hi => ?_⟩
  rcases eq_or_ne i (σ k) with rfl | hne
  · exact le_rfl
  · exact (hy k i hk hi hne).le

/-- **Any tie-breaking rule gives the derivative almost everywhere.** Let `σ x k` be, for every
`x` and every nonempty window `S k`, some position of `S k` where `x` attains its maximum on
`S k`. Then for Lebesgue-almost every `x : ι → ℝ`, `maxPool S` has derivative
`poolSelection S (σ x)` at `x`. No measurability of `σ` is assumed. -/
theorem ae_hasFDerivAt_maxPool [Fintype ι] (S : κ → Finset ι) (σ : (ι → ℝ) → κ → ι)
    (hσ : ∀ x k, (S k).Nonempty → σ x k ∈ S k ∧ ∀ i ∈ S k, x i ≤ x (σ x k)) :
    ∀ᵐ x ∂(volume : Measure (ι → ℝ)), HasFDerivAt (maxPool S) (poolSelection S (σ x)) x := by
  -- Almost every `x` has pairwise distinct entries, and then every maximizer is strict.
  rw [volume_pi]
  filter_upwards [Probability.ae_injective_pi fun _ : ι => (volume : Measure ℝ)] with x hx
  exact hasFDerivAt_maxPool S x (σ x) fun k hk => ⟨(hσ x k hk).1, fun i hi hne =>
    ((hσ x k hk).2 i hi).lt_of_ne (hx.ne hne)⟩

end TauCeti
