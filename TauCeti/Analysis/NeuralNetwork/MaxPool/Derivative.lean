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
its window, a position where the window attains its maximum; an empty window, whose output is the
constant `0`, sends nothing. This file justifies that rule.

The forward derivative is a selection map. If each nonempty window `S k` has a unique largest
entry, at the position `σ k`, then each output agrees near `x` with its selected entry: the pool
of a nonempty window `S k` is the entry at `σ k`, and the pool of an empty window is `0`, on a
neighborhood of `x` that may depend on `k` (one neighborhood serves all outputs when there are
finitely many). Since the product topology is checked one output at a time, max pooling has the
continuous linear map `poolSelection S σ : y ↦ (k ↦ y (σ k))` (`0` on the empty windows) as its
Fréchet derivative at `x`. For finitely many outputs, backpropagation applies the transpose of
this map: the gradient at position `i` is the sum of the output gradients of the windows that
select `i`, so a position selected by several overlapping windows collects all their
contributions. At a tie the pool need not be differentiable (with one window `{0, 1}`, the pool
of `(t, 0)` is `max t 0`).

Ties are rare, and for finitely many input positions the rule is correct almost everywhere
whatever the tie-breaking: for any choice `σ x k` of a largest entry of `x` on each nonempty
window, with no measurability assumed, `poolSelection S (σ x)` is the derivative of max pooling
at Lebesgue-almost every `x : ι → ℝ`. This is because almost every such `x` has pairwise
distinct entries, and then every maximizer is strict.

## Main definitions

* `TauCeti.poolSelection S σ`: the continuous linear map `y ↦ (k ↦ y (σ k))` on nonempty windows,
  `0` on empty ones. When `σ k` is the unique maximizer of `x` on every nonempty window `S k`,
  its `0/1` matrix is the forward Jacobian of max pooling at `x`, and backpropagation applies its
  transpose.

## Main results

* `TauCeti.hasFDerivAt_maxPool`: if `σ k` is the unique maximizer of `x` on each nonempty window
  `S k`, then `maxPool S` has derivative `poolSelection S σ` at `x`.
* `TauCeti.ae_hasFDerivAt_maxPool`: for a finite input index type `ι` and every rule `σ` picking
  a maximizer in each nonempty window, `maxPool S` has derivative `poolSelection S (σ x)` at
  Lebesgue-almost every `x`.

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

open Asymptotics Filter MeasureTheory Topology

namespace TauCeti

variable {ι κ : Type*}

/-- The selection map of a choice `σ k` of one position per window: the continuous linear map
`y ↦ (k ↦ y (σ k))` on the nonempty windows `S k`, and `0` on the empty ones. When `σ k` is the
unique maximizer of `x` on each nonempty window `S k`, it is the derivative of `maxPool S` at `x`
(`TauCeti.hasFDerivAt_maxPool`). -/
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

/-- **Max pooling is differentiable off ties.** If on every nonempty window `S k` the position
`σ k ∈ S k` carries the unique largest entry of `x`, then `maxPool S` has the selection map
`poolSelection S σ` as its Fréchet derivative at `x`. Only the windows need to be finite: the
input and output index types are arbitrary, with the product topologies. -/
theorem hasFDerivAt_maxPool (S : κ → Finset ι) (x : ι → ℝ) (σ : κ → ι)
    (hσ : ∀ k, (S k).Nonempty → σ k ∈ S k ∧ ∀ i ∈ S k, i ≠ σ k → x i < x (σ k)) :
    HasFDerivAt (maxPool S) (poolSelection S σ) x := by
  -- It suffices to differentiate each output, which near `x` is the selected entry or `0`.
  rw [hasFDerivAt_iff_isLittleOTVS, isLittleOTVS_pi]
  intro k
  have hk : (maxPool S · k) =ᶠ[𝓝 x] (poolSelection S σ · k) := by
    by_cases hne : (S k).Nonempty
    · -- The finitely many strict inequalities on the window `S k` persist near `x`.
      have hev : ∀ᶠ y in 𝓝 x, ∀ i ∈ S k, i ≠ σ k → y i < y (σ k) :=
        (eventually_all_finset (S k)).2 fun i hi => by
          by_cases h : i = σ k
          · exact Eventually.of_forall fun _ hne' => (hne' h).elim
          · exact ((continuous_apply i).continuousAt.eventually_lt
              (continuous_apply (σ k)).continuousAt ((hσ k hne).2 i hi h)).mono fun _ hy _ => hy
      refine hev.mono fun y hy => ?_
      dsimp only
      rw [poolSelection_apply, ite_eq_left hne]
      refine maxPool_eq_of_forall_le (hσ k hne).1 fun i hi => ?_
      rcases eq_or_ne i (σ k) with rfl | h
      · exact le_rfl
      · exact (hy i hi h).le
    · refine Eventually.of_forall fun y => ?_
      dsimp only
      rw [poolSelection_apply, ite_eq_right hne]
      exact maxPool_of_eq_empty (Finset.not_nonempty_iff_eq_empty.1 hne)
  exact (((ContinuousLinearMap.proj k).comp (poolSelection S σ)).hasFDerivAt.congr_of_eventuallyEq
    hk).isLittleOTVS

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
