/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Basic
public import TauCeti.Analysis.Real.AffineOffFinset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting the affine pieces of univariate ReLU networks

A ReLU network on `ℝ` with hidden widths `d 1, …, d (L - 1)` computes a function that is affine
off a set of fewer than `(d 1 + 1) ⋯ (d (L - 1) + 1)` points, so it has at most that many affine
pieces. Layer by layer, every unit of hidden layer `i` is affine off one common set `Bᵢ`. The
pre-activations of layer `i + 1` are linear combinations of these units, hence affine off `Bᵢ`,
and each of the `d (i + 1)` rectifiers adds at most one zero in each of the `Bᵢ.card + 1` open
intervals cut out by `Bᵢ`, so `B_(i+1).card + 1 ≤ (Bᵢ.card + 1) * (d (i + 1) + 1)`. The affine
output layer adds no breakpoint.

The induction is stated for an input curve `u : ℝ → ℝ^(d 0)` whose coordinates are affine off a
common finite set, which covers the restriction of a network on `ℝⁿ` to a line as well as the
univariate case.

## Main statements

* `TauCeti.exists_affineOffFinset_evalPrefix_reluSpec`: along such a curve, every prefix of a
  ReLU network is affine off one set whose size is controlled by the hidden widths below it.
* `TauCeti.exists_affineOffFinset_card_lt_prod`: a function `ℝ → ℝ` computed by a ReLU network
  of widths `d` is affine off a set of fewer than `∏ i ∈ hiddenLayers L, (d i + 1)` points.

## References

* Raman Arora, Amitabh Basu, Poorya Mianjy and Anirbit Mukherjee, *Understanding Deep Neural
  Networks with Rectified Linear Units*, ICLR 2018, Lemma D.5.
* Matus Telgarsky, *Deep learning theory lecture notes*, 2021, Lemma 5.1.
-/

public section

namespace TauCeti

open Matrix Neuromanifold

variable {L : ℕ}

/-- The hidden layers up to layer `i + 1` are those up to layer `i`, together with layer
`i + 1` when it is hidden; the product of `f` over them gains the factor `f (i + 1)` exactly
then. -/
private theorem prod_hiddenLayers_filter_le_succ (f : Fin (L + 1) → ℕ) (i : Fin L) :
    ∏ j ∈ (hiddenLayers L).filter (· ≤ i.succ), f j =
      (if i.val + 1 < L then f i.succ else 1) *
        ∏ j ∈ (hiddenLayers L).filter (· ≤ i.castSucc), f j := by
  split_ifs with h
  · have hsplit : (hiddenLayers L).filter (· ≤ i.succ) =
        insert i.succ ((hiddenLayers L).filter (· ≤ i.castSucc)) := by
      ext j
      simp only [Finset.mem_filter, mem_hiddenLayers, Finset.mem_insert, ne_eq, Fin.ext_iff,
        Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last]
      omega
    rw [hsplit, Finset.prod_insert (by simp [Fin.le_iff_val_le_val])]
  · rw [one_mul]
    congr 1
    ext j
    simp only [Finset.mem_filter, mem_hiddenLayers, ne_eq, Fin.ext_iff, Fin.le_iff_val_le_val,
      Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last]
    omega

variable {d : Fin (L + 1) → ℕ}

/-- Along a curve `u` whose input coordinates are affine off `s`, every unit of prefix `i` of a
ReLU network is affine off one set `B ⊇ s`, where `B.card + 1` is at most `s.card + 1` times the
product of `d j + 1` over the hidden layers `j ≤ i`. -/
theorem exists_affineOffFinset_evalPrefix_reluSpec (θ : (reluSpec d).Parameters)
    {u : ℝ → Fin (d 0) → ℝ} {s : Finset ℝ} (hu : ∀ j, AffineOffFinset (fun t => u t j) s)
    (i : Fin (L + 1)) :
    ∃ B : Finset ℝ, s ⊆ B ∧
      B.card + 1 ≤ (s.card + 1) * ∏ j ∈ (hiddenLayers L).filter (· ≤ i), (d j + 1) ∧
      ∀ k, AffineOffFinset (fun t => (reluSpec d).evalPrefix θ (u t) i k) B := by
  classical
  induction i using Fin.induction with
  | zero =>
    have hempty : (hiddenLayers L).filter (· ≤ 0) = ∅ :=
      Finset.filter_false_of_mem fun j hj hj0 =>
        (mem_hiddenLayers.1 hj).1 (le_antisymm hj0 (Fin.zero_le j))
    have hzero (t : ℝ) : (reluSpec d).evalPrefix θ (u t) 0 = u t := MLPSpec.evalPrefix_zero ..
    refine ⟨s, subset_rfl, by rw [hempty, Finset.prod_empty, mul_one], fun k => ?_⟩
    simp only [hzero]
    exact hu k
  | succ i ih =>
    obtain ⟨B, hsB, hB, hk⟩ := ih
    -- The pre-activations of layer `i + 1` are affine combinations of the units of layer `i`.
    have hpre (k : Fin (d i.succ)) : AffineOffFinset (fun t =>
        ((θ i).1 *ᵥ (reluSpec d).evalPrefix θ (u t) i.castSucc) k + (θ i).2 k) B := by
      simp only [Matrix.mulVec, dotProduct]
      exact (AffineOffFinset.sum _ fun j _ => (hk j).const_mul _).add_const _
    have hsucc (t : ℝ) : (reluSpec d).evalPrefix θ (u t) i.succ = fun k =>
        (reluSpec d).layerActivation i
          (((θ i).1 *ᵥ (reluSpec d).evalPrefix θ (u t) i.castSucc) k + (θ i).2 k) :=
      MLPSpec.evalPrefix_succ ..
    rw [prod_hiddenLayers_filter_le_succ]
    by_cases h : i.val + 1 < L
    · -- A hidden layer: each rectifier adds at most `B.card + 1` zeros of its pre-activation.
      simp only [h, ↓reduceIte]
      choose v hv using fun k => (hpre k).exists_card_le_max_zero
      refine ⟨B ∪ Finset.univ.biUnion v, hsB.trans Finset.subset_union_left, ?_, fun k => ?_⟩
      · have hv_card : ∑ k, (v k).card ≤ d i.succ * (B.card + 1) := by
          simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hv k).1
        have hcard : (B ∪ Finset.univ.biUnion v).card ≤ B.card + d i.succ * (B.card + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left
            (Finset.card_biUnion_le.trans hv_card) _)
        have hmul := Nat.mul_le_mul_right (d i.succ + 1) hB
        nlinarith
      · simp only [hsucc, MLPSpec.layerActivation_of_lt _ _ h,
          reluSpec_activation]
        exact (hv k).2.2.mono (Finset.union_subset_union_right
          (Finset.subset_biUnion_of_mem v (Finset.mem_univ k)))
    · -- The output layer applies the identity and adds no breakpoint.
      simp only [h, ↓reduceIte, one_mul]
      refine ⟨B, hsB, hB, fun k => ?_⟩
      simp only [hsucc, MLPSpec.layerActivation_of_val_add_one_eq _ _
        (by omega : i.val + 1 = L), id]
      exact hpre k

/-- A function `g : ℝ → ℝ` computed by a ReLU network of widths `d` is affine off a set of fewer
than `∏ i ∈ hiddenLayers L, (d i + 1)` points. So `g` has at most `(d 1 + 1) ⋯ (d (L - 1) + 1)`
affine pieces. -/
theorem exists_affineOffFinset_card_lt_prod {g : ℝ → ℝ}
    (hg : ReLUNetComputes d fun x : Fin 1 → ℝ => g (x 0)) :
    ∃ s : Finset ℝ, AffineOffFinset g s ∧ s.card < ∏ i ∈ hiddenLayers L, (d i + 1) := by
  obtain ⟨hin, hout, θ, hθ⟩ := hg
  have hu : ∀ _ : Fin (d 0), AffineOffFinset (fun t : ℝ => t) ∅ := fun _ => by
    simpa using AffineOffFinset.affine 1 0 ∅
  obtain ⟨B, -, hB, hk⟩ := exists_affineOffFinset_evalPrefix_reluSpec θ hu (Fin.last L)
  have hlast : (hiddenLayers L).filter (· ≤ Fin.last L) = hiddenLayers L :=
    Finset.filter_true_of_mem fun j _ => Fin.le_last j
  refine ⟨B, ?_, Nat.lt_of_add_one_le (by simpa [hlast] using hB)⟩
  have hg : g = fun t => (reluSpec d).evalPrefix θ (fun _ => t) (Fin.last L)
      (Fin.cast hout.symm 0) :=
    funext fun t => by simpa [MLPSpec.realize_def, Function.comp_def] using (hθ fun _ => t).symm
  rw [hg]
  exact hk _

end TauCeti
