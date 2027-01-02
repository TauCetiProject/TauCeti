/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Affine and linear combinations with weights of prescribed sum

In a module `V` over a ring `k`, the `vectorSpan` of a finite set `s` consists of the linear
combinations `∑ x ∈ s, w x • x` whose weights sum to `0`. Mathlib's
`mem_vectorSpan_iff_eq_weightedVSub` gives the same description for an indexed family of points of
an affine space, with weights on a finite subset of the index type; the form here takes the
weights as a function on `V` and sums over `s` itself, as needed to compare the weights of
combinations over a finite set and over a subset of it.

For a combination that lies in an additive subgroup containing `s`, given as a submodule over `ℤ`,
the weights can be changed by integers so that their sum, if it is an integer, becomes any other
integer.

In an affine space, an affine combination of affine combinations of the same points is an affine
combination of these points, with the averaged weights. As an identity of Mathlib's
`Finset.affineCombination` this holds for all weights, whatever their sums.

## Main statements

* `Finset.affineCombination_affineCombination`: the affine combination with weights `w i` of the
  affine combinations with weights `W i j` has the weights `∑ i, w i * W i j`.
* `TauCeti.mem_vectorSpan_finset_iff`: a vector lies in `vectorSpan k s` exactly when it is
  `∑ x ∈ s, w x • x` for weights `w` with `∑ x ∈ s, w x = 0`.
* `Submodule.exists_sum_eq_intCast`: the integer sum of the weights of a combination in
  `L : Submodule ℤ V` can be changed to any other integer by adding integers to the weights.
-/

public section

/-- **Affine combinations of affine combinations.** The affine combination with weights `w i` of the
points `∑ j, W i j • p j` is the affine combination of the points `p j` with weights
`∑ i, w i * W i j`. The weights need not have sum `1`, since all these combinations are formed from
the same base point. -/
theorem Finset.affineCombination_affineCombination {k V P ι κ : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] (s : Finset ι) (t : Finset κ) (p : κ → P) (w : ι → k)
    (W : ι → κ → k) :
    s.affineCombination k (fun i ↦ t.affineCombination k p (W i)) w =
      t.affineCombination k p (fun j ↦ ∑ i ∈ s, w i * W i j) := by
  simp only [affineCombination_apply, weightedVSubOfPoint_apply, vadd_vsub, smul_sum, sum_smul,
    mul_smul]
  rw [sum_comm]

namespace TauCeti

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- A vector lies in the `vectorSpan` of a finite set `s` of a module exactly when it is a linear
combination `∑ x ∈ s, w x • x` of the points of `s` whose weights sum to `0`. -/
theorem mem_vectorSpan_finset_iff {s : Finset V} {v : V} :
    v ∈ vectorSpan k (s : Set V) ↔ ∃ w : V → k, ∑ x ∈ s, w x = 0 ∧ ∑ x ∈ s, w x • x = v := by
  classical
  constructor
  · intro hv
    rw [vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      refine ⟨Pi.single p 1 - Pi.single q 1, ?_, ?_⟩ <;>
        simp [Pi.single_apply, sub_smul, Finset.sum_sub_distrib, Finset.mem_coe.1 hp,
          Finset.mem_coe.1 hq]
    | zero => exact ⟨0, by simp, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨w₁, hw₁, rfl⟩ := h₁
      obtain ⟨w₂, hw₂, rfl⟩ := h₂
      exact ⟨w₁ + w₂, by simp [Finset.sum_add_distrib, hw₁, hw₂],
        by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul c _ _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨c • w, by simp [← Finset.mul_sum, hw], by simp [mul_smul, Finset.smul_sum]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain rfl | ⟨p, hp⟩ := s.eq_empty_or_nonempty
    · simp
    -- Subtracting `(∑ x ∈ s, w x) • p = 0` writes the sum through the differences `x - p`.
    have h : ∑ x ∈ s, w x • x = ∑ x ∈ s, w x • (x -ᵥ p) := by
      simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw]
    rw [h]
    exact sum_mem fun x hx ↦ Submodule.smul_mem _ _ (vsub_mem_vectorSpan k hx hp)

end TauCeti

namespace Submodule

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- A combination of the points of a nonempty set `s ⊆ L` that lies in `L` and has weights of
integer sum `m` can be changed by integers to have weights of any given integer sum `m'`. -/
theorem exists_sum_eq_intCast {L : Submodule ℤ V} {s : Finset V} {a : V → k} {m : ℤ}
    (hs : (s : Set V) ⊆ L) (hne : s.Nonempty) (hsum : ∑ x ∈ s, a x = m)
    (hL : ∑ x ∈ s, a x • x ∈ L) (m' : ℤ) :
    ∃ b : V → k, ∑ x ∈ s, b x = m' ∧ ∑ x ∈ s, b x • x ∈ L ∧ ∀ x, ∃ n : ℤ, b x = a x + n := by
  classical
  obtain ⟨p, hp⟩ := hne
  refine ⟨fun x ↦ a x + ((if x = p then m' - m else 0 : ℤ) : k), ?_, ?_, fun x ↦ ⟨_, rfl⟩⟩
  · simp [Finset.sum_add_distrib, hsum, hp]
  · simp only [add_smul, Finset.sum_add_distrib, Int.cast_smul_eq_zsmul]
    exact L.add_mem hL (sum_mem fun x hx ↦ L.smul_mem _ (hs hx))

end Submodule
