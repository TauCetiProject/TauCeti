/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Linear combinations of a finite set with weights of prescribed sum

In a module `V` over a ring `k`, the `vectorSpan` of a finite set `s` consists of the linear
combinations `∑ x ∈ s, w x • x` whose weights sum to `0`. Mathlib's
`mem_vectorSpan_iff_eq_weightedVSub` gives the same description for an indexed family of points of
an affine space, with weights on a finite subset of the index type; the form here takes the
weights as a function on `V` and sums over `s` itself, as needed to compare the weights of
combinations over a finite set and over a subset of it.

Conversely, weights on a finite set of points listed by an injective family `p` pull back to weights
on the index type of `p` (`Function.Injective.exists_sum_smul_eq_of_subset_range`).

For a combination that lies in an additive subgroup containing `s`, given as a submodule over `ℤ`,
the weights can be changed by integers so that their sum, if it is an integer, becomes any other
integer.

## Main statements

* `TauCeti.mem_vectorSpan_finset_iff`: a vector lies in `vectorSpan k s` exactly when it is
  `∑ x ∈ s, w x • x` for weights `w` with `∑ x ∈ s, w x = 0`.
* `Function.Injective.exists_sum_smul_eq_of_subset_range`: a combination of points of a
  finite set `s` listed by an injective family is a combination of the family with weights supported
  on `s`.
* `Submodule.exists_sum_eq_intCast`: the integer sum of the weights of a combination in
  `L : Submodule ℤ V` can be changed to any other integer by adding integers to the weights.
-/

public section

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

/-- A combination of the points of a finite set `s` listed by an injective family `p` is a
combination of the points `p i` with the same weights on `s` and weight zero elsewhere. -/
theorem Function.Injective.exists_sum_smul_eq_of_subset_range {ι k V : Type*} [Fintype ι]
    [Semiring k] [AddCommMonoid V] [Module k V] {s : Finset V} {p : ι → V}
    (hp : Function.Injective p) (hs : (s : Set V) ⊆ Set.range p) (a : V → k) :
    ∃ x : ι → k, (∀ i, x i ≠ 0 → p i ∈ s) ∧ (∀ i, p i ∈ s → x i = a (p i)) ∧
      ∑ i, x i = ∑ v ∈ s, a v ∧ ∑ i, x i • p i = ∑ v ∈ s, a v • v := by
  classical
  have hmem {i : ι} : i ∈ s.preimage p hp.injOn ↔ p i ∈ s := Finset.mem_preimage
  refine ⟨fun i ↦ if i ∈ s.preimage p hp.injOn then a (p i) else 0,
    fun i hi ↦ by_contra fun h ↦ hi (ite_eq_right (mt hmem.1 h)),
    fun i hi ↦ ite_eq_left (hmem.2 hi), ?_, ?_⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_preimage p s _ a fun v hv h ↦ absurd (hs hv) h]
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_preimage p s _ (fun v ↦ a v • v) fun v hv h ↦ absurd (hs hv) h]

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
