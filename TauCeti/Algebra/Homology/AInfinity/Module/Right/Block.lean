/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
public import TauCeti.Data.Nat.SeqBlock
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The terms of ungraded `A∞` relations on blocks of a sequence

Identities between the relations of ungraded `A∞` modules, bimodules and their morphisms split a
tuple of inputs into consecutive pieces in many ways at once. They are easiest to check on inputs
written as blocks `(bᵢ, …, bᵢ₊ⱼ₋₁)` of one sequence `b : ℕ → A` (`TauCeti.seqBlock b i j`): every
tuple is such a block (`TauCeti.exists_eq_seqBlock`), splitting a block only moves the endpoints of
blocks, and the arities of the operations become natural numbers on which no tuple depends.

In this form the differential terms `TauCeti.ungradedStasheffDiff` of a relation on a block replace
the entry `bᵢ₊ₗ` of the sequence by its differential (`TauCeti.ungradedStasheffDiff_seqBlock`), and
the product terms `TauCeti.ungradedStasheffMul` replace two adjacent entries by their product, the
sequence `TauCeti.seqContract b (i + l)` (`TauCeti.ungradedStasheffMul_seqBlock`).

## Main results

* `TauCeti.ungradedStasheffDiff_seqBlock` and `TauCeti.ungradedStasheffMul_seqBlock`: the
  differential and product terms of a relation on a block.
* `TauCeti.multilinearFamily_congr_seqBlock`: a family of multilinear maps on two blocks with equal
  entries.
-/

public section

open Finset

namespace TauCeti

/-- A family of multilinear maps takes the same value on two blocks of equal lengths with equal
entries. The two lengths need not be syntactically equal. -/
theorem multilinearFamily_congr_seqBlock {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid V] [Module R V]
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V) {b b' : ℕ → A}
    {i i' p q : ℕ} (h : p = q) (hb : ∀ l < p, b (i + l) = b' (i' + l)) :
    φ p (seqBlock b i p) = φ q (seqBlock b' i' q) :=
  multilinearFamily_congr φ h fun l => by simpa using hb l l.isLt

variable {R A V : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)

/-- **The differential terms on a block**: the differential terms of the relation of length `s` on
the block of `b` starting at `bᵢ` replace one entry `bᵢ₊ₗ` of the sequence by its differential. -/
theorem ungradedStasheffDiff_seqBlock (d : A →ₗ[R] A) (b : ℕ → A) (i s : ℕ) :
    ungradedStasheffDiff φ d s (seqBlock b i s) =
      ∑ l ∈ range s, φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s) := by
  rw [ungradedStasheffDiff_def, ← Fin.sum_univ_eq_sum_range
    (fun l => φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s))]
  refine sum_congr rfl fun l _ => congrArg (φ s) (funext fun t => ?_)
  by_cases ht : t = l
  · subst ht
    simp
  · have ht' : (t : ℕ) ≠ l := fun h => ht (Fin.ext h)
    rw [Function.update_of_ne ht, seqBlock_apply, seqBlock_apply,
      Function.update_of_ne (by omega)]

/-- **The product terms on a block**: the product terms of the relation of length `s` on the block
of `b` starting at `bᵢ` replace two adjacent entries `bᵢ₊ₗ` and `bᵢ₊ₗ₊₁` of the sequence by their
product, leaving a block of length `s - 1`. -/
theorem ungradedStasheffMul_seqBlock (b : ℕ → A) (i s : ℕ) :
    ungradedStasheffMul φ s (seqBlock b i s) =
      ∑ l ∈ range (s - 1), φ (s - 1) (seqBlock (seqContract b (i + l)) i (s - 1)) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [ungradedStasheffMul_succ, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range
      (fun l => φ s (seqBlock (seqContract b (i + l)) i s))]
    refine sum_congr rfl fun l _ => congrArg (φ s) (funext fun t => ?_)
    rcases lt_trichotomy (t : ℕ) l with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply]
      rw [seqContract_of_lt (by omega)]
      simp
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply, h, seqContract_self]
      simp [add_assoc, h]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply]
      rw [seqContract_of_gt (by omega)]
      simp [add_assoc]

end TauCeti
