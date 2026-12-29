/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Complementary pairs of sublists

`l.sublists'.revzip` lists the `2 ^ l.length` pairs of complementary sublists of `l`, the ways of
distributing the entries of `l` between two lists while keeping their relative order (Mathlib's
`List.revzip_sublists'`). These pairs index the terms of the general Leibniz rule: the iterated
derivative of a product along a word of directions is the sum, over these pairs, of the product of
the derivatives of the two factors along the two parts.

This file records how the pairs of `a :: l` arise from those of `l`, the recursion behind inductive
proofs over them, and, for a constant list, groups them by length, which turns the general Leibniz
rule into the binomial one.
-/

public section

namespace List

variable {α : Type*}

/-- The complementary pairs of sublists of `a :: l`: those with `a` in the second part, followed
by those with `a` in the first part. -/
theorem revzip_sublists'_cons (a : α) (l : List α) :
    (a :: l).sublists'.revzip =
      l.sublists'.revzip.map (Prod.map id (cons a)) ++
        l.sublists'.revzip.map (Prod.map (cons a) id) := by
  rw [revzip, sublists'_cons, reverse_append, ← map_reverse,
    zip_append (by simp), zip_map_right, zip_map_left, revzip]

/-- **Complementary pairs of sublists of a constant list**: summing over the pairs for
`replicate n a` groups them by length, each pair `(replicate i a, replicate j a)` with `i + j = n`
occurring `n.choose i` times. -/
theorem sum_map_revzip_sublists'_replicate {M : Type*} [AddCommMonoid M] (n : ℕ) (a : α)
    (g : List α → List α → M) :
    ((replicate n a).sublists'.revzip.map fun p ↦ g p.1 p.2).sum =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 • g (replicate ij.1 a) (replicate ij.2 a) := by
  induction n generalizing g with
  | zero => simp [revzip, one_nsmul]
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ g (replicate i a) (replicate j a)), replicate_succ, revzip_sublists'_cons,
      map_append, sum_append, map_map, map_map]
    refine congr_arg₂ (· + ·) (ih fun s t ↦ g s (a :: t)) ((ih fun s t ↦ g (a :: s) t).trans ?_)
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm, replicate_succ]

end List
