/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Combinatorics.Enumerative.IncreasingTree.Unordered
import TauCeti.Data.Fintype.Fin
import TauCeti.RingTheory.Derivation.Basic

/-!
# Iterated derivations and increasing trees

Let `D` be a derivation of a commutative algebra, and let `w 0, w 1, …` be elements with
`D (w k) = w 0 * w (k + 1)`. Then `Dⁿ (w 0)` is the sum over the increasing trees on the vertices
`0, 1, …, n` of the product over all vertices `v` of `w k`, where `k` is the number of children of
`v`: applying `D` to the factor of `v` attaches a new vertex to `v`.

The main example is a power series `Y` with `Y(0) = 0` that solves a differential equation
`Y′ = φ(Y)`. Take for `D` the derivative and `w k = φ⁽ᵏ⁾(Y)`, where `φ⁽ᵏ⁾` is the `k`-th derivative
of `φ`. Then `Dⁿ (w 0)` is the `(n + 1)`-st derivative of `Y`, and its constant coefficient counts
the increasing trees on `n + 1` vertices, where a vertex with `k` children has the weight
`φ⁽ᵏ⁾(0)`.

## Main results

* `Derivation.iterate_apply_eq_sum_increasingTrees`: the formula for `Dⁿ (w 0)`.

## References

* F. Bergeron, P. Flajolet, B. Salvy, *Varieties of increasing trees*, CAAP '92, Lecture Notes in
  Computer Science 581, 24–48 (the differential equation `Y′ = φ(Y)`).
* W. Y. C. Chen, *Context-free grammars, differential operators and formal power series*,
  Theoretical Computer Science 117 (1993), 113–129 (counting by iterating a derivation).
-/

public section

open Finset TauCeti

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **Iterated derivations count increasing trees.** If `D (w k) = w 0 * w (k + 1)` for every `k`,
then `Dⁿ (w 0)` is the sum over the increasing trees on `0, 1, …, n` of the product over the
vertices `v` of `w k`, where `k` is the number of children of `v`. -/
theorem iterate_apply_eq_sum_increasingTrees (D : Derivation R A A) {w : ℕ → A}
    (hw : ∀ k, D (w k) = w 0 * w (k + 1)) (n : ℕ) :
    D^[n] (w 0) = ∑ p ∈ increasingTrees n, ∏ v, w #{i | p i = v} := by
  induction n with
  | zero => simp [eq_univ_of_forall (s := increasingTrees 0) (by simp)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, sum_increasingTrees_succ]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [leibniz_prod]
    refine sum_congr rfl fun v _ ↦ ?_
    -- The new vertex has no child, `v` has one child more, and the other vertices are unchanged.
    have hne : ∀ u ∈ univ.erase v, w (#{i | p i = u} + if v = u then 1 else 0) =
        w #{i | p i = u} := fun u hu ↦ by simp [(ne_of_mem_erase hu).symm]
    rw [Fin.prod_univ_castSucc]
    simp only [Function.comp_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
      Fin.card_filter_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← mul_prod_erase univ _ (mem_univ v), prod_congr rfl hne, hw]
    simp only [↓reduceIte, filter_false, card_empty, smul_eq_mul]
    ac_rfl

end Derivation
