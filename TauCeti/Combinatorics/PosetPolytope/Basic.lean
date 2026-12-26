/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Preorder.Chain

/-!
# The order and chain polytopes of a poset

Stanley attached two polytopes in `ℝ^P` to a finite partially ordered set `P`:

* the *order polytope* `TauCeti.orderPolytope P`, the monotone functions `P → ℝ` with values in
  `[0, 1]`;
* the *chain polytope* `TauCeti.chainPolytope P`, the nonnegative functions `P → ℝ` whose sum
  over every chain is at most `1`.

Both are cut out by finitely many linear inequalities when `P` is finite. Stanley's transfer map
(in `TauCeti.Combinatorics.PosetPolytope.Transfer`) is a piecewise linear bijection between them;
Stanley uses it to show that the two polytopes have the same lattice-point counts and the same
volume.

The chain polytope depends only on which pairs of elements are comparable
(`TauCeti.comp_mem_chainPolytope_iff`).

The definitions only need the order relation, so they are stated for a preorder and a relation
`≤` respectively; the transfer map needs a partial order, and its inverse identities a finite
one.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23,
  Definitions 1.1 and 2.1.
-/

public section

namespace TauCeti

variable (P : Type*)

/-- The *order polytope* of `P`: the monotone functions `f : P → ℝ` with `0 ≤ f x ≤ 1` for every
`x`. -/
def orderPolytope [Preorder P] : Set (P → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Monotone f}

/-- The *chain polytope* of `P`: the nonnegative functions `g : P → ℝ` whose sum over every finite
chain of `P` is at most `1`. -/
def chainPolytope [LE P] : Set (P → ℝ) :=
  {g | (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1}

variable {P}

theorem mem_orderPolytope [Preorder P] {f : P → ℝ} :
    f ∈ orderPolytope P ↔ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Monotone f :=
  Iff.rfl

/-- The order polytope is the set of monotone functions in the unit cube `Set.Icc 0 1` of
`P → ℝ`. -/
theorem orderPolytope_eq_Icc_inter_setOf_monotone [Preorder P] :
    orderPolytope P = Set.Icc 0 1 ∩ {f | Monotone f} := by
  ext f
  simp [mem_orderPolytope, Pi.le_def, forall_and]

theorem mem_chainPolytope [LE P] {g : P → ℝ} :
    g ∈ chainPolytope P ↔
      (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1 :=
  Iff.rfl

/-- **The chain polytope depends only on comparability**: relabelling the coordinates along a
bijection that preserves and reflects comparability identifies the two chain polytopes. -/
theorem comp_mem_chainPolytope_iff {Q : Type*} [LE P] [LE Q] (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y)
    {g : Q → ℝ} : g ∘ σ ∈ chainPolytope P ↔ g ∈ chainPolytope Q := by
  simp only [mem_chainPolytope, Function.comp_apply, σ.forall_congr_left, σ.apply_symm_apply]
  refine and_congr_right fun _ ↦ (Equiv.finsetCongr σ).forall_congr fun {s} ↦ imp_congr ?_ ?_
  · have hσ' (x y : P) : σ x ≤ σ y ∨ σ y ≤ σ x ↔ x ≤ y ∨ y ≤ x := by
      simpa only [Relation.SymmGen] using hσ x y
    rw [Equiv.finsetCongr_apply, Finset.coe_map, Equiv.coe_toEmbedding, IsChain, IsChain,
      σ.injective.injOn.pairwise_image]
    simp only [Set.Pairwise, Function.onFun_apply, hσ']
  · simp

end TauCeti
