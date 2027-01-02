/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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
(`TauCeti.comp_mem_chainPolytope_iff`). When `P` is an antichain both polytopes are the unit
cube, and when `P` is empty each polytope is a single point.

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

/-- The order polytope lies in the unit cube. -/
theorem orderPolytope_subset_Icc [Preorder P] : orderPolytope P ⊆ Set.Icc 0 1 :=
  fun _ hf ↦ ⟨fun x ↦ ((mem_orderPolytope.1 hf).1 x).1, fun x ↦ ((mem_orderPolytope.1 hf).1 x).2⟩

/-- The chain polytope lies in the unit cube. -/
theorem chainPolytope_subset_Icc [LE P] : chainPolytope P ⊆ Set.Icc 0 1 :=
  fun _ hg ↦ ⟨(mem_chainPolytope.1 hg).1,
    fun x ↦ by simpa using (mem_chainPolytope.1 hg).2 {x} (by simp)⟩

/-- On an antichain every function is monotone, so the order polytope is the unit cube. -/
theorem orderPolytope_eq_Icc_of_isAntichain [Preorder P]
    (hP : IsAntichain (· ≤ ·) (Set.univ : Set P)) : orderPolytope P = Set.Icc 0 1 := by
  rw [orderPolytope_eq_Icc_inter_setOf_monotone]
  refine Set.inter_eq_left.2 fun f _ x y hxy ↦ ?_
  have : x = y := hP.eq (Set.mem_univ x) (Set.mem_univ y) hxy
  simp [this]

/-- On an antichain every chain has at most one element, so the chain polytope is the unit
cube. -/
theorem chainPolytope_eq_Icc_of_isAntichain [LE P]
    (hP : IsAntichain (· ≤ ·) (Set.univ : Set P)) : chainPolytope P = Set.Icc 0 1 := by
  refine chainPolytope_subset_Icc.antisymm fun g hg ↦ ?_
  refine mem_chainPolytope.2 ⟨hg.1, fun s hs ↦ ?_⟩
  have hsub : (s : Set P).Subsingleton :=
    (isChain_and_isAntichain_iff_subsingleton (r := (· ≤ ·))).1
      ⟨hs, hP.subset (Set.subset_univ _)⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hsx : s = {x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ hsub hy hx⟩
    simpa [hsx, Finset.sum_singleton] using hg.2 x

/-- The order polytope of the empty poset is the set of all real-valued functions. -/
@[simp]
theorem orderPolytope_eq_univ_of_isEmpty [Preorder P] [IsEmpty P] :
    orderPolytope P = Set.univ := by
  have hP : IsAntichain (· ≤ ·) (Set.univ : Set P) := fun a _ ↦ isEmptyElim a
  rw [orderPolytope_eq_Icc_of_isAntichain hP]
  exact Set.eq_univ_of_forall fun _ ↦ ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

/-- The chain polytope of the empty poset is the set of all real-valued functions. -/
@[simp]
theorem chainPolytope_eq_univ_of_isEmpty [LE P] [IsEmpty P] :
    chainPolytope P = Set.univ := by
  have hP : IsAntichain (· ≤ ·) (Set.univ : Set P) := fun a _ ↦ isEmptyElim a
  rw [chainPolytope_eq_Icc_of_isAntichain hP]
  exact Set.eq_univ_of_forall fun _ ↦ ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

end TauCeti
