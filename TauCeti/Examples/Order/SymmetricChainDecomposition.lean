/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Divisors
public import TauCeti.Order.SymmetricChainDecomposition.Hansel

import Mathlib.Tactic.Simproc.Factors
import TauCeti.Order.Peck.Basic

/-!
# Examples of symmetric chain decompositions

These examples exercise symmetric chain decompositions
(`Finpartition.IsSymmetricChainDecomposition`) on small orders.

* The subsets of `{0, 1}` split into the chains `∅ ⊂ {0} ⊂ {0, 1}` and `{1}`, a symmetric chain
  decomposition of total rank `2`. The saturated chains `∅ ⊂ {0}` and `{1} ⊂ {0, 1}` also
  partition them, but not symmetrically: the end grades of the first add up to `1`, not `2`.
* The hooks of the chain `0 ⋖ 1 ⋖ 2` times the chain `0 ⋖ 1` are
  `(0, 0) ⋖ (1, 0) ⋖ (2, 0) ⋖ (2, 1)` and `(0, 1) ⋖ (1, 1)`.
* The de Bruijn–Tengbergen–Kruyswijk decomposition of the grid `{0, 1, 2} × {0, 1, 2}` has the
  three parts `(0, 0) ⋖ (1, 0) ⋖ (2, 0) ⋖ (2, 1) ⋖ (2, 2)`, `(0, 1) ⋖ (1, 1) ⋖ (1, 2)` and
  `(0, 2)`.
* The symmetric chain decompositions of products of chains recover Sperner's theorem
  `IsAntichain.sperner` for the subsets of a finite type.
* Sperner's theorem for divisors bounds an antichain of divisors of `12` by `2`, attained by
  `{2, 3}` and `{4, 6}`, and an antichain of divisors of `30` by `3 = C(3, 1)`.
* Hansel's complement property (`CovBy.card_part_booleanDecomposition_union_sdiff`) is specific
  to the Boolean decomposition. The subsets of `{0, 1, 2, 3}` also have the symmetric chain
  decomposition `TauCeti.Examples.SymmetricChainDecomposition.hanselCounterexample`, with parts
  `∅ ⊂ {0} ⊂ {0, 1} ⊂ {0, 1, 2} ⊂ {0, 1, 2, 3}`, `{1} ⊂ {1, 2} ⊂ {1, 2, 3}`,
  `{2} ⊂ {2, 3} ⊂ {0, 2, 3}`, `{3} ⊂ {0, 3} ⊂ {0, 1, 3}`, `{0, 2}` and `{1, 3}`. For the
  consecutive members `{0} ⊂ {0, 1} ⊂ {0, 1, 2}` of its five-element part, the set
  `{0} ∪ ({0, 1, 2} \ {0, 1}) = {0, 2}` lies in a part with one element, not three.

## References

* N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk, *On the set of divisors of a
  number*, Nieuw Arch. Wiskunde (2) 23 (1951), 191–193.
* G. Hansel, *Sur le nombre des fonctions booléennes monotones de n variables*,
  C. R. Acad. Sci. Paris Sér. A–B 262 (1966), A1088–A1090.
-/

public section

open Finset
open scoped ArithmeticFunction.Omega

namespace TauCeti.Examples.SymmetricChainDecomposition

/-- A family of pairwise disjoint finsets is independent. The hypothesis is stated so that
`decide` checks it. -/
private theorem supIndep_of_forall {β : Type*} [DecidableEq β] {parts : Finset (Finset β)}
    (h : ∀ c ∈ parts, ∀ d ∈ parts, c ≠ d → ∀ x ∈ c, x ∉ d) : parts.SupIndep id :=
  supIndep_iff_pairwiseDisjoint.2 fun c hc d hd hcd ↦ disjoint_left.2 (h c hc d hd hcd)

/-- A partition of the subsets of a finite type into chains whose sizes fill intervals
`[r, R - r]` is a symmetric chain decomposition of total rank `R`. The hypothesis is decidable. -/
private theorem isSymmetricChainDecomposition_of_forall {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finpartition (univ : Finset (Finset β))} {R : ℕ}
    (h : ∀ c ∈ P.parts, (∀ x ∈ c, ∀ y ∈ c, x ⊆ y ∨ y ⊆ x) ∧
      ∃ r ∈ range (R + 1), c.image card = Icc r (R - r)) :
    P.IsSymmetricChainDecomposition R := by
  have hg : (grade ℕ : Finset β → ℕ) = card := funext Finset.grade_eq
  refine Finpartition.isSymmetricChainDecomposition_iff.2 fun c hc ↦ ?_
  obtain ⟨hch, r, -, hr⟩ := h c hc
  exact ⟨fun x hx y hy _ ↦ hch x hx y hy, r, hg ▸ hr⟩

/-! ### The subsets of a two-element set -/

/-- The partition of the subsets of `{0, 1}` into the chains `∅ ⊂ {0} ⊂ {0, 1}` and `{1}`. -/
def finTwoDecomposition : Finpartition (univ : Finset (Finset (Fin 2))) :=
  .ofErase {{∅, {0}, univ}, {{1}}} (supIndep_of_forall (by decide)) (by decide)

-- It is a symmetric chain decomposition of total rank `2`.
example : finTwoDecomposition.IsSymmetricChainDecomposition 2 :=
  isSymmetricChainDecomposition_of_forall (by decide)

/-- The partition of the subsets of `{0, 1}` into the chains `∅ ⊂ {0}` and `{1} ⊂ {0, 1}`. -/
def finTwoNonsymmetric : Finpartition (univ : Finset (Finset (Fin 2))) :=
  .ofErase {{∅, {0}}, {{1}, univ}} (supIndep_of_forall (by decide)) (by decide)

-- Its parts are saturated chains.
example : ∀ c ∈ finTwoNonsymmetric.parts, ∀ x ∈ c, ∀ y ∈ c, x < y → x ⋖ y := by
  simp only [Finset.covBy_iff_card_sdiff_eq_one]
  decide

-- It is not a symmetric chain decomposition of total rank `2`: the grades `0` and `1` of the ends
-- of its part `∅ ⊂ {0}` add up to `1`.
example : ¬finTwoNonsymmetric.IsSymmetricChainDecomposition 2 := fun h ↦ by
  have := h.grade_add_grade {∅, {0}} (by decide) ∅ {0} (by simp [IsLeast, lowerBounds])
    (by simp [IsGreatest, upperBounds])
  simp at this

/-! ### Hooks and the de Bruijn–Tengbergen–Kruyswijk decomposition -/

/-- The hook through `(x, a)` of the chain `0 ⋖ 1 ⋖ 2` times the chain `0 ⋖ 1` consists of the
points `(y, b)` with `min b (2 - y) = min a (2 - x)`. -/
private theorem mem_part_hookDecomposition_fin_three {x y : Fin 3} {a b : Fin (1 + 1)} :
    (y, b) ∈ ((Finpartition.indiscrete (univ_nonempty (α := Fin 3)).ne_empty).hookDecomposition
      1).part (x, a) ↔ min (b : ℕ) (2 - y) = min (a : ℕ) (2 - x) := by
  have hg : (grade ℕ : Fin 3 → ℕ) = fun x : Fin 3 ↦ (x : ℕ) := funext Fin.grade_eq_val
  have hP (z : Fin 3) : (Finpartition.indiscrete (univ_nonempty (α := Fin 3)).ne_empty).part z =
      univ :=
    Finpartition.part_eq_of_mem _ (mem_singleton_self _) (mem_univ z)
  simp only [Finpartition.mem_part_hookDecomposition, Finpartition.hookIndex_apply, hP, hg,
    true_and]
  rfl

-- The hooks of the chain `0 ⋖ 1 ⋖ 2` times the chain `0 ⋖ 1`: the first runs along the chain at
-- height `0` and then up the second factor, the second runs along the chain at height `1`.
example : ((Finpartition.indiscrete (univ_nonempty (α := Fin 3)).ne_empty).hookDecomposition
      1).part (0, 0) = {(0, 0), (1, 0), (2, 0), (2, 1)} ∧
    ((Finpartition.indiscrete (univ_nonempty (α := Fin 3)).ne_empty).hookDecomposition
      1).part (0, 1) = {(0, 1), (1, 1)} := by
  simp only [Finset.ext_iff, Prod.forall, mem_part_hookDecomposition_fin_three]
  decide

/-- The de Bruijn–Tengbergen–Kruyswijk decomposition of the chain `{0, 1, 2}` has one part. -/
private theorem part_deBruijnTengbergenKruyswijk_one (z : Fin 1 → Fin 3) :
    (deBruijnTengbergenKruyswijk 1 fun _ ↦ 2).part z = univ := by
  ext y
  rw [mem_part_deBruijnTengbergenKruyswijk_succ, Finpartition.mem_part_hookDecomposition,
    Subsingleton.elim (Fin.init y) (Fin.init z)]
  simp [Finpartition.hookIndex_apply, Pi.grade_eq_sum]

/-- Two points of the grid `{0, 1, 2} × {0, 1, 2}` share a part of its
de Bruijn–Tengbergen–Kruyswijk decomposition exactly when `min y₁ (2 - y₀) = min x₁ (2 - x₀)`. -/
private theorem mem_part_deBruijnTengbergenKruyswijk_two {x y : Fin 2 → Fin 3} :
    y ∈ (deBruijnTengbergenKruyswijk 2 fun _ ↦ 2).part x ↔
      min (y 1 : ℕ) (2 - y 0) = min (x 1 : ℕ) (2 - x 0) := by
  have hg : (grade ℕ : (Fin 1 → Fin 3) → ℕ) = fun x ↦ (x 0 : ℕ) := funext fun x ↦ by
    simp [Pi.grade_eq_sum, Fin.grade_eq_val]
  simp only [mem_part_deBruijnTengbergenKruyswijk_succ, Finpartition.mem_part_hookDecomposition,
    Finpartition.hookIndex_apply, part_deBruijnTengbergenKruyswijk_one, hg, true_and]
  rfl

-- The de Bruijn–Tengbergen–Kruyswijk decomposition of the grid `{0, 1, 2} × {0, 1, 2}`: the hooks
-- of the chain of the first coordinate times the chain of the second.
example : (deBruijnTengbergenKruyswijk 2 fun _ ↦ 2).part ![0, 0] =
      {![0, 0], ![1, 0], ![2, 0], ![2, 1], ![2, 2]} ∧
    (deBruijnTengbergenKruyswijk 2 fun _ ↦ 2).part ![0, 1] = {![0, 1], ![1, 1], ![1, 2]} ∧
    (deBruijnTengbergenKruyswijk 2 fun _ ↦ 2).part ![0, 2] = {![0, 2]} := by
  simp only [Finset.ext_iff, mem_part_deBruijnTengbergenKruyswijk_two]
  decide

/-! ### Sperner's theorem for subsets -/

-- Sperner's theorem `IsAntichain.sperner`, recovered from the symmetric chain decomposition of
-- `α → Fin 2` transported to the subsets of `α`.
example {α : Type*} [Fintype α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  classical
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin fun _ : α ↦ 1
  have hQ := hP.comap_orderIso finTwoOrderIso fun s ↦ by
    simpa only [Pi.grade_eq_sum, Fin.grade_eq_val, Finset.grade_eq] using sum_finTwoOrderIso s
  have hlevel : #{s : Finset α | grade ℕ s = (∑ _ : α, 1) / 2} =
      (Fintype.card α).choose (Fintype.card α / 2) := by
    simp only [Finset.grade_eq, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [← Fintype.card_subtype, Fintype.card_finset_len]
  exact hlevel ▸ hQ.isPeck.card_le_of_isAntichain h𝒜

/-! ### Divisors -/

-- The middle level of the divisors of `12 = 2 ^ 2 * 3` consists of `2` and `3`.
example : {d ∈ Nat.divisors 12 | Ω d = Ω 12 / 2} = {2, 3} := by
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat, filter_insert,
    filter_singleton]

-- So an antichain of divisors of `12` has at most two elements.
example {s : Finset ℕ} (hs : IsAntichain (· ∣ ·) (s : Set ℕ)) (hsm : s ⊆ Nat.divisors 12) :
    #s ≤ 2 := by
  refine (hs.sperner_divisors hsm).trans_eq ?_
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat, filter_insert,
    filter_singleton]

-- The bound is attained by `{2, 3}` and by `{4, 6}`.
example : IsAntichain (· ∣ ·) (({2, 3} : Finset ℕ) : Set ℕ) ∧
    IsAntichain (· ∣ ·) (({4, 6} : Finset ℕ) : Set ℕ) := by
  simp [IsAntichain, Set.pairwise_insert]

-- For `30 = 2 * 3 * 5` the bound is `3 = C(3, 1)`, as in Sperner's theorem for a three-element
-- set.
example : #{d ∈ Nat.divisors 30 | Ω d = Ω 30 / 2} = Nat.choose 3 (3 / 2) := by
  rw [show Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat, filter_insert,
    filter_singleton]

/-! ### Hansel's complement property needs the Boolean decomposition -/

/-- The parts of `hanselCounterexample`. -/
private def hanselParts : Finset (Finset (Finset (Fin 4))) :=
  {{∅, {0}, {0, 1}, {0, 1, 2}, univ}, {{1}, {1, 2}, {1, 2, 3}}, {{2}, {2, 3}, {0, 2, 3}},
    {{3}, {0, 3}, {0, 1, 3}}, {{0, 2}}, {{1, 3}}}

/-- A symmetric chain decomposition of the subsets of `{0, 1, 2, 3}` without Hansel's complement
property. Its parts are `∅ ⊂ {0} ⊂ {0, 1} ⊂ {0, 1, 2} ⊂ {0, 1, 2, 3}`, `{1} ⊂ {1, 2} ⊂ {1, 2, 3}`,
`{2} ⊂ {2, 3} ⊂ {0, 2, 3}`, `{3} ⊂ {0, 3} ⊂ {0, 1, 3}`, `{0, 2}` and `{1, 3}`. -/
def hanselCounterexample : Finpartition (univ : Finset (Finset (Fin 4))) :=
  .ofErase hanselParts (supIndep_of_forall (by decide)) (by decide)

/-- `hanselCounterexample` is a symmetric chain decomposition of total rank `4`. -/
theorem isSymmetricChainDecomposition_hanselCounterexample :
    hanselCounterexample.IsSymmetricChainDecomposition 4 := by
  have h : ∀ c ∈ hanselParts, (∀ x ∈ c, ∀ y ∈ c, x ⊆ y ∨ y ⊆ x) ∧
      ∃ r ∈ range (4 + 1), c.image card = Icc r (4 - r) := by
    -- `decide` checks the six parts one at a time.
    simp only [hanselParts, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    and_intros <;> decide
  exact isSymmetricChainDecomposition_of_forall fun c hc ↦ h c (mem_of_mem_erase hc)

/-- `hanselCounterexample` does not have Hansel's complement property: `{0} ⋖ {0, 1} ⋖ {0, 1, 2}`
are consecutive members of its part with five elements, but `{0} ∪ ({0, 1, 2} \ {0, 1}) = {0, 2}`
lies in its part with one element, not three. -/
theorem exists_card_part_hanselCounterexample_union_sdiff_ne :
    ∃ A B C : Finset (Fin 4), A ⋖ B ∧ B ⋖ C ∧ B ∈ hanselCounterexample.part A ∧
      C ∈ hanselCounterexample.part A ∧
      #(hanselCounterexample.part (A ∪ (C \ B))) + 2 ≠ #(hanselCounterexample.part A) := by
  refine ⟨{0}, {0, 1}, {0, 1, 2}, ?_⟩
  rw [hanselCounterexample.part_eq_of_mem (t := {∅, {0}, {0, 1}, {0, 1, 2}, univ}) (by decide)
      (by decide),
    hanselCounterexample.part_eq_of_mem (t := {{0, 2}}) (by decide) (by decide)]
  simp only [Finset.covBy_iff_card_sdiff_eq_one]
  decide

-- So `hanselCounterexample` is not the Boolean decomposition, for which the complement property
-- holds (`CovBy.card_part_booleanDecomposition_union_sdiff`), although both are symmetric chain
-- decompositions of total rank `4`.
example : hanselCounterexample ≠ booleanDecomposition 4 := by
  rintro h
  obtain ⟨A, B, C, hAB, hBC, hB, hC, hne⟩ := exists_card_part_hanselCounterexample_union_sdiff_ne
  rw [h] at hB hC hne
  exact hne (hAB.card_part_booleanDecomposition_union_sdiff hBC hB hC)

end TauCeti.Examples.SymmetricChainDecomposition
