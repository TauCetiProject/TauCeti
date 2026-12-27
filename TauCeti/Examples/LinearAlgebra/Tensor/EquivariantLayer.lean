/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Tensor.EquivariantLayer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Combinatorics.Enumerative.Stirling.Setoid

/-!
# Worked examples: permutation-equivariant linear layers on tensors

These examples test the pattern basis `TauCeti.patternBasis` and the dimension formula
`TauCeti.finrank_equivariantMaps` on small orders and label sets, both where the dimension
`∑_{j ≤ n} S(k + l, j)` of the equivariant maps from order-`k` to order-`l` tensors over `Fin n`
equals the Bell number `B(k + l)` (`k + l ≤ n`) and where it is smaller than the value `B(k + l)`
claimed by Maron, Ben-Hamu, Shamir and Lipman (`n < k + l`).

* **At most one label.** For `n ≤ 1` the only permutation of `Fin n` is the identity, so every
  linear map is equivariant; for `n = 1` the dimension is `1` whatever `k` and `l` are. So for
  `k = l = 1` there is one partition of `Fin 2` with at most one block against `B(2) = 2` in all,
  and the invariant case `k = 2`, `l = 0` also has dimension `1 < B(2)`.
* **No labels.** For `n = 0` and `k + l ≥ 1` there are no tuples of positive length, so every
  map between the two tensor spaces is zero; for `k = l = 0` the space is all of `End(K)`.
* **A partition with too many blocks.** For `n = 2`, `k = 1`, `l = 2` the dimension is `4`, not
  `B(3) = 5`: the pattern map of the partition of `Fin 3` into singletons is zero, since that
  pattern needs three distinct labels, while with three labels it is not zero.
* **A table of dimensions.** The values of `∑_{j ≤ n} S(k + l, j)` for twenty-two triples
  `(n, k, l)`, among them `14 ≠ B(4)` for `(3, 2, 2)` and `5 = B(3)` for `(3, 1, 2)` and
  `(4, 1, 2)`. The dimension is the same over every commutative semiring with the strong rank
  condition, in particular over `ℚ`, `𝔽₂` and `𝔽₃`.
* **Total order at most two.** For `k + l ≤ 2` the only partitions of `Fin (k + l)` are the
  one-block partition and the partition into singletons, so every equivariant map is a
  combination of their two pattern maps.
* **Bias tensors.** The equivariant maps from scalars to order-`2` tensors are the combinations of
  the diagonal and the off-diagonal pattern maps, whose sum is the constant tensor; over three
  labels they form a space of dimension `2`.
* **Deep Sets.** For `k = l = 1` the pattern map of the one-block partition is the identity and
  that of the two-block partition is `x ↦ (b ↦ ∑_a x a - x b)`; every equivariant layer is a
  combination of these two (Zaheer et al., Lemma 3).
* **Fifteen basis maps.** For `k = l = 2` and `n ≥ 4` the dimension is `B(4) = 15`, the number of
  basis maps in Maron et al.'s Figure 1.

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, arXiv:1812.09902v2, p. 2 (dimension claim and Figure 1), Propositions 1 and 2 and
  Theorem 1 (pp. 4–5).
* M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Póczos, R. Salakhutdinov, A. Smola, *Deep sets*,
  NIPS 2017, arXiv:1703.06114v3, Lemma 3 (p. 2).
-/

public section

open Module

namespace TauCeti.EquivariantLayerExamples

/-! ### At most one label -/

section OneLabel

variable (K : Type*)

/-- With at most one label the only permutation of `Fin n` is the identity, so every linear map
from order-`k` to order-`l` tensors is equivariant. -/
theorem equivariantMaps_eq_top [CommSemiring K] {n : ℕ} (hn : n ≤ 1) (k l : ℕ) :
    equivariantMaps K n k l = ⊤ := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  refine eq_top_iff.mpr fun T _ ↦ T.mem_equivariantMaps.mpr fun σ ↦ ?_
  rw [Subsingleton.elim σ 1, map_one, map_one]
  simp only [Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]

/-- With one label the equivariant maps from order-`k` to order-`l` tensors have dimension `1`
for all `k` and `l`: the one-block partition is the only partition with at most one block (the
empty partition when `k + l = 0`). -/
theorem finrank_equivariantMaps_one [CommSemiring K] [StrongRankCondition K] (k l : ℕ) :
    finrank K (equivariantMaps K 1 k l) = 1 := by
  rw [finrank_equivariantMaps]
  cases k + l <;> simp [Finset.sum_range_succ, Nat.stirlingSecond_one_right]

/-- For one label and `k = l = 1` the dimension is `1`, less than the Bell number `B(2) = 2`. -/
example [CommSemiring K] [StrongRankCondition K] :
    finrank K (equivariantMaps K 1 1 1) = 1 ∧ Nat.bell (1 + 1) = 2 :=
  ⟨finrank_equivariantMaps_one K 1 1, Nat.bell_two⟩

/-- For one label the invariant functionals on order-`2` tensors (`k = 2`, `l = 0`) also form a
space of dimension `1 < B(2)`. -/
example [CommSemiring K] [StrongRankCondition K] :
    finrank K (equivariantMaps K 1 2 0) = 1 ∧ Nat.bell (2 + 0) = 2 :=
  ⟨finrank_equivariantMaps_one K 2 0, Nat.bell_two⟩

/-- Of the `B(2) = 2` partitions of `Fin 2`, only one has at most one block. -/
example : Nat.card {γ : Setoid (Fin 2) // Nat.card (Quotient γ) ≤ 1} = 1 ∧
    Nat.card (Setoid (Fin 2)) = 2 := by
  rw [Setoid.card_subtype_card_quotient_le_eq_sum_stirlingSecond, Nat.card_setoid, Nat.card_fin]
  exact ⟨by decide, Nat.bell_two⟩

end OneLabel

/-! ### No labels -/

section NoLabel

variable (K : Type*) [CommSemiring K]

/-- With no labels and `k + l ≥ 1` there is no tuple of positive length, so the only map from
order-`k` to order-`l` tensors over `Fin 0` is zero, and the equivariant maps are `⊥`. -/
theorem equivariantMaps_zero_eq_bot {k l : ℕ} (h : k + l ≠ 0) : equivariantMaps K 0 k l = ⊥ := by
  refine eq_bot_iff.mpr fun T _ ↦
    (Submodule.mem_bot K).mpr (LinearMap.ext fun x ↦ funext fun b ↦ ?_)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : IsEmpty (Fin k → Fin 0) := ⟨fun a ↦ (a ⟨0, by omega⟩).elim0⟩
    simp [Subsingleton.elim x 0]
  · exact (b ⟨0, hl⟩).elim0

/-- With no labels and `k = l = 0` every linear map is equivariant: the space is `End(K)`. -/
example : equivariantMaps K 0 0 0 = ⊤ :=
  equivariantMaps_eq_top K (Nat.zero_le 1) 0 0

/-- With no labels the dimension is `1` for `k = l = 0` (the empty partition of `Fin 0` has `0`
blocks) and `0` otherwise (no partition of a nonempty set has `0` blocks). -/
theorem finrank_equivariantMaps_zero [StrongRankCondition K] (k l : ℕ) :
    finrank K (equivariantMaps K 0 k l) = if k + l = 0 then 1 else 0 := by
  rw [finrank_equivariantMaps]
  cases k + l <;> simp

end NoLabel

/-! ### A partition with more blocks than labels -/

section TooManyBlocks

variable (K : Type*) [CommSemiring K]

/-- For `n = 2`, `k = 1`, `l = 2` the dimension is `4`, while the Bell number is `B(3) = 5`. -/
example [StrongRankCondition K] :
    finrank K (equivariantMaps K 2 1 2) = 4 ∧ Nat.bell (1 + 2) = 5 := by
  rw [finrank_equivariantMaps, Nat.bell_eq_sum_stirlingSecond]
  decide

/-- With two labels, the pattern map of the partition of `Fin 3` into singletons is zero: a pair
of an input label and two output labels with that pattern needs three distinct labels. -/
theorem patternMap_two_one_two_bot : patternMap K 2 1 2 ⊥ = 0 :=
  patternMap_eq_zero_of_lt (by rw [Nat.card_congr Setoid.quotientBotEquiv, Nat.card_fin]; decide)

/-- With three labels the same pattern map is not zero. -/
theorem patternMap_three_one_two_bot_ne_zero [Nontrivial K] : patternMap K 3 1 2 ⊥ ≠ 0 := by
  rw [Ne, patternMap_eq_zero_iff, Nat.card_congr Setoid.quotientBotEquiv, Nat.card_fin]
  decide

end TooManyBlocks

/-! ### A table of dimensions -/

section Table

variable (K : Type*) [CommSemiring K] [StrongRankCondition K]

/-- The dimension of the equivariant maps does not depend on the scalars: it is the same over any
two commutative semirings with the strong rank condition, with no hypothesis on the
characteristic. -/
example (K' : Type*) [CommSemiring K'] [StrongRankCondition K'] (n k l : ℕ) :
    finrank K (equivariantMaps K n k l) = finrank K' (equivariantMaps K' n k l) := by
  rw [finrank_equivariantMaps, finrank_equivariantMaps]

/-- Over `𝔽₂` and over `𝔽₃` the dimension is the one over `ℚ`. -/
example (n k l : ℕ) :
    finrank (ZMod 2) (equivariantMaps (ZMod 2) n k l) = finrank ℚ (equivariantMaps ℚ n k l) ∧
      finrank (ZMod 3) (equivariantMaps (ZMod 3) n k l) = finrank ℚ (equivariantMaps ℚ n k l) := by
  simp only [finrank_equivariantMaps, and_self]

/-! The dimension for twenty-two triples `(n, k, l)` with `n ≤ 4`. -/

example : finrank K (equivariantMaps K 0 0 0) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 0 1 0) = 0 := by rw [finrank_equivariantMaps]; decide
-- Equivariant bias tensors of order `1` over no labels: the space is zero.
example : finrank K (equivariantMaps K 0 0 1) = 0 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 0 1 1) = 0 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 1 0 0) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 1 1 1) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 1 2 0) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 1 0 3) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 2 0 0) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 2 1 1) = 2 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 2 1 2) = 4 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 2 2 0) = 2 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 2 0 2) = 2 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 2 2 2) = 8 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 3 0 1) = 1 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 3 1 1) = 2 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 3 1 2) = 5 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 3 2 1) = 5 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 3 0 3) = 5 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 3 2 2) = 14 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 4 1 2) = 5 := by rw [finrank_equivariantMaps]; decide
example : finrank K (equivariantMaps K 4 0 2) = 2 := by rw [finrank_equivariantMaps]; decide

/-- For `(3, 2, 2)` the dimension `14` is not the Bell number `B(4) = 15`, since `4 > 3`. -/
example : finrank K (equivariantMaps K 3 2 2) ≠ Nat.bell (2 + 2) := by
  rw [Ne, finrank_equivariantMaps_eq_bell_iff]
  decide

/-- For `(3, 1, 2)` and `(4, 1, 2)` the dimension is the Bell number `B(3) = 5`. -/
example : finrank K (equivariantMaps K 3 1 2) = Nat.bell (1 + 2) ∧
    finrank K (equivariantMaps K 4 1 2) = Nat.bell (1 + 2) :=
  ⟨(finrank_equivariantMaps_eq_bell_iff K 3 1 2).mpr le_rfl,
    (finrank_equivariantMaps_eq_bell_iff K 4 1 2).mpr (by decide)⟩

end Table

/-! ### Total order at most two -/

/-- **Equivariant maps of total order at most two.** For `k + l ≤ 2` a linear map from order-`k`
to order-`l` tensors over `Fin n` is equivariant exactly when it is a combination of the pattern
maps of the one-block partition and of the partition into singletons: the pattern maps span the
equivariant maps, and these are the only partitions of `Fin (k + l)`. -/
theorem mem_equivariantMaps_iff_of_add_le_two {K : Type*} [CommSemiring K] {n k l : ℕ}
    (hkl : k + l ≤ 2) (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) :
    T ∈ equivariantMaps K n k l ↔
      ∃ c d : K, T = c • patternMap K n k l ⊤ + d • patternMap K n k l ⊥ := by
  have : Set.range (patternMap K n k l) = {patternMap K n k l ⊤, patternMap K n k l ⊥} := by
    refine Set.ext fun S ↦ ⟨?_, ?_⟩
    · rintro ⟨γ, rfl⟩
      rcases Setoid.eq_top_or_eq_bot_of_le_two hkl γ with rfl | rfl <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  rw [← span_range_patternMap, this, Submodule.mem_span_pair]
  simp only [eq_comm]

/-! ### Equivariant bias tensors of order two -/

section Bias

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The pattern map of the one-block partition sends a scalar to the diagonal tensor of order
two: the order-`0` tensor `x` is the scalar `x Fin.elim0`. -/
theorem patternMap_zero_two_top_apply (x : (Fin 0 → Fin n) → K) (b : Fin 2 → Fin n) :
    patternMap K n 0 2 ⊤ x b = if b 0 = b 1 then x Fin.elim0 else 0 := by
  classical
  rw [Setoid.patternMap_apply, Finset.sum_filter, Fintype.sum_subsingleton _ Fin.elim0]
  simp only [Nat.reduceAdd, Fin.elim0_append, Fin.cast_refl, Function.comp_id,
    Setoid.ker_fin_two_eq_top_iff]

/-- The pattern map of the partition into singletons sends a scalar to the off-diagonal tensor of
order two. -/
theorem patternMap_zero_two_bot_apply (x : (Fin 0 → Fin n) → K) (b : Fin 2 → Fin n) :
    patternMap K n 0 2 ⊥ x b = if b 0 = b 1 then 0 else x Fin.elim0 := by
  classical
  rw [Setoid.patternMap_apply, Finset.sum_filter, Fintype.sum_subsingleton _ Fin.elim0]
  simp only [Nat.reduceAdd, Fin.elim0_append, Fin.cast_refl, Function.comp_id,
    Setoid.ker_fin_two_eq_bot_iff, ne_eq, ite_not]

/-- The sum of the two pattern maps sends a scalar to the constant tensor of order two. -/
theorem patternMap_zero_two_top_add_bot_apply (x : (Fin 0 → Fin n) → K) :
    (patternMap K n 0 2 ⊤ + patternMap K n 0 2 ⊥) x = fun _ ↦ x Fin.elim0 := by
  ext b
  rw [LinearMap.add_apply, Pi.add_apply, patternMap_zero_two_top_apply,
    patternMap_zero_two_bot_apply]
  split_ifs <;> simp

/-- **Equivariant bias tensors of order two.** A linear map from scalars to order-`2` tensors over
`Fin n` is equivariant exactly when it is a combination of the diagonal and the off-diagonal
pattern maps. -/
example (T : ((Fin 0 → Fin n) → K) →ₗ[K] ((Fin 2 → Fin n) → K)) :
    T ∈ equivariantMaps K n 0 2 ↔
      ∃ c d : K, T = c • patternMap K n 0 2 ⊤ + d • patternMap K n 0 2 ⊥ :=
  mem_equivariantMaps_iff_of_add_le_two le_rfl T

/-- With three labels the equivariant bias tensors of order two form a space of dimension `2`. -/
example [StrongRankCondition K] : finrank K (equivariantMaps K 3 0 2) = 2 := by
  rw [finrank_equivariantMaps]
  decide

end Bias

/-! ### Deep Sets: equivariant layers on vectors -/

section DeepSets

variable {K : Type*} {n : ℕ}

/-- For order-one tensors the pattern map of the one-block partition is the identity. -/
theorem patternMap_one_one_top [CommSemiring K] : patternMap K n 1 1 ⊤ = LinearMap.id := by
  classical
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  rw [Setoid.toMatrix'_patternMap, LinearMap.toMatrix'_id, Matrix.one_apply]
  simp only [Setoid.ker_append_fin_one_eq_top_iff, eq_comm]

/-- For order-one tensors the pattern map of the partition into singletons sums the input over
the labels different from the output label: `x ↦ (b ↦ ∑_a x a - x b)`. -/
theorem patternMap_one_one_bot_apply [CommRing K] (x : (Fin 1 → Fin n) → K)
    (b : Fin 1 → Fin n) : patternMap K n 1 1 ⊥ x b = ∑ a, x a - x b := by
  classical
  simp only [Setoid.patternMap_apply, Setoid.ker_append_fin_one_eq_bot_iff, Finset.filter_ne',
    Finset.sum_erase_eq_sub (Finset.mem_univ b)]

/-- **The Deep Sets layers** (Zaheer et al., Lemma 3). A linear map between order-one tensors over
`Fin n` is equivariant exactly when it is a combination of the identity and the pattern map of the
partition into singletons. -/
theorem mem_equivariantMaps_one_one_iff_exists_patternMap [CommSemiring K]
    (T : ((Fin 1 → Fin n) → K) →ₗ[K] ((Fin 1 → Fin n) → K)) :
    T ∈ equivariantMaps K n 1 1 ↔ ∃ c d : K, T = c • LinearMap.id + d • patternMap K n 1 1 ⊥ := by
  rw [mem_equivariantMaps_iff_of_add_le_two le_rfl, patternMap_one_one_top]

/-- With at least two labels the equivariant layers on vectors form a space of dimension `2`. -/
theorem finrank_equivariantMaps_one_one [CommSemiring K] [StrongRankCondition K] (hn : 2 ≤ n) :
    finrank K (equivariantMaps K n 1 1) = 2 :=
  ((finrank_equivariantMaps_eq_bell_iff K n 1 1).mpr hn).trans Nat.bell_two

/-- With one label the pattern map of the partition into singletons is zero, so the identity
alone spans the equivariant layers on vectors. -/
example [CommSemiring K] : patternMap K 1 1 1 ⊥ = 0 :=
  patternMap_eq_zero_of_lt (by rw [Nat.card_congr Setoid.quotientBotEquiv, Nat.card_fin]; decide)

end DeepSets

/-! ### Fifteen basis maps between order-two tensors -/

/-- For `k = l = 2` and at least four labels the equivariant maps form a space of dimension
`B(4) = 15`, the fifteen basis maps of Maron et al.'s Figure 1. -/
theorem finrank_equivariantMaps_two_two {K : Type*} [CommSemiring K] [StrongRankCondition K]
    {n : ℕ} (hn : 4 ≤ n) : finrank K (equivariantMaps K n 2 2) = 15 := by
  rw [(finrank_equivariantMaps_eq_bell_iff K n 2 2).mpr hn, Nat.bell_eq_sum_stirlingSecond]
  decide

end TauCeti.EquivariantLayerExamples
