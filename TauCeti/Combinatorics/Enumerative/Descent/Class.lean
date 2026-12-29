/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Descent classes of permutations: the numbers `α_n(S)` and `β_n(S)`

For a set `S` of natural numbers, `TauCeti.betaDescent n S` is the number `β_n(S)` of permutations
of `Fin n` whose descent set is `S`, and `TauCeti.alphaDescent n S` is the number `α_n(S)` of
permutations whose descent set is contained in `S`. Descent positions are counted from `1` here, so
the descent set of a permutation `σ` is the subset `TauCeti.descentSubset σ` of `{1, …, n - 1}`.

The two families determine each other by inclusion and exclusion. The numbers `α_n(S)` are
multinomial coefficients: if the elements of `S ⊆ {1, …, n - 1}` are the partial sums of a
composition `(a_1, …, a_k)` of `n`, other than `0` and `n`, then a permutation has its descents in
`S` exactly when it is increasing on the consecutive blocks of sizes `a_1, …, a_k`, and
`α_n(S) = n! / (a_1! ⋯ a_k!)`.

## Main definitions

* `TauCeti.alphaDescent n S`: the number of permutations of `Fin n` with descent set inside `S`.
* `TauCeti.betaDescent n S`: the number of permutations of `Fin n` with descent set `S`.

## Main results

* `TauCeti.sum_comp_descentSubset`: a sum over the permutations of `Fin n` of a function
  `f` of the descent set is `∑_(S ⊆ {1, …, n - 1}) β_n(S) f(S)`.
* `TauCeti.alphaDescent_eq_sum_betaDescent`, `TauCeti.natCast_betaDescent_eq_sum_alphaDescent`:
  `α_n(S) = ∑_(T ⊆ S) β_n(T)` and `β_n(S) = ∑_(T ⊆ S) (-1)^|S \ T| α_n(T)`.
* `TauCeti.betaDescent_pos_iff`: `β_n(S)` is positive exactly when `S ⊆ {1, …, n - 1}`.
* `TauCeti.betaDescent_image_sub`, `TauCeti.betaDescent_Icc_sdiff`: the number `β_n(S)` does not
  change when `S` is replaced by `{n - s | s ∈ S}` or, if `S ⊆ {1, …, n - 1}`, by its complement in
  `{1, …, n - 1}`.
* `Composition.alphaDescent_mul_prod_factorial`, `Composition.alphaDescent_eq_multinomial`: the
  multinomial formula for `α_n(S)`.
* `TauCeti.alphaDescent_add_insert`: for `T ⊆ {0, …, a - 1}`,
  `α_(a + b)(T ∪ {a}) = C(a + b, a) α_a(T)`.
* `TauCeti.betaDescent_add_insert_add_betaDescent`: for `S ⊆ {0, …, a - 1}`,
  `β_(a + b)(S ∪ {a}) + β_(a + b)(S) = C(a + b, a) β_a(S)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, equations
  (1.31)–(1.34) and Proposition 1.4.1.
* AxiomMath/EnumerativeCombinatorics, `EnumerativeCombinatorics/Permutation/DescentSet.lean` and
  `EnumerativeCombinatorics/Definitions.lean`, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Colin Defant, Apache-2.0): the definitions follow `alphaDes` and `betaDes` there, and the
  statements follow `alphaDes_eq_sum_betaDes`, `betaDes_eq_sum_alphaDes` and
  `alphaDes_eq_multinomial`. The block count behind the multinomial formula is
  `TauCeti.natCard_perm_strictMonoOn_levels_mul_prod_factorial`. The statement and the proof of
  `TauCeti.betaDescent_add_insert_add_betaDescent` generalize `periodicAltSum_succ` in
  `EnumerativeCombinatorics/Permutation/EulerNumber.lean` there, where `S` consists of the multiples
  of a fixed `k` below `a`.
-/

public section

open Finset TauCeti

namespace TauCeti

variable {n : ℕ} {S : Finset ℕ}

/-- The number `α_n(S)` of permutations of `Fin n` whose descent set, with positions counted from
`1`, is contained in `S`. -/
def alphaDescent (n : ℕ) (S : Finset ℕ) : ℕ :=
  #{σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S}

/-- The number `β_n(S)` of permutations of `Fin n` whose descent set, with positions counted from
`1`, is `S`. -/
def betaDescent (n : ℕ) (S : Finset ℕ) : ℕ :=
  #{σ : Equiv.Perm (Fin n) | descentSubset σ = S}

/-- `alphaDescent n S` counts the permutations `σ` with `descentSubset σ ⊆ S`. -/
theorem alphaDescent_def (n : ℕ) (S : Finset ℕ) :
    alphaDescent n S = #{σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S} :=
  (rfl)

/-- `betaDescent n S` counts the permutations `σ` with `descentSubset σ = S`. -/
theorem betaDescent_def (n : ℕ) (S : Finset ℕ) :
    betaDescent n S = #{σ : Equiv.Perm (Fin n) | descentSubset σ = S} :=
  (rfl)

/-- **Sums over descent sets**: a sum over the permutations of `Fin n` of a quantity `f` that only
depends on the descent set is the sum of `β_n(S) f(S)` over the subsets `S` of `{1, …, n - 1}`. -/
theorem sum_comp_descentSubset {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Finset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin n), f (descentSubset σ) =
      ∑ S ∈ (Icc 1 (n - 1)).powerset, betaDescent n S • f S := by
  simp only [betaDescent_def]
  exact (sum_card_filter_nsmul_eq_sum_comp
    (fun σ _ ↦ mem_powerset.2 (descentSubset_subset_Icc (σ : Equiv.Perm (Fin n)))) f).symm

/-! ### Inclusion and exclusion -/

/-- The permutations with descent set inside `S`, sorted by their descent set:
`α_n(S) = ∑_(T ⊆ S) β_n(T)`. -/
theorem alphaDescent_eq_sum_betaDescent (n : ℕ) (S : Finset ℕ) :
    alphaDescent n S = ∑ T ∈ S.powerset, betaDescent n T := by
  simp only [alphaDescent_def, betaDescent_def, ← mem_powerset (t := S)]
  exact (sum_card_fiberwise_eq_card_filter univ _ fun σ : Equiv.Perm (Fin n) ↦ descentSubset σ).symm

/-- **Inclusion and exclusion for descent classes**: in any ring,
`β_n(S) = ∑_(T ⊆ S) (-1)^|S \ T| α_n(T)`. -/
theorem natCast_betaDescent_eq_sum_alphaDescent {R : Type*} [Ring R] (n : ℕ) (S : Finset ℕ) :
    (betaDescent n S : R) = ∑ T ∈ S.powerset, (-1) ^ #(S \ T) * (alphaDescent n T : R) := by
  simpa using (sum_subset_eq_iff (fun T ↦ (betaDescent n T : R)) fun T ↦ alphaDescent n T).1
    (fun T ↦ by simp [alphaDescent_eq_sum_betaDescent]) S

/-! ### The dependence on `S` -/

/-- Only the elements of `S` in `{1, …, n - 1}` matter for `α_n(S)`. -/
@[simp]
theorem alphaDescent_inter_Icc (n : ℕ) (S : Finset ℕ) :
    alphaDescent n (S ∩ Icc 1 (n - 1)) = alphaDescent n S := by
  simp only [alphaDescent_def, subset_inter_iff, descentSubset_subset_Icc, and_true]

/-- A point outside `{1, …, n - 1}`, such as `0` or `n`, is never a descent of a permutation of
`Fin n`, so adding it to `S` does not change `α_n(S)`. -/
@[simp]
theorem alphaDescent_insert_of_notMem_Icc {m : ℕ} (hm : m ∉ Icc 1 (n - 1)) (S : Finset ℕ) :
    alphaDescent n (insert m S) = alphaDescent n S := by
  rw [← alphaDescent_inter_Icc, ← alphaDescent_inter_Icc n S, insert_inter_of_notMem hm]

/-- Enlarging `S` does not decrease `α_n(S)`. -/
theorem alphaDescent_mono (n : ℕ) : Monotone (alphaDescent n) := fun S T h ↦ by
  rw [alphaDescent_def, alphaDescent_def]
  gcongr

/-- `β_n(S)` is at most `α_n(S)`. -/
theorem betaDescent_le_alphaDescent (n : ℕ) (S : Finset ℕ) :
    betaDescent n S ≤ alphaDescent n S := by
  rw [alphaDescent_def, betaDescent_def]
  gcongr with σ
  exact Eq.subset

/-- If `S` contains `{1, …, n - 1}`, then `α_n(S)` counts all `n!` permutations of `Fin n`. -/
theorem alphaDescent_eq_factorial_of_Icc_subset (h : Icc 1 (n - 1) ⊆ S) :
    alphaDescent n S = n.factorial := by
  simp [alphaDescent_def, (descentSubset_subset_Icc _).trans h, Fintype.card_perm]

/-- All `n!` permutations of `Fin n` have their descents in `{1, …, n - 1}`. -/
@[simp]
theorem alphaDescent_Icc (n : ℕ) : alphaDescent n (Icc 1 (n - 1)) = n.factorial :=
  alphaDescent_eq_factorial_of_Icc_subset Subset.rfl

/-- The descent sets of the permutations of `Fin n` are the subsets of `{1, …, n - 1}`. -/
@[simp]
theorem betaDescent_pos_iff : 0 < betaDescent n S ↔ S ⊆ Icc 1 (n - 1) := by
  rw [betaDescent_def, card_pos]
  refine ⟨fun ⟨σ, hσ⟩ ↦ (mem_filter.1 hσ).2 ▸ descentSubset_subset_Icc σ, fun hS ↦ ?_⟩
  -- Take a permutation whose descent composition has the elements of `S` as interior boundaries.
  obtain ⟨c, rfl⟩ := Composition.exists_erase_boundaries_eq hS
  obtain ⟨σ, rfl⟩ := Composition.exists_perm_ofDescentSet_descentSet_eq c
  exact ⟨σ, (mem_filter_univ σ).2 (Composition.erase_boundaries_ofDescentSet_descentSet σ).symm⟩

/-- No permutation of `Fin n` has descent set `S` exactly when `S` is not a subset of
`{1, …, n - 1}`. -/
@[simp]
theorem betaDescent_eq_zero_iff : betaDescent n S = 0 ↔ ¬ S ⊆ Icc 1 (n - 1) := by
  rw [← betaDescent_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- Only the identity has no descents: `β_n(∅) = 1`. -/
@[simp]
theorem betaDescent_empty (n : ℕ) : betaDescent n ∅ = 1 := by
  rw [betaDescent_def, card_eq_one]
  refine ⟨1, ext fun σ ↦ ?_⟩
  rw [mem_filter_univ, mem_singleton, ← card_eq_zero, card_descentSubset,
    Equiv.Perm.card_descentSet, Equiv.Perm.descentCount_eq_zero_iff]

/-- Only the identity has no descents: `α_n(∅) = 1`. -/
@[simp]
theorem alphaDescent_empty (n : ℕ) : alphaDescent n ∅ = 1 := by
  simp [alphaDescent_eq_sum_betaDescent]

/-- The number `α_n(S)` is positive: it counts the identity. -/
theorem alphaDescent_pos (n : ℕ) (S : Finset ℕ) : 0 < alphaDescent n S :=
  Nat.one_pos.trans_le (alphaDescent_empty n ▸ alphaDescent_mono n (empty_subset S))

/-! ### Symmetries -/

/-- **Descent classes of complementary sets have the same size**: for `S ⊆ {1, …, n - 1}`, as many
permutations of `Fin n` have descent set `{1, …, n - 1} \ S` as have descent set `S`. -/
theorem betaDescent_Icc_sdiff (hS : S ⊆ Icc 1 (n - 1)) :
    betaDescent n (Icc 1 (n - 1) \ S) = betaDescent n S := by
  rw [betaDescent_def, betaDescent_def]
  refine card_equiv (Equiv.mulLeft Fin.revPerm) fun σ ↦ ?_
  have hσ := descentSubset_subset_Icc σ
  rw [mem_filter_univ, mem_filter_univ, Equiv.coe_mulLeft, Equiv.Perm.descentSubset_revPerm_mul]
  grind

/-- As many permutations of `Fin n` have descent set `{n - s | s ∈ S}` as have descent set `S`. Both
numbers are `0` unless `S ⊆ {1, …, n - 1}`. -/
theorem betaDescent_image_sub (n : ℕ) (S : Finset ℕ) :
    betaDescent n (S.image (n - ·)) = betaDescent n S := by
  by_cases hS : S ⊆ Icc 1 (n - 1)
  · rw [betaDescent_def, betaDescent_def]
    refine (card_equiv ((Equiv.mulLeft Fin.revPerm).trans (Equiv.mulRight Fin.revPerm))
      fun σ ↦ ?_).symm
    -- The map `s ↦ n - s` is injective on `{1, …, n - 1}`.
    have hinj : Set.InjOn (n - ·) (Icc 1 (n - 1) : Set ℕ) := fun s hs t ht h ↦ by
      grind
    rw [mem_filter_univ, mem_filter_univ, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight,
      Equiv.Perm.descentSubset_revPerm_mul_mul_revPerm,
      image_eq_image_iff_of_injOn hinj (descentSubset_subset_Icc σ) hS]
  · rw [betaDescent_eq_zero_iff.2 hS, betaDescent_eq_zero_iff]
    refine fun h ↦ hS fun s hs ↦ ?_
    have := mem_Icc.1 (h (mem_image_of_mem _ hs))
    exact mem_Icc.2 (by omega)

/-- Only the reversal has every position as a descent: `β_n({1, …, n - 1}) = 1`. -/
@[simp]
theorem betaDescent_Icc (n : ℕ) : betaDescent n (Icc 1 (n - 1)) = 1 := by
  simpa using betaDescent_Icc_sdiff (n := n) (empty_subset _)

end TauCeti

namespace Composition

variable {n : ℕ} (c : Composition n)

/-- **The multinomial formula for descent classes**, with denominators cleared: for a
composition `c` of `n` and the set `S` of its boundaries other than `0` and `n`, the number `α_n(S)`
of permutations of `Fin n` with descent set inside `S`, multiplied by the factorials of the parts of
`c`, is `n!`. By `Composition.exists_erase_boundaries_eq`, every `S ⊆ {1, …, n - 1}` arises so. -/
theorem alphaDescent_mul_prod_factorial :
    alphaDescent n (((c.boundaries.map Fin.valEmbedding).erase 0).erase n) *
      (c.blocks.map Nat.factorial).prod = n.factorial := by
  rw [← natCard_perm_strictMonoOn_levels_mul_prod_factorial c.index,
    ← Fin.prod_univ_fun_getElem, alphaDescent_def, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  simp only [descentSubset_subset_erase_boundaries_iff,
    ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_lt _ (Equiv.injective _),
    card_filter_index_eq, blocksFun, List.get_eq_getElem]

/-- **The multinomial formula for descent classes**: for a composition `c` of `n` and the set `S` of
its boundaries other than `0` and `n`, the number `α_n(S)` of permutations of `Fin n` with descent
set inside `S` is the multinomial coefficient of the parts of `c`. -/
theorem alphaDescent_eq_multinomial :
    alphaDescent n (((c.boundaries.map Fin.valEmbedding).erase 0).erase n) =
      (c.blocks : Multiset ℕ).multinomial := by
  have hpos : 0 < (c.blocks.map Nat.factorial).prod :=
    List.prod_pos (by simp [Nat.factorial_pos])
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [c.alphaDescent_mul_prod_factorial]
  simpa using (c.blocks : Multiset ℕ).multinomial_mul_prod_factorial.symm

end Composition

namespace TauCeti

/-- **Descent classes split at a boundary**: for `T ⊆ {0, …, a - 1}`, the permutations of
`Fin (a + b)` with descent set inside `T ∪ {a}` number `C(a + b, a) α_a(T)`. Such a permutation is
an increasing arrangement of its last `b` letters after an arrangement of its first `a` letters
with descents in `T`. -/
theorem alphaDescent_add_insert {a b : ℕ} {T : Finset ℕ} (hT : T ⊆ range a) :
    alphaDescent (a + b) (insert a T) = (a + b).choose a * alphaDescent a T := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.add_zero, Nat.choose_self, one_mul,
      alphaDescent_insert_of_notMem_Icc (by simp only [mem_Icc]; omega)]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [range_zero, subset_empty] at hT
    subst hT
    rw [alphaDescent_insert_of_notMem_Icc (by simp)]
    simp
  -- Write the descents allowed by `T` as the interior boundaries of a composition `c` of `a`,
  -- append the block `b`, and compare the multinomial formulas for the two compositions.
  obtain ⟨c, hc⟩ := Composition.exists_erase_boundaries_eq
    (inter_subset_right : T ∩ Icc 1 (a - 1) ⊆ Icc 1 (a - 1))
  have h1 := c.alphaDescent_mul_prod_factorial
  rw [hc, alphaDescent_inter_Icc] at h1
  have hS : insert a (T ∩ Icc 1 (a - 1)) = insert a T ∩ Icc 1 (a + b - 1) := by
    ext s
    have := fun h ↦ mem_range.1 (hT (x := s) h)
    simp only [mem_insert, mem_inter, mem_Icc]
    grind
  have h2 := (c.append (Composition.single b hb)).alphaDescent_mul_prod_factorial
  rw [Composition.erase_boundaries_append_single c hb ha, hc, hS, alphaDescent_inter_Icc] at h2
  simp only [Composition.append_blocks, Composition.single_blocks, List.map_append, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h2
  rw [← Nat.add_choose_mul_factorial_mul_factorial, ← h1, ← Nat.choose_symm_add] at h2
  have hpos : 0 < (c.blocks.map Nat.factorial).prod * b.factorial :=
    Nat.mul_pos (List.prod_pos (by simp [Nat.factorial_pos])) b.factorial_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h2]
  ring

/-- **Descent classes split at a boundary**: for `S ⊆ {0, …, a - 1}`, the permutations of
`Fin (a + b)` with descent set `S ∪ {a}` or `S` number `C(a + b, a) β_a(S)`. They are the
permutations that arrange their first `a` letters with descent set `S` and their last `b` letters
increasingly. -/
theorem betaDescent_add_insert_add_betaDescent {a b : ℕ} {S : Finset ℕ} (hS : S ⊆ range a) :
    betaDescent (a + b) (insert a S) + betaDescent (a + b) S =
      (a + b).choose a * betaDescent a S := by
  have ha : a ∉ S := fun h ↦ by simpa using hS h
  have hβ (n : ℕ) (S : Finset ℕ) :
      (betaDescent n S : ℤ) = ∑ T ∈ S.powerset, (-1) ^ (#S - #T) * (alphaDescent n T : ℤ) := by
    rw [natCast_betaDescent_eq_sum_alphaDescent]
    exact sum_congr rfl fun T hT ↦ by rw [card_sdiff_of_subset (mem_powerset.1 hT)]
  zify
  -- The terms `α_(a + b)(T)` with `T ⊆ S` in `β_(a + b)(S ∪ {a})` cancel `β_(a + b)(S)`.
  rw [hβ, hβ, hβ, sum_powerset_insert_neg_one_pow_mul ha, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [alphaDescent_add_insert ((mem_powerset.1 hT).trans hS)]
  push_cast
  ring

end TauCeti
