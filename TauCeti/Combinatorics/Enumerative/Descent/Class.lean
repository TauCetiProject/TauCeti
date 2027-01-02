/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Enumerative.Composition.Descent
public import TauCeti.Data.Nat.Choose.Multinomial
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.GroupTheory.Perm.Parabolic.Poincare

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

The number `β_n(S)` is the value at `q = 1` of the sum of `q ^ inv(σ)` over the permutations `σ` of
`Fin n` with descent set `S`, where `inv(σ)` is the number of inversions. The product of two such
sums, times a Gaussian binomial coefficient, is a sum of two others, and this gives a recursion.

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
* `TauCeti.sum_descentSubset_eq_insert_add_sum_descentSubset_eq_pow_card_inversions`: products of
  descent classes, counted by inversions. For `S ⊆ {0, …, a - 1}`, a set `T` with `0 ∉ T`, and
  `U = S ∪ {a + t | t ∈ T}`, the sums of `q ^ inv(σ)` over the permutations of `Fin (a + b)` with
  descent set `U ∪ {a}` and `U` add up to `[a+b a]_q` times the product of those for the descent
  set `S` in `Fin a` and `T` in `Fin b`.
* `TauCeti.betaDescent_add_insert_add_betaDescent`: for `S ⊆ {0, …, a - 1}`,
  `β_(a + b)(S ∪ {a}) + β_(a + b)(S) = C(a + b, a) β_a(S)`.
* `Nat.betaDescent_Icc_one`: `β_n({1, …, i}) = C(n - 1, i)`.
* `TauCeti.alphaDescent_add_insert`: for `T ⊆ {0, …, a - 1}`,
  `α_(a + b)(T ∪ {a}) = C(a + b, a) α_a(T)`.
* `TauCeti.neg_one_pow_card_mul_sum_descentSubset_eq_pow_card_inversions`: a recursion for the
  sum of `q ^ inv(σ)` over the permutations `σ` of `Fin n` with descent set `S`, in terms of the
  permutations of `Fin i`, for `i ∈ S`, whose descent set consists of the elements of `S` less
  than `i`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, equations
  (1.31)–(1.34) and Proposition 1.4.1.
* R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*, J. Combin. Theory
  Ser. A 20 (1976), 336–356, for the counts by inversions.
* AxiomMath/EnumerativeCombinatorics, `EnumerativeCombinatorics/Permutation/DescentSet.lean` and
  `EnumerativeCombinatorics/Definitions.lean`, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Colin Defant, Apache-2.0): the definitions follow `alphaDes` and `betaDes` there, and the
  statements follow `alphaDes_eq_sum_betaDes`, `betaDes_eq_sum_alphaDes` and
  `alphaDes_eq_multinomial`. The block count behind the multinomial formula is
  `TauCeti.natCard_perm_strictMonoOn_levels_mul_prod_factorial`. The statement of
  `TauCeti.betaDescent_add_insert_add_betaDescent` generalizes `periodicAltSum_succ` in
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

/-- Only the identity has no descents, and it has no inversions: the sum of `q ^ inv(σ)` over the
permutations `σ` of `Fin n` with descent set `∅` is `1`. -/
theorem sum_descentSubset_eq_empty_pow_card_inversions {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = ∅}, q ^ #(univ.inversions σ) = 1 := by
  simp [Equiv.Perm.monotone_iff, filter_eq']

/-- Only the identity has no descents: `β_n(∅) = 1`. -/
@[simp]
theorem betaDescent_empty (n : ℕ) : betaDescent n ∅ = 1 := by
  simpa [← betaDescent_def, -descentSubset_eq_empty_iff] using
    sum_descentSubset_eq_empty_pow_card_inversions (1 : ℕ) n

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

/-- **Products of descent classes, counted by inversions**: let `S ⊆ {0, …, a - 1}` and `0 ∉ T`, and
let `U = S ∪ {a + t | t ∈ T}`. The permutations of `Fin (a + b)` with descent set `U ∪ {a}` or `U`
are those with descent set `S` on the first `a` letters and `T` on the last `b` letters. So the sum
of `q ^ inv(σ)` over them is `[a+b a]_q` times the product of the same sums over the permutations of
`Fin a` with descent set `S` and over those of `Fin b` with descent set `T`. -/
theorem sum_descentSubset_eq_insert_add_sum_descentSubset_eq_pow_card_inversions {R : Type*}
    [Semiring R] (q : R) {a b : ℕ} {S T : Finset ℕ} (hS : S ⊆ range a) (hT : 0 ∉ T) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin (a + b)) | descentSubset σ = insert a (S ∪ T.image (a + ·))},
          q ^ #(univ.inversions σ) +
        ∑ σ ∈ {σ : Equiv.Perm (Fin (a + b)) | descentSubset σ = S ∪ T.image (a + ·)},
          q ^ #(univ.inversions σ) =
      gaussianBinomial q (a + b) a *
        ((∑ σ ∈ {σ : Equiv.Perm (Fin a) | descentSubset σ = S}, q ^ #(univ.inversions σ)) *
          ∑ τ ∈ {τ : Equiv.Perm (Fin b) | descentSubset τ = T}, q ^ #(univ.inversions τ)) := by
  have ha : a ∉ S ∪ T.image (a + ·) := by
    have : a ∉ S := fun h ↦ by simpa using hS h
    simp [this, hT]
  have hiff (w : Equiv.Perm (Fin (a + b))) :
      descentSubset (w ∘ Fin.castAdd b) = S ∧ descentSubset (w ∘ Fin.natAdd a) = T ↔
        descentSubset w = insert a (S ∪ T.image (a + ·)) ∨
          descentSubset w = S ∪ T.image (a + ·) := by
    -- Membership in `U = S ∪ {a + t | t ∈ T}` before and after `a`.
    have hU₁ {s : ℕ} (hs : s < a) : s ∈ S ∪ T.image (a + ·) ↔ s ∈ S := by
      simp only [mem_union, mem_image]
      grind
    have hU₂ (s : ℕ) : a + s ∈ S ∪ T.image (a + ·) ↔ s ∈ T := by
      have : a + s ∉ S := fun h ↦ by simpa using hS h
      simp [this]
    generalize S ∪ T.image (a + ·) = U at *
    simp only [Finset.ext_iff, mem_descentSubset_comp_castAdd, mem_descentSubset_comp_natAdd,
      mem_insert]
    refine ⟨fun h ↦ ?_, by grind⟩
    have key (x : ℕ) (hx : x ≠ a) : x ∈ descentSubset w ↔ x ∈ U := by
      obtain hlt | hgt := hx.lt_or_gt
      · grind
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
        grind
    grind
  -- The product formula needs commuting coefficients, so it is used at `X` in `ℕ[X]`.
  have h := congrArg (Polynomial.aeval q) <| sum_pow_card_inversions_mul_standardize
    (k := a) (l := b) (Polynomial.X : Polynomial ℕ)
    (fun σ ↦ if descentSubset σ = S then 1 else 0) fun τ ↦ if descentSubset τ = T then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, descentSubset_standardize,
    ← ite_and, and_comm, hiff, map_sum, map_mul, map_pow, map_gaussianBinomial,
    Polynomial.aeval_X] at h
  rw [← h, filter_or, sum_union]
  exact disjoint_filter.2 fun w _ h₁ h₂ ↦ ha (h₂ ▸ h₁ ▸ mem_insert_self _ _)

/-- **Descent classes split at a boundary**: for `S ⊆ {0, …, a - 1}`, the permutations of
`Fin (a + b)` with descent set `S ∪ {a}` or `S` number `C(a + b, a) β_a(S)`. They are the
permutations that arrange their first `a` letters with descent set `S` and their last `b` letters
increasingly. -/
theorem betaDescent_add_insert_add_betaDescent {a b : ℕ} {S : Finset ℕ} (hS : S ⊆ range a) :
    betaDescent (a + b) (insert a S) + betaDescent (a + b) S =
      (a + b).choose a * betaDescent a S := by
  simpa [← betaDescent_def, -descentSubset_eq_empty_iff] using
    sum_descentSubset_eq_insert_add_sum_descentSubset_eq_pow_card_inversions (1 : ℕ) (b := b) hS
      (notMem_empty 0)

end TauCeti

namespace Nat

/-- **Permutations that decrease and then increase**: the permutations of `Fin n` with descent set
`{1, …, i}` number `C(n - 1, i)`. For `i = n - 1` this is `1`: only the reversal has every position
as a descent. -/
@[simp]
theorem betaDescent_Icc_one (n i : ℕ) : betaDescent n (Icc 1 i) = (n - 1).choose i := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    obtain hn | hn := lt_or_ge n (i + 1)
    · rw [Nat.choose_eq_zero_of_lt (by omega), betaDescent_eq_zero_iff]
      exact fun h ↦ by grind [h (mem_Icc.2 ⟨i.succ_pos, le_rfl⟩)]
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h := betaDescent_add_insert_add_betaDescent (b := b) (S := Icc 1 i) (a := i + 1)
        fun s hs ↦ by grind
      rw [insert_Icc_right_eq_Icc_add_one (by omega), ih, ih] at h
      simp only [Nat.add_right_comm i 1 b, Nat.add_sub_cancel, Nat.choose_self, mul_one,
        Nat.choose_succ_succ'] at h ⊢
      omega

end Nat

namespace TauCeti

/-- **Descent classes split at a boundary**: for `T ⊆ {0, …, a - 1}`, the permutations of
`Fin (a + b)` with descent set inside `T ∪ {a}` number `C(a + b, a) α_a(T)`. Such a permutation is
an increasing arrangement of its last `b` letters after an arrangement of its first `a` letters
with descents in `T`. -/
theorem alphaDescent_add_insert {a b : ℕ} {T : Finset ℕ} (hT : T ⊆ range a) :
    alphaDescent (a + b) (insert a T) = (a + b).choose a * alphaDescent a T := by
  have ha : a ∉ T := fun h ↦ by simpa using hT h
  simp only [alphaDescent_eq_sum_betaDescent, sum_powerset_insert ha, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun U hU ↦ by
    rw [add_comm, betaDescent_add_insert_add_betaDescent ((mem_powerset.1 hU).trans hT)]

/-- **A recursion for the descent classes, counted by inversions**: let no element of `S` exceed
`n`, and for `i ∈ S` let `S_i` be the set of the elements of `S` less than `i`. Then
`(-1) ^ |S| ∑_{D(σ) = S} q ^ inv(σ) = 1 - ∑_{i ∈ S} (-1) ^ |S_i| [n i]_q ∑_{D(τ) = S_i} q ^ inv(τ)`,
where `σ` runs over the permutations of `Fin n`, and `τ` over those of `Fin i`. -/
theorem neg_one_pow_card_mul_sum_descentSubset_eq_pow_card_inversions {R : Type*} [Ring R]
    (q : R) {n : ℕ} {S : Finset ℕ} (hS : ∀ s ∈ S, s ≤ n) :
    (-1) ^ #S * ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = S}, q ^ #(univ.inversions σ) =
      1 - ∑ i ∈ S, (-1) ^ #{j ∈ S | j < i} * (gaussianBinomial q n i *
        ∑ τ ∈ {τ : Equiv.Perm (Fin i) | descentSubset τ = {j ∈ S | j < i}},
          q ^ #(univ.inversions τ)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [-descentSubset_eq_empty_iff, sum_descentSubset_eq_empty_pow_card_inversions]
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ (ha a h).false
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (hS a (mem_insert_self a S))
    have hlt {i : ℕ} (hi : i ∈ S) : {j ∈ insert a S | j < i} = {j ∈ S | j < i} := by
      rw [filter_insert, ite_eq_right (ha i hi).not_gt]
    have hlast : {j ∈ insert a S | j < a} = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
    have hsplit := sum_descentSubset_eq_insert_add_sum_descentSubset_eq_pow_card_inversions q
      (b := b) (fun s hs ↦ mem_range.2 (ha s hs)) (notMem_empty 0)
    simp only [image_empty, union_empty, sum_descentSubset_eq_empty_pow_card_inversions,
      mul_one] at hsplit
    rw [sum_insert haS, sum_congr (s₁ := S) rfl fun i hi ↦ by rw [hlt hi], hlast, ← hsplit,
      card_insert_of_notMem haS]
    simp only [pow_succ', neg_mul, one_mul, mul_add, ih fun s hs ↦ hS s (mem_insert_of_mem hs)]
    abel

end TauCeti
