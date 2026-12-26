/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Data.Nat.Factorization.PrimePow
import TauCeti.GroupTheory.GroupAction.FixedBy
import TauCeti.GroupTheory.Perm.FixedBy
import TauCeti.GroupTheory.Presentation.PowerConjugate.NormalForm
import TauCeti.GroupTheory.Sylow.Basic

/-!
# The point stabilizers in the Mathieu group M₂₄

The stabilizer of a letter in the permutation model `M24` has order `10200960`.
On the full set of 24 letters the number of fixed letters of each element of this
stabilizer depends only on its order. This fails in the whole group, where some
involutions are fixed-point-free.

* `TauCeti.Sporadic.card_stabilizer_M24` computes the order of each point stabilizer.
* `TauCeti.Sporadic.card_fixedBy_stabilizer_M24` gives the twelve possible pairs of
  element order and fixed-letter count.

Transitivity reduces the calculation to the stabilizer of zero. For each prime dividing
its order we give generators of one Sylow subgroup as words in the ATLAS generators of
`M24`. As in the simplicity proof for `M12` in
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.Twelve.Simple`, we verify triangular
power-conjugate relations and enumerate the resulting bounded normal forms.
`Sylow.exists_isConj_of_orderOf_dvd_pow` then covers all elements of prime-power order.
For mixed orders we use induction and compare the counts for `g ^ p` and `g ^ q`,
where `p` and `q` are distinct prime divisors of the order of `g`.
-/

open MulAction

namespace TauCeti.Sporadic

/-- The stabilizer of any letter in the 24-point Mathieu group has order `10200960`. -/
public theorem card_stabilizer_M24 (x : Fin 24) :
    Nat.card (stabilizer M24 x) = 10200960 := by
  have h := (stabilizer M24 x).index_mul_card
  rw [index_stabilizer_of_transitive, Nat.card_fin, card_M24] at h
  omega

namespace M24

private abbrev H := stabilizer M24 (0 : Fin 24)

private def rows : Finset (ℕ × ℕ) :=
  {(1, 24), (2, 8), (3, 6), (4, 4), (5, 4), (6, 2), (7, 3), (8, 2), (11, 2),
    (14, 1), (15, 1), (23, 1)}

/-! ### Generators in the stabilizer of zero

The first seven permutations are involutions preserving the octad
`{0, 1, 2, 3, 4, 10, 16, 23}`. They fix `0` and `1` and preserve the pair `{2, 3}`
and the partition of the remaining four letters into `{4, 10}` and `{16, 23}`.
These conditions guided the search for the Sylow 2-subgroup. The next two permutations
are commuting elements of order three. Each remaining Sylow subgroup is cyclic.

We use tables of images and inverse images to keep kernel evaluation of the normal
forms cheap. In the words that certify the tables, `0, 1, 2` stand for `a, b, b⁻¹`.
-/

private def genTable : Fin 13 → Equiv.Perm (Fin 24) :=
  ![Function.Involutive.toPerm
      ![0, 1, 2, 3, 16, 22, 9, 8, 7, 6, 23, 17, 15, 14, 13, 12, 4, 11, 18, 19, 20, 21, 5, 10]
      (by unfold Function.Involutive; decide),
    Function.Involutive.toPerm
      ![0, 1, 3, 2, 10, 5, 15, 14, 12, 13, 4, 11, 8, 9, 7, 6, 16, 22, 19, 18, 20, 21, 17, 23]
      (by unfold Function.Involutive; decide),
    Function.Involutive.toPerm
      ![0, 1, 3, 2, 4, 18, 8, 7, 6, 9, 10, 19, 12, 14, 13, 15, 23, 21, 5, 11, 22, 17, 20, 16]
      (by unfold Function.Involutive; decide),
    Function.Involutive.toPerm
      ![0, 1, 2, 3, 4, 18, 14, 12, 13, 15, 10, 19, 7, 8, 6, 9, 16, 20, 5, 11, 17, 22, 21, 23]
      (by unfold Function.Involutive; decide),
    Function.Involutive.toPerm
      ![0, 1, 2, 3, 4, 20, 15, 13, 12, 14, 10, 21, 8, 7, 9, 6, 16, 18, 17, 22, 5, 11, 19, 23]
      (by unfold Function.Involutive; decide),
    Function.Involutive.toPerm
      ![0, 1, 2, 3, 4, 14, 18, 21, 19, 20, 10, 13, 22, 11, 5, 17, 16, 15, 6, 8, 9, 7, 12, 23]
      (by unfold Function.Involutive; decide),
    Function.Involutive.toPerm
      ![0, 1, 2, 3, 4, 12, 21, 18, 20, 19, 10, 15, 5, 17, 22, 11, 16, 13, 7, 9, 8, 6, 14, 23]
      (by unfold Function.Involutive; decide),
    ⟨![0, 2, 17, 11, 4, 5, 18, 7, 8, 19, 10, 22, 20, 9, 21, 6, 14, 1, 15, 13, 23, 16, 3, 12],
      ![0, 17, 1, 22, 4, 5, 15, 7, 8, 13, 10, 3, 23, 19, 16, 18, 21, 2, 6, 9, 12, 14, 11, 20],
      by decide, by decide⟩,
    ⟨![0, 17, 1, 9, 4, 10, 18, 7, 5, 21, 8, 19, 12, 14, 22, 6, 11, 2, 15, 16, 20, 3, 13, 23],
      ![0, 2, 17, 21, 4, 8, 15, 7, 10, 3, 5, 16, 12, 22, 13, 18, 19, 1, 6, 11, 20, 9, 14, 23],
      by decide, by decide⟩,
    ⟨![0, 2, 19, 3, 17, 13, 11, 15, 4, 9, 12, 22, 5, 14, 10, 8, 6, 7, 18, 21, 1, 20, 23, 16],
      ![0, 20, 1, 3, 8, 12, 16, 17, 15, 9, 14, 6, 10, 5, 13, 7, 23, 4, 18, 2, 21, 19, 11, 22],
      by decide, by decide⟩,
    ⟨![0, 3, 6, 9, 21, 23, 10, 5, 4, 17, 12, 11, 14, 19, 13, 20, 15, 16, 8, 2, 1, 7, 22, 18],
      ![0, 20, 19, 1, 8, 7, 2, 21, 18, 3, 6, 11, 10, 14, 12, 16, 17, 9, 23, 13, 15, 4, 22, 5],
      by decide, by decide⟩,
    ⟨![0, 18, 19, 7, 1, 21, 11, 8, 17, 2, 13, 15, 23, 14, 20, 5, 12, 4, 10, 16, 3, 9, 22, 6],
      ![0, 4, 9, 20, 17, 15, 23, 3, 7, 21, 18, 6, 16, 10, 13, 11, 19, 8, 1, 2, 14, 5, 22, 12],
      by decide, by decide⟩,
    ⟨![0, 11, 5, 8, 10, 3, 1, 14, 7, 12, 17, 20, 2, 6, 16, 4, 13, 18, 19, 23, 15, 22, 9, 21],
      ![0, 6, 12, 5, 15, 2, 13, 8, 3, 22, 4, 1, 9, 16, 7, 20, 14, 10, 17, 18, 11, 23, 21, 19],
      by decide, by decide⟩]

private def genWord : Fin 13 → List (Fin 3) :=
  ![[1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0,
      2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0],
    [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0,
      1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0],
    [0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2,
      0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
    [1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0,
      1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2],
    [0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1,
      0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2],
    [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0,
      1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2],
    [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0,
      2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1],
    [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0],
    [0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2],
    [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2],
    [0, 1]]

private theorem genTable_eq : ∀ i, genTable i = ((genWord i).map ![a, b, b⁻¹]).prod := by
  decide +kernel

private theorem genTable_mem (i : Fin 13) : genTable i ∈ M24 := by
  rw [genTable_eq]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  fin_cases j
  · exact a_mem
  · exact b_mem
  · exact M24.inv_mem b_mem

private def gen (i : Fin 13) : H :=
  ⟨⟨genTable i, genTable_mem i⟩, by
    have h : ∀ j, genTable j 0 = 0 := by decide +kernel
    rw [mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]
    exact h i⟩

/-! ### Bounded normal forms for the six subgroups -/

private abbrev prime : Fin 6 → ℕ := ![2, 3, 5, 7, 11, 23]

private abbrev numGens : Fin 6 → ℕ := ![7, 2, 1, 1, 1, 1]

private def generators (t : Fin 6) (i : Fin (numGens t)) : H :=
  gen ⟨(![0, 7, 9, 10, 11, 12] t : ℕ) + i, by fin_cases t <;> simp [numGens] at * <;> omega⟩

private abbrev Exponents (t : Fin 6) := Fin (numGens t) → Fin (prime t)

-- Compute the product in the public normal-form equation, since the body of
-- `powerConjugateNormalForm` is hidden across the module boundary.
private def word (t : Fin 6) (e : Exponents t) : H :=
  (List.ofFn fun i ↦ generators t i ^ (e i : ℕ)).reverse.prod

-- Only noncommuting pairs need explicit exponents.
private def conjTwo (i j : Fin 7) : Fin 7 → Fin 2 :=
  match i.val, j.val with
  | 0, 1 => ![0, 0, 1, 0, 1, 1, 1]
  | 0, 2 => ![0, 1, 0, 0, 1, 0, 0]
  | 0, 3 => ![0, 0, 0, 1, 0, 1, 1]
  | 0, 4 => ![0, 0, 0, 0, 1, 1, 1]
  | 0, 5 => ![0, 0, 0, 1, 1, 1, 0]
  | 0, 6 => ![0, 0, 0, 1, 1, 0, 1]
  | 1, 2 => ![0, 0, 1, 1, 1, 1, 1]
  | 1, 3 => ![0, 0, 0, 0, 1, 1, 1]
  | 1, 5 => ![0, 0, 0, 1, 0, 0, 1]
  | 1, 6 => ![0, 0, 0, 0, 1, 0, 1]
  | 2, 4 => ![0, 0, 0, 1, 0, 1, 1]
  | 2, 5 => ![0, 0, 0, 0, 1, 0, 1]
  | 2, 6 => ![0, 0, 0, 1, 0, 0, 1]
  | _, _ => fun k ↦ if k = j then 1 else 0

private def conjugate : (t : Fin 6) → Fin (numGens t) → Fin (numGens t) → Exponents t
  | ⟨0, _⟩ => conjTwo
  | ⟨1, _⟩ => fun _ j k ↦ if k = j then (1 : Fin 3) else (0 : Fin 3)
  | ⟨2, _⟩ => fun _ _ _ ↦ (0 : Fin 5)
  | ⟨3, _⟩ => fun _ _ _ ↦ (0 : Fin 7)
  | ⟨4, _⟩ => fun _ _ _ ↦ (0 : Fin 11)
  | ⟨5, _⟩ => fun _ _ _ ↦ (0 : Fin 23)

private theorem pow_mem (t : Fin 6) (i : Fin (numGens t)) :
    generators t i ^ prime t ∈ generatorSuffix (generators t) (i.val + 1) := by
  have h : ∀ u j, generators u j ^ prime u = 1 := by decide +kernel
  rw [h]
  exact Subgroup.one_mem _

private theorem conj_mem (t : Fin 6) (i j : Fin (numGens t)) (hij : i < j) :
    generators t i * generators t j * (generators t i)⁻¹ ∈
      generatorSuffix (generators t) (i.val + 1) := by
  have heq : ∀ u a b, a < b →
      generators u a * generators u b * (generators u a)⁻¹ = word u (conjugate u a b) := by
    decide +kernel
  have hzero : ∀ u a b k, a < b → k.val < a.val + 1 → (conjugate u a b k).val = 0 := by
    decide +kernel
  rw [heq t i j hij]
  simpa only [word, coe_powerConjugateNormalForm] using
    powerConjugateNormalForm_mem_generatorSuffix (generators t) (fun _ ↦ prime t)
      (conjugate t i j) (i.val + 1) (fun k hk ↦ hzero t i j k hij hk)

-- Values at just two letters distinguish the words in each subgroup.
private def images (g : H) : Fin 24 × Fin 24 := (g • 5, g • 6)

private theorem word_injective (t : Fin 6) : Function.Injective (word t) := by
  have h : ∀ u, (Finset.univ.image (images ∘ word u)).card =
      (Finset.univ : Finset (Exponents u)).card := by decide +kernel
  exact fun e f he ↦ Finset.card_image_iff.mp (h t) (Finset.mem_univ e) (Finset.mem_univ f)
    (congrArg images he)

private theorem prime_isPrime : ∀ t, (prime t).Prime := by decide

private theorem card_closure_generators (t : Fin 6) :
    Nat.card (Subgroup.closure (Set.range (generators t))) =
      prime t ^ (Nat.card H).factorization (prime t) := by
  have h := (powerConjugateNormalForm_injective_iff (generators t)
    (fun _ ↦ prime t) (fun _ ↦ (prime_isPrime t).pos) (pow_mem t) (conj_mem t)).mp
      (fun e f he ↦ word_injective t (by
        simpa only [word, coe_powerConjugateNormalForm] using congrArg Subtype.val he))
  have hfac : (Nat.card H).factorization (prime t) = numGens t := by
    rw [card_stabilizer_M24, ← Nat.primeFactorsList_count_eq]
    exact (by decide +kernel : ∀ u, (Nat.primeFactorsList 10200960).count (prime u) = numGens u) t
  rw [hfac]
  simpa using h

private theorem word_check : ∀ t e, ∃ r ∈ rows,
    r.2 = 24 - ((word t e).val.val.supportFinset).card ∧
    0 < r.1 ∧ word t e ^ r.1 = 1 ∧ ∀ m < r.1, 0 < m → word t e ^ m ≠ 1 := by
  decide +kernel

private theorem word_mem_rows (t : Fin 6) (e : Exponents t) :
    (orderOf (word t e), Nat.card (fixedBy (Fin 24) (word t e))) ∈ rows := by
  obtain ⟨r, hr, hcount, hpos, hpow, hmin⟩ := word_check t e
  have hfix : fixedBy (Fin 24) (word t e) = fixedBy (Fin 24) (word t e).val.val := by
    ext x
    simp only [mem_fixedBy, Subgroup.smul_def]
  rw [(orderOf_eq_iff hpos).mpr ⟨hpow, hmin⟩, hfix, Equiv.Perm.natCard_fixedBy,
    Fintype.card_fin, ← hcount]
  exact hr

private theorem exists_prime_index {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card H) :
    ∃ t, prime t = p := by
  rw [card_stabilizer_M24] at hd
  have h : (10200960 : ℕ).primeFactors = Finset.univ.image prime := by decide +kernel
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (h ▸ hp.mem_primeFactors hd (by decide))
  exact ⟨t, ht⟩

private theorem mem_rows_of_isPrimePow (g : H) (hg : IsPrimePow (orderOf g)) :
    (orderOf g, Nat.card (fixedBy (Fin 24) g)) ∈ rows := by
  obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff _).mp hg
  obtain ⟨t, rfl⟩ := exists_prime_index hp
    ((dvd_pow_self _ hk.ne').trans (heq.symm ▸ orderOf_dvd_natCard g))
  let : Fact (prime t).Prime := ⟨hp⟩
  let P := Sylow.ofCard _ (card_closure_generators t)
  obtain ⟨y, hy⟩ := P.exists_isConj_of_orderOf_dvd_pow heq.symm.dvd
  have hmem : (y : H) ∈ Subgroup.closure (Set.range (generators t)) := by
    rw [← Sylow.coe_ofCard _ (card_closure_generators t)]
    exact y.property
  obtain ⟨e, he⟩ := (mem_closure_iff_exists_powerConjugateNormalForm (generators t)
    (fun _ ↦ prime t) (fun _ ↦ hp.pos) (pow_mem t) (conj_mem t)).mp hmem
  obtain ⟨c, hc⟩ := isConj_iff.mp hy
  rw [← hc, ← smul_fixedBy, Set.natCard_smul_set, ← MulAut.conj_apply, MulEquiv.orderOf_eq,
    ← he]
  simpa only [word, coe_powerConjugateNormalForm] using word_mem_rows t e

/-! ### Mixed orders

If a prime `p` divides the order of `g`, raising `g` to the power `p` divides its order by `p`
and adds a multiple of `p` to its fixed-letter count. Two distinct prime divisors
therefore give two rows with the same original order and compatible counts.
Among the rows of our table this leaves only orders 6, 14 and 15.
-/

private theorem mixed_check : ∀ i j, prime i ≠ prime j →
    ∀ a ∈ rows, ∀ b ∈ rows, prime i * a.1 = prime j * b.1 →
    ∀ f < a.2 + 1, (0 < f ∧ f ≤ b.2 ∧ prime i ∣ a.2 - f ∧ prime j ∣ b.2 - f) →
      (prime i * a.1, f) ∈ rows := by
  decide +kernel

private theorem power_row (g : H) {p : ℕ} (hp : p ∈ (orderOf g).primeFactors)
    (ih : ∀ m < orderOf g, ∀ h : H, orderOf h = m → (m, Nat.card (fixedBy (Fin 24) h)) ∈ rows) :
    ∃ r ∈ rows, p * r.1 = orderOf g ∧ Nat.card (fixedBy (Fin 24) g) ≤ r.2 ∧
      p ∣ r.2 - Nat.card (fixedBy (Fin 24) g) := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpow := orderOf_pow_of_dvd hp.ne_zero hd
  have hlt := Nat.div_lt_self (orderOf_pos g) hp.one_lt
  obtain ⟨k, hk⟩ := exists_natCard_fixedBy_pow_eq_add_mul (g := g) (α := Fin 24) hp
    (Set.toFinite _)
  refine ⟨_, ih _ hlt (g ^ p) hpow, Nat.mul_div_cancel' hd, ?_, ?_⟩
  all_goals simp only [hk, Nat.le_add_right, Nat.add_sub_cancel_left, dvd_mul_right]

private theorem mem_rows (g : H) : (orderOf g, Nat.card (fixedBy (Fin 24) g)) ∈ rows := by
  induction hn : orderOf g using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    subst n
    by_cases hone : orderOf g = 1
    · rw [orderOf_eq_one_iff.mp hone, orderOf_one, fixedBy_one_eq_univ, Nat.card_univ, Nat.card_fin]
      decide
    by_cases hpp : IsPrimePow (orderOf g)
    · exact mem_rows_of_isPrimePow g hpp
    have hpos := orderOf_pos g
    obtain ⟨p, hp, q, hq, hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le
      (show 2 ≤ orderOf g by omega)).mp hpp
    have index (r : ℕ) (hr : r ∈ (orderOf g).primeFactors) : ∃ i, prime i = r :=
      exists_prime_index (Nat.prime_of_mem_primeFactors hr)
        ((Nat.dvd_of_mem_primeFactors hr).trans (orderOf_dvd_natCard g))
    obtain ⟨i, rfl⟩ := index p hp
    obtain ⟨j, rfl⟩ := index q hq
    obtain ⟨a, ha, hna, hfa, hda⟩ := power_row g hp ih
    obtain ⟨b, hb, hnb, hfb, hdb⟩ := power_row g hq ih
    have hf : 0 < Nat.card (fixedBy (Fin 24) g) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨0, mem_stabilizer_iff.mp g.property⟩⟩, inferInstance⟩
    rw [← hna]
    exact mixed_check i j hpq a ha b hb (hna.trans hnb.symm) _ (Nat.lt_succ_of_le hfa)
      ⟨hf, hfb, hda, hdb⟩

end M24

/-- In a point stabilizer of `M24`, the order of an element determines its number of
fixed letters, counting the stabilized letter as well. -/
public theorem card_fixedBy_stabilizer_M24 (x : Fin 24) (g : stabilizer M24 x) :
    (orderOf g, Nat.card (fixedBy (Fin 24) g)) ∈
      ({(1, 24), (2, 8), (3, 6), (4, 4), (5, 4), (6, 2), (7, 3), (8, 2), (11, 2),
        (14, 1), (15, 1), (23, 1)} : Finset (ℕ × ℕ)) := by
  obtain ⟨c, hc⟩ := exists_smul_eq M24 x (0 : Fin 24)
  have h := M24.mem_rows (stabilizerEquivStabilizer hc.symm g)
  have hfix {y : Fin 24} (u : stabilizer M24 y) :
      fixedBy (Fin 24) u = fixedBy (Fin 24) (u : M24) := by
    ext i
    simp only [mem_fixedBy, Subgroup.smul_def]
  rw [MulEquiv.orderOf_eq, hfix, stabilizerEquivStabilizer_apply, MulAut.conj_apply,
    ← smul_fixedBy, Set.natCard_smul_set, ← hfix g] at h
  exact h

end TauCeti.Sporadic
