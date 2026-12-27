/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import TauCeti.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Recognizing cycles and transpositions in a permutation group

This file supplies recognition steps that read off structure of a permutation group from cycle
data. A transitive subgroup of a finite symmetric group whose degree is prime contains a full
cycle. A permutation with exactly one 2-cycle and all its other cycles of odd length has an odd
power that is a transposition, and the exponent is given explicitly as the product of those odd
lengths.

Both feed the recognition of a full symmetric group, which needs a primitive group containing a
transposition: a transitive group of prime degree is primitive, and a transposition is what the
second result produces. In the Galois-theoretic application the cycle pattern of the element fed
to the second result is the degree pattern of a factorization of a polynomial modulo a prime, read
through the Frobenius element.

A subgroup of `Sₙ`, `n ≥ 5`, of index less than `n` contains `Aₙ`. This recognizes the large
subgroups in the low-degree classification, where the order of a subgroup bounds its index.

## Main results

* `TauCeti.card_dvd_natCard_and_natCard_dvd_factorial_of_isPretransitive`: the order of a
  transitive permutation group of degree `n` is a multiple of `n` and a divisor of `n !`.
* `TauCeti.exists_isCycle_mem_of_isPretransitive_of_prime_card`: a transitive permutation group
  of prime degree contains a full cycle.
* `TauCeti.subgroup_eq_top_of_isPretransitive_of_prime_card_of_isSwap_mem`: a transitive
  permutation group of prime degree that contains a transposition is the full symmetric group.
* `TauCeti.alternatingGroup_le_of_isPretransitive_of_orderOf_eq_three`: a transitive subgroup of
  `S₅` containing an element of order `3` contains `A₅`.
* `TauCeti.subgroup_eq_top_of_isPretransitive_of_orderOf_eq_six`: a transitive subgroup of `S₅`
  containing an element of order `6` is the full symmetric group.
* `TauCeti.alternatingGroup_le_of_index_lt`: a subgroup of `Sₙ`, `n ≥ 5`, of index less than
  `n` contains `Aₙ`.
* `TauCeti.eq_alternatingGroup_or_eq_top_of_isPretransitive_of_card_le_three`: a transitive
  subgroup of `Sₙ`, `n ≤ 3`, is `Aₙ` or `Sₙ`.
* `Equiv.Perm.cycleType_eq_two_three_of_orderOf_eq_six`: an order-six permutation on five points
  has cycle type `(2, 3)`.
* `Equiv.Perm.isThreeCycle_of_orderOf_eq_three`: an order-three permutation on five points is a
  three-cycle.
* `Equiv.Perm.cycleType_of_sq_eq_one_of_card_le_six`: an involution on at most six points has
  cycle type `0`, `(2)`, `(2, 2)` or `(2, 2, 2)`.
* `Equiv.Perm.isSwap_pow_prod_erase_two_cycleType_and_odd`: if a permutation has exactly one
  2-cycle and all its other cycles have odd length, an explicit odd power is a transposition.
* `Equiv.Perm.exists_odd_isSwap_pow`: the corresponding existential form.
-/

public section

namespace TauCeti

open MulAction

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The order of a transitive permutation group on a nonempty finite set `α` is a multiple of the
degree `Fintype.card α`, by `TauCeti.natCard_dvd_natCard_of_isPretransitive`, and a divisor of
`(Fintype.card α)!`, by Lagrange's theorem. -/
theorem card_dvd_natCard_and_natCard_dvd_factorial_of_isPretransitive
    (G : Subgroup (Equiv.Perm α)) [IsPretransitive G α] [Nonempty α] :
    Fintype.card α ∣ Nat.card G ∧ Nat.card G ∣ (Fintype.card α).factorial := by
  classical
  refine ⟨by simpa using natCard_dvd_natCard_of_isPretransitive G (X := α), ?_⟩
  simpa [Fintype.card_perm] using Subgroup.card_subgroup_dvd_card G

/-- A transitive permutation group of prime degree contains a full cycle.

The returned permutation has order and support cardinality equal to the degree, so its support
is all of `α`. This is intended as a prime-degree recognition input for the low-degree
classification and for the prime-degree branch of the `Sₙ` realization argument.
-/
theorem exists_isCycle_mem_of_isPretransitive_of_prime_card
    {G : Subgroup (Equiv.Perm α)} (hG : IsPretransitive G α)
    (hp : Nat.Prime (Fintype.card α)) :
    ∃ g : Equiv.Perm α, g ∈ G ∧ g.IsCycle ∧ g.supportFinset = Finset.univ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let a : α := Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hp.ne_zero))
  have horbit : orbit G a = Set.univ :=
    (isPretransitive_iff_orbit_eq_univ a).mp hG
  have hcard : Fintype.card α ∣ Fintype.card G := by
    refine ⟨Fintype.card (stabilizer G a), ?_⟩
    simpa [horbit, Nat.mul_comm] using
      (card_orbit_mul_card_stabilizer_eq_card_group (G := G) a).symm
  let _ : Fact (Fintype.card α).Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (Fintype.card α) hcard
  have horder : orderOf (g : Equiv.Perm α) = Fintype.card α :=
    (Subgroup.orderOf_coe g).trans hg
  have hcycle : (g : Equiv.Perm α).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order'' hp horder
  have hsupport : (g : Equiv.Perm α).supportFinset = Finset.univ :=
    Finset.eq_univ_of_card (g : Equiv.Perm α).supportFinset (hcycle.orderOf.symm.trans horder)
  exact ⟨g, g.property, hcycle, hsupport⟩

/-- A transitive subgroup of a symmetric group of prime degree that contains a transposition is
the full symmetric group, the prime-degree form of Jordan's transposition recognition theorem.

This recognition result identifies Galois groups from an irreducible polynomial and a
factorization pattern exhibiting a transposition. -/
theorem subgroup_eq_top_of_isPretransitive_of_prime_card_of_isSwap_mem
    {β : Type*} [DecidableEq β] {G : Subgroup (Equiv.Perm β)} (hG : IsPretransitive G β)
    (hp : Nat.Prime (Nat.card β)) (g : Equiv.Perm β) (hgSwap : g.IsSwap) (hg : g ∈ G) :
    G = ⊤ := by
  have : Finite β := Nat.finite_of_card_ne_zero hp.ne_zero
  let _ : IsPretransitive G β := hG
  exact Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (IsPreprimitive.of_prime_card hp) g hgSwap hg

/-- A subgroup of the symmetric group on `n ≥ 5` points whose index is less than `n` contains
the alternating group. -/
theorem alternatingGroup_le_of_index_lt (hα : 5 ≤ Nat.card α)
    {H : Subgroup (Equiv.Perm α)} (hH : H.index < Nat.card α) : alternatingGroup α ≤ H := by
  -- The bound on the normal core follows the proof of Mathlib's
  -- `Subgroup.normal_of_index_eq_minFac_card`.
  have hcore : H.normalCore.index ∣ Nat.factorial H.index := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card (toPermHom (Equiv.Perm α) (Equiv.Perm α ⧸ H)).range
  have hne : Nontrivial H.normalCore := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    intro hbot
    rw [hbot, Subgroup.index_bot, Nat.card_perm] at hcore
    exact (Nat.factorial_lt (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)).2 hH |>.not_ge
      (Nat.le_of_dvd (Nat.factorial_pos _) hcore)
  exact (Equiv.Perm.alternatingGroup_le_of_normal hα hne).trans H.normalCore_le

/-- On at most three points every transitive permutation group is the alternating or the full
symmetric group. -/
theorem eq_alternatingGroup_or_eq_top_of_isPretransitive_of_card_le_three
    (G : Subgroup (Equiv.Perm α)) [IsPretransitive G α] (hα : Nat.card α ≤ 3) :
    G = alternatingGroup α ∨ G = ⊤ := by
  rw [Nat.card_eq_fintype_card] at hα
  rcases subsingleton_or_nontrivial α with _ | _
  · exact Or.inr (Subgroup.eq_top_of_card_eq G (by simp [Nat.card_unique]))
  obtain ⟨⟨k, hk⟩, hdvd⟩ := card_dvd_natCard_and_natCard_dvd_factorial_of_isPretransitive G
  have hidx := G.index_mul_card
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] at hidx
  have hpos := Nat.card_pos (α := G)
  have hle := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  refine (?_ : G.index = 2 ∨ G.index = 1).imp Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    Subgroup.index_eq_one.1
  -- The order is a multiple of the degree `n ∈ {2, 3}` dividing `n!`, so the index is `1` or `2`.
  have h2 := Fintype.one_lt_card (α := α)
  interval_cases Fintype.card α <;> simp only [Nat.factorial] at hidx hle <;>
    interval_cases Nat.card G <;> omega

/-- If a permutation has exactly one cycle of length two and every other cycle has odd length,
then raising it to the product of those other cycle lengths gives a transposition.

The exponent is itself odd. This is the cycle-theoretic step used to turn a factorization pattern
with one quadratic factor and only odd-degree remaining factors into a transposition in a Galois
group. -/
theorem _root_.Equiv.Perm.isSwap_pow_prod_erase_two_cycleType_and_odd {σ : Equiv.Perm α}
    (htwo : σ.cycleType.count 2 = 1)
    (hodd : ∀ n ∈ σ.cycleType, n ≠ 2 → Odd n) :
    (σ ^ (σ.cycleType.erase 2).prod).IsSwap ∧ Odd (σ.cycleType.erase 2).prod := by
  have hmem : 2 ∈ σ.cycleType := Multiset.count_pos.mp (by omega)
  obtain ⟨c, τ, hσ, hdisj, hc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hmem
  have hcSwap : c.IsSwap := Equiv.Perm.card_supportFinset_eq_two.mp hcard
  have hcycleType : σ.cycleType = {2} + τ.cycleType := by
    rw [hσ, hdisj.cycleType_mul, hc.cycleType, hcard]
  have herase : σ.cycleType.erase 2 = τ.cycleType := by
    rw [hcycleType]
    simp
  have htwoτ : 2 ∉ τ.cycleType := by
    rw [← Multiset.count_eq_zero]
    have : 1 + τ.cycleType.count 2 = 1 := by
      simpa [hcycleType] using htwo
    omega
  have hoddτ : ∀ n ∈ τ.cycleType, Odd n := by
    intro n hn
    have hnσ : n ∈ σ.cycleType := by
      rw [hcycleType, Multiset.mem_add]
      exact Or.inr hn
    exact (hodd n hnσ) (fun hn2 ↦ htwoτ (hn2 ▸ hn))
  have hkodd : Odd τ.cycleType.prod :=
    Multiset.prod_induction Odd τ.cycleType (fun _ _ ha hb ↦ ha.mul hb) (by simp) hoddτ
  have hτpow : τ ^ τ.cycleType.prod = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr fun _ hn ↦ Multiset.dvd_prod hn
  have hcpow : c ^ τ.cycleType.prod = c := by
    have hmod : τ.cycleType.prod ≡ 1 [MOD orderOf c] := by
      rw [hcSwap.orderOf, Nat.ModEq, Nat.odd_iff.mp hkodd]
    exact ((pow_eq_pow_iff_modEq).mpr hmod).trans (pow_one c)
  rw [herase, hσ, hdisj.commute.mul_pow, hcpow, hτpow, mul_one]
  exact ⟨hcSwap, hkodd⟩

/-- A permutation with exactly one 2-cycle and all remaining cycle lengths odd has an odd power
that is a transposition. -/
theorem _root_.Equiv.Perm.exists_odd_isSwap_pow {σ : Equiv.Perm α}
    (htwo : σ.cycleType.count 2 = 1)
    (hodd : ∀ n ∈ σ.cycleType, n ≠ 2 → Odd n) :
    ∃ k, Odd k ∧ (σ ^ k).IsSwap := by
  have h := σ.isSwap_pow_prod_erase_two_cycleType_and_odd htwo hodd
  exact ⟨(σ.cycleType.erase 2).prod, h.2, h.1⟩

/-- A permutation of order `6` on five points has cycle type `(2, 3)`: it is the product of a
transposition and a three-cycle. -/
theorem _root_.Equiv.Perm.cycleType_eq_two_three_of_orderOf_eq_six {σ : Equiv.Perm α}
    (hcard : Fintype.card α = 5) (hσ : orderOf σ = 6) : σ.cycleType = {2, 3} := by
  have hsum : σ.cycleType.sum ≤ 5 := hcard ▸ σ.sum_cycleType_le
  have h2 : ∀ n ∈ σ.cycleType, 2 ≤ n := fun _ ↦ Equiv.Perm.two_le_of_mem_cycleType
  have hdvd : ∀ n ∈ σ.cycleType, n = 2 ∨ n = 3 := by
    intro n hn
    have hnd : n ∣ 6 := hσ ▸ Equiv.Perm.dvd_of_mem_cycleType hn
    have := h2 n hn
    have : n ≤ 5 := (Multiset.le_sum_of_mem hn).trans hsum
    interval_cases n <;> omega
  have hex : ∀ p, p = 2 ∨ p = 3 → p ∈ σ.cycleType := by
    intro p hp
    by_contra h
    have : σ.cycleType.lcm ∣ 5 - p := Multiset.lcm_dvd.mpr fun n hn ↦ by
      rcases hdvd n hn with rfl | rfl <;> rcases hp with rfl | rfl <;> simp_all
    rw [Equiv.Perm.lcm_cycleType, hσ] at this
    rcases hp with rfl | rfl <;> omega
  have hle : ({2, 3} : Multiset ℕ) ≤ σ.cycleType :=
    (Multiset.le_iff_subset (by decide)).2 (by simp [hex])
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  have := Multiset.card_nsmul_le_sum h2
  simp only [smul_eq_mul] at this
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  omega

/-- An involution on at most six points is the identity, a transposition, a double transposition or
a triple transposition. -/
theorem _root_.Equiv.Perm.cycleType_of_sq_eq_one_of_card_le_six {σ : Equiv.Perm α}
    (hcard : Fintype.card α ≤ 6) (hσ : σ ^ 2 = 1) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {2, 2, 2} := by
  have h := Equiv.Perm.cycleType_of_pow_prime_eq_one hσ
  have hle := σ.sum_cycleType_le
  rw [h, Multiset.sum_replicate, smul_eq_mul] at hle
  rw [h]
  generalize σ.cycleType.card = k at hle
  have hk : k ≤ 3 := by omega
  interval_cases k <;> simp [Multiset.replicate_succ]

/-- A permutation of order `3` on five points is a three-cycle. -/
theorem _root_.Equiv.Perm.isThreeCycle_of_orderOf_eq_three {σ : Equiv.Perm α}
    (hcard : Fintype.card α = 5) (hσ : orderOf σ = 3) : Equiv.Perm.IsThreeCycle σ := by
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (hσ ▸ Nat.prime_three)
  have hn0 : n = 0 := by
    have hsum := σ.sum_cycleType_le
    rw [hn, hσ, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, hcard] at hsum
    omega
  simp [Equiv.Perm.IsThreeCycle, hn, hσ, hn0]

/-- **A transitive subgroup of `S₅` containing an element of order `3` contains the alternating
group.** On five points an element of order `3` is a three-cycle, so a primitive criterion
applies: a primitive subgroup of `Sₙ`, `n ≥ 3`, containing a three-cycle contains `Aₙ`. -/
theorem alternatingGroup_le_of_isPretransitive_of_orderOf_eq_three
    (hcard : Fintype.card α = 5) {G : Subgroup (Equiv.Perm α)} (hG : IsPretransitive G α)
    {σ : Equiv.Perm α} (hσ : orderOf σ = 3) (hg : σ ∈ G) : alternatingGroup α ≤ G := by
  let _ : IsPretransitive G α := hG
  refine Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (IsPreprimitive.of_prime_card ?_)
    (Equiv.Perm.isThreeCycle_of_orderOf_eq_three hcard hσ) hg
  rw [Nat.card_eq_fintype_card, hcard]
  exact Nat.prime_five

/-- **A transitive subgroup of `S₅` containing an element of order `6` is the full symmetric
group.** On five points an element of order `6` is the product of a transposition and a
three-cycle, so some odd power of it is a transposition and the transposition criterion
applies. -/
theorem subgroup_eq_top_of_isPretransitive_of_orderOf_eq_six
    {β : Type*} (hcard : Nat.card β = 5) {G : Subgroup (Equiv.Perm β)}
    (hG : IsPretransitive G β) {σ : Equiv.Perm β} (hσ : orderOf σ = 6) (hg : σ ∈ G) :
    G = ⊤ := by
  classical
  let _ : Finite β := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype β := Fintype.ofFinite β
  have hct : σ.cycleType = {2, 3} :=
    Equiv.Perm.cycleType_eq_two_three_of_orderOf_eq_six (by simpa using hcard) hσ
  obtain ⟨k, -, hswap⟩ := Equiv.Perm.exists_odd_isSwap_pow (σ := σ) (by simp [hct])
    fun n hn hn2 => by
    rw [hct] at hn
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hn
    obtain rfl | rfl := hn
    · exact absurd rfl hn2
    · exact ⟨1, by omega⟩
  refine subgroup_eq_top_of_isPretransitive_of_prime_card_of_isSwap_mem hG ?_ (σ ^ k) hswap
    (pow_mem hg k)
  exact hcard ▸ Nat.prime_five

end TauCeti
