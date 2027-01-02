/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.GroupTheory.PGroup
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors
import TauCeti.Data.Multiset.Sort
import TauCeti.Data.ZMod.PiReverse
import TauCeti.GroupTheory.ExponentPrime.Basic

/-!
# Partition classes of finite abelian `p`-groups

A finite abelian `p`-group of order `p ^ n` is determined up to isomorphism by a partition
`λ = (λ₁ ≥ λ₂ ≥ ⋯)` of `n`: it is isomorphic to exactly one of the groups
`A_λ = ZMod (p ^ λ₁) × ZMod (p ^ λ₂) × ⋯`. The type `TauCeti.FinAbPGroupClass` of pairs
`(n, λ)` is therefore a carrier for the isomorphism classes of finite abelian `p`-groups, for
every prime `p` at once, and `TauCeti.FinAbPGroupClass.toGroup p A` is the standard
representative of the class `A`. Probability laws on finite abelian `p`-groups, such as the
Cohen–Lenstra measure, and their surjection moments are sums over this carrier.

## Main definitions

* `TauCeti.FinAbPGroupClass`: pairs `(n, λ)` of a natural number and a partition of it.
* `TauCeti.FinAbPGroupClass.toGroup`: the product of the cyclic groups `ZMod (p ^ λᵢ)`, the parts
  taken in decreasing order.
* The class `0 = (0, ∅)` of the trivial group.
* `TauCeti.FinAbPGroupClass.columnClass r`: the class `(1^r)` of the elementary abelian group of
  rank `r`.

## Main results

* `TauCeti.FinAbPGroupClass.nonempty_toGroup_addEquiv_of_sort_eq`: the representative as an
  explicit product of cyclic groups, for a given list of the parts in decreasing order.
* `TauCeti.FinAbPGroupClass.card_toGroup`: the representative of `(n, λ)` has order `p ^ n`.
* `TauCeti.FinAbPGroupClass.invariantFactors_toGroup`: its invariant factors are the powers
  `p ^ λᵢ`, in increasing order.
* `TauCeti.FinAbPGroupClass.card_torsionBy_pow`: exactly `p ^ ∑ᵢ min k λᵢ` of its elements are
  killed by `p ^ k`; in particular `card_torsionBy_prime` counts `p ^ (number of parts)` elements
  killed by `p`.
* `TauCeti.FinAbPGroupClass.existsUnique_nonempty_addEquiv_toGroup`: every finite abelian
  `p`-group is isomorphic to the representative of exactly one class.
* `TauCeti.FinAbPGroupClass.existsUnique_partition_nonempty_addEquiv`: a commutative group of
  order `p ^ m` is isomorphic to the representative of exactly one partition of `m`.
* `TauCeti.FinAbPGroupClass.nonempty_addEquiv_toGroup_iff`: distinct classes have
  non-isomorphic representatives.
* `TauCeti.FinAbPGroupClass.nonempty_addEquiv_toGroup_columnClass_iff`: a commutative group is of
  type `(1^r)` exactly when it has order `p ^ r` and is killed by `p`.

## Proof

The representative is a product of cyclic groups `ZMod (p ^ λᵢ)`, and reversing the order of its
factors turns it into a product over the divisibility chain `p ^ λ_last ∣ ⋯ ∣ p ^ λ₁`, so its
invariant factors (`TauCeti.AddCommGroup.invariantFactors`) are the powers `p ^ λᵢ` in increasing
order. Uniqueness follows because the invariant factors are a complete isomorphism invariant and
`e ↦ p ^ e` is injective for `p > 1`. Conversely the invariant factors of a finite abelian
`p`-group divide its order `p ^ n`, so they are powers of `p` and their exponents form a partition
of `n` whose representative has the same invariant factors. (For products indexed by arbitrary
finite types, the uniqueness of the exponents up to reindexing is
`ZMod.exists_equiv_exponents_of_pi_pow_addEquiv`; invariant factors give existence as well.)

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §8.1.
* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, §2.
-/

public section

namespace TauCeti

/-- The isomorphism classes of finite abelian `p`-groups, as pairs `(n, λ)` of a natural number
`n` and a partition `λ` of `n`. For a prime `p` the class `(n, λ)` is the class of
`FinAbPGroupClass.toGroup p (n, λ)`, a group of order `p ^ n`; the empty partition of `0` is the
class of the trivial group. -/
abbrev FinAbPGroupClass := Σ n, Nat.Partition n

namespace FinAbPGroupClass

/-- The standard representative `ZMod (p ^ λ₁) × ZMod (p ^ λ₂) × ⋯` of the class `(n, λ)`, the
product of the cyclic groups `ZMod (p ^ λᵢ)` over the parts of `λ` listed in decreasing
order. -/
abbrev toGroup (p : ℕ) (A : FinAbPGroupClass) :=
  (i : Fin (A.2.parts.sort (· ≥ ·)).length) → ZMod (p ^ (A.2.parts.sort (· ≥ ·))[i])

/-- If `l` is the list of the parts of a class in decreasing order, then the representative of the
class is isomorphic to the product of the cyclic groups `ZMod (p ^ e)` over the entries `e` of `l`.
For a concrete class this turns the representative into an explicit product. -/
theorem nonempty_toGroup_addEquiv_of_sort_eq (p : ℕ) {A : FinAbPGroupClass} {l : List ℕ}
    (h : A.2.parts.sort (· ≥ ·) = l) :
    Nonempty (toGroup p A ≃+ ((i : Fin l.length) → ZMod (p ^ l[i]))) := by
  subst h
  exact ⟨.refl _⟩

/-- The class `(0, ∅)` of the trivial group. -/
instance : Zero FinAbPGroupClass := ⟨⟨0, default⟩⟩

@[simp]
theorem fst_zero : (0 : FinAbPGroupClass).1 = 0 := (rfl)

/-- A class is trivial exactly when its partition is a partition of `0`. -/
theorem eq_zero_iff {A : FinAbPGroupClass} : A = 0 ↔ A.1 = 0 := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ sigmaPartition_ext ?_⟩
  obtain ⟨n, μ⟩ := A
  subst h
  simp

/-- The representative of a class has order `p ^ n`. -/
@[simp]
theorem card_toGroup (p : ℕ) (A : FinAbPGroupClass) : Nat.card (toGroup p A) = p ^ A.1 := by
  simp only [Nat.card_pi, Nat.card_zmod, Finset.prod_pow_eq_pow_sum, Fin.getElem_fin,
    Fin.sum_univ_getElem]
  rw [← Multiset.sum_coe, Multiset.sort_eq, A.2.parts_sum]

/-- The representative of the trivial class is the trivial group. -/
instance (p : ℕ) : Subsingleton (toGroup p 0) := by
  have : IsEmpty (Fin ((0 : FinAbPGroupClass).2.parts.sort (· ≥ ·)).length) := by
    rw [Nat.Partition.partition_zero_parts, Multiset.sort_zero]
    exact inferInstanceAs (IsEmpty (Fin 0))
  infer_instance

/-- For `p > 1`, the representative of a class is trivial exactly when the class is `0`. -/
theorem subsingleton_toGroup_iff {p : ℕ} (hp : 1 < p) {A : FinAbPGroupClass} :
    Subsingleton (toGroup p A) ↔ A = 0 := by
  have : NeZero p := ⟨by omega⟩
  rw [← Finite.card_le_one_iff_subsingleton, card_toGroup, eq_zero_iff, ← pow_zero p,
    Nat.pow_le_pow_iff_right hp, Nat.le_zero]

/-- For `p > 1`, the invariant factors of the representative of `(n, λ)` are the powers
`p ^ λᵢ`, the parts of `λ` listed in increasing order. -/
theorem invariantFactors_toGroup {p : ℕ} [NeZero p] (hp : p ≠ 1) (A : FinAbPGroupClass) :
    AddCommGroup.invariantFactors (toGroup p A) = A.2.parts.sort.map (p ^ ·) := by
  have hp' : 1 < p := by have := NeZero.ne p; omega
  rw [← Multiset.reverse_sort_swap (· ≤ ·)]
  refine AddCommGroup.invariantFactors_eq_iff.2 ⟨?_, ?_, ⟨?_⟩⟩
  · exact List.pairwise_map.2 ((List.pairwise_reverse.2 (Multiset.pairwise_sort _ _)).imp
      fun h ↦ pow_dvd_pow p h)
  · simp only [List.mem_map, List.mem_reverse, Multiset.mem_sort, forall_exists_index, and_imp]
    rintro _ e he rfl
    exact Nat.one_lt_pow (A.2.parts_pos he).ne' hp'
  · -- Reindex the factors along `List.map (p ^ ·)`, then reverse their order.
    set d := A.2.parts.sort (· ≥ ·)
    rw [List.map_reverse]
    refine AddEquiv.trans ?_ (ZMod.piReverseRingEquiv (d.map (p ^ ·))).toAddEquiv
    exact (RingEquiv.piCongrLeft (fun i ↦ ZMod (p ^ d[i]))
      (finCongr (List.length_map _))).symm.toAddEquiv.trans
        (AddEquiv.piCongrRight fun j ↦ (ZMod.ringEquivCongr (by simp)).toAddEquiv)

/-- The representative of `(n, λ)` has exactly `p ^ ∑ᵢ min k λᵢ` elements killed by `p ^ k`. -/
theorem card_torsionBy_pow {p : ℕ} [NeZero p] (A : FinAbPGroupClass) (k : ℕ) :
    Nat.card (AddSubgroup.torsionBy (toGroup p A) ((p ^ k : ℕ) : ℤ)) =
      p ^ (A.2.parts.map (min k)).sum := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp
  rw [AddCommGroup.card_torsionBy_eq_prod_map_gcd, invariantFactors_toGroup hp, List.map_map,
    Multiset.prod_map_sort]
  have hgcd (e : ℕ) : (p ^ k).gcd (p ^ e) = p ^ min k e := by
    rcases le_total k e with h | h
    · rw [Nat.gcd_eq_left (pow_dvd_pow p h), min_eq_left h]
    · rw [Nat.gcd_eq_right (pow_dvd_pow p h), min_eq_right h]
  simp only [Function.comp_def, hgcd]
  induction A.2.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

/-- The representative of `(n, λ)` has exactly `p ^ r` elements killed by `p`, where `r` is
the number of parts of `λ`, the `p`-rank of the group. -/
theorem card_torsionBy_prime {p : ℕ} [NeZero p] (A : FinAbPGroupClass) :
    Nat.card (AddSubgroup.torsionBy (toGroup p A) (p : ℤ)) = p ^ Multiset.card A.2.parts := by
  have h := card_torsionBy_pow (p := p) A 1
  rwa [pow_one, Nat.Partition.sum_map_min_one] at h

/-- For `p > 1`, distinct classes have non-isomorphic representatives. -/
theorem nonempty_addEquiv_toGroup_iff {p : ℕ} (hp : 1 < p) {A B : FinAbPGroupClass} :
    Nonempty (toGroup p A ≃+ toGroup p B) ↔ A = B := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun ⟨e⟩ ↦ sigmaPartition_ext ?_, fun h ↦ h ▸ ⟨AddEquiv.refl _⟩⟩
  have h := AddCommGroup.invariantFactors_congr e
  rw [invariantFactors_toGroup hp.ne', invariantFactors_toGroup hp.ne'] at h
  rw [← Multiset.sort_eq A.2.parts (· ≤ ·), ← Multiset.sort_eq B.2.parts (· ≤ ·),
    (List.map_injective_iff.2 (Nat.pow_right_injective hp)) h]

/-- Every finite abelian `p`-group is isomorphic to the representative of some class. -/
theorem exists_nonempty_addEquiv_toGroup {p : ℕ} (hp : p.Prime) (G : Type*) [AddCommGroup G]
    [Finite G] (hG : IsAddPGroup p G) : ∃ A : FinAbPGroupClass, Nonempty (G ≃+ toGroup p A) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n, hn⟩ := IsAddPGroup.iff_card.1 hG
  set l := AddCommGroup.invariantFactors G
  -- Every invariant factor divides the order `p ^ n`, so it is a power of `p`.
  have hpow (d : ℕ) (hd : d ∈ l) : p ^ Nat.log p d = d := by
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1
      (hn ▸ AddCommGroup.prod_invariantFactors (A := G) ▸ List.dvd_prod hd)
    rw [Nat.log_pow hp.one_lt]
  let e := l.map (Nat.log p)
  have he : e.map (p ^ ·) = l := by
    rw [List.map_map]
    exact List.map_congr_left hpow |>.trans (List.map_id _)
  have hepos (i : ℕ) (hi : i ∈ (e : Multiset ℕ)) : 0 < i := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hi)
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := AddCommGroup.one_lt_of_mem_invariantFactors hd
    rw [← hpow d hd, h0, pow_zero] at this
    exact lt_irrefl _ this
  -- The exponents increase along the divisibility chain, so they are already sorted.
  have hsort : (e : Multiset ℕ).sort = e := by
    refine ((Multiset.eq_sort_iff _).2 ⟨?_, rfl⟩).symm
    refine List.pairwise_map.2 (AddCommGroup.pairwise_dvd_invariantFactors.imp_of_mem ?_)
    intro a b ha hb hab
    rw [← hpow a ha, ← hpow b hb] at hab
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hab
  let A : FinAbPGroupClass := ⟨e.sum, ⟨e, fun hi ↦ hepos _ hi, Multiset.sum_coe e⟩⟩
  refine ⟨A, AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq.2 ?_⟩
  rw [invariantFactors_toGroup hp.ne_one]
  exact he.symm.trans (congrArg (List.map (p ^ ·)) hsort.symm)

/-- **Classification of finite abelian `p`-groups.** Every finite abelian `p`-group is isomorphic
to the representative of exactly one class. -/
theorem existsUnique_nonempty_addEquiv_toGroup {p : ℕ} (hp : p.Prime) (G : Type*)
    [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    ∃! A : FinAbPGroupClass, Nonempty (G ≃+ toGroup p A) := by
  obtain ⟨A, ⟨e⟩⟩ := exists_nonempty_addEquiv_toGroup hp G hG
  exact ⟨A, ⟨e⟩, fun B ⟨f⟩ ↦ ((nonempty_addEquiv_toGroup_iff hp.one_lt).1 ⟨f.symm.trans e⟩)⟩

/-- **Classification at a fixed order.** A commutative group of order `p ^ m` is isomorphic to
the representative of exactly one partition of `m`. -/
theorem existsUnique_partition_nonempty_addEquiv {p : ℕ} (hp : p.Prime) {H : Type*}
    [AddCommGroup H] {m : ℕ} (hH : Nat.card H = p ^ m) :
    ∃! ν : m.Partition, Nonempty (H ≃+ toGroup p ⟨m, ν⟩) := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨⟨m', ν⟩, hν, huniq⟩ := existsUnique_nonempty_addEquiv_toGroup hp H
    (IsAddPGroup.of_card hH)
  obtain rfl : m' = m := by
    obtain ⟨e⟩ := hν
    have h := Nat.card_congr e.toEquiv
    rw [hH, card_toGroup] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  exact ⟨ν, hν, fun ν' hν' ↦ by simpa using huniq ⟨m', ν'⟩ hν'⟩

/-- The class `(1^r)` of the elementary abelian groups `(ZMod p)^r` of rank `r`: its partition
is `TauCeti.Nat.Partition.ones r`. -/
def columnClass (r : ℕ) : FinAbPGroupClass :=
  ⟨r, TauCeti.Nat.Partition.ones r⟩

/-- The class `(1^r)` has size `r`. -/
@[simp]
theorem fst_columnClass (r : ℕ) : (columnClass r).1 = r :=
  (rfl)

/-- Unfolds `TauCeti.FinAbPGroupClass.columnClass` to the pair `(r, (1^r))`. -/
theorem columnClass_def (r : ℕ) : columnClass r = ⟨r, TauCeti.Nat.Partition.ones r⟩ :=
  (rfl)

/-- The partition of a column class has all parts equal to one. -/
@[simp]
theorem snd_columnClass (r : ℕ) : (columnClass r).2 =
    TauCeti.Nat.Partition.ones (columnClass r).1 := by
  rw [columnClass_def]

/-- The class `(1^0)` is the class of the trivial group. -/
@[simp]
theorem columnClass_zero : columnClass 0 = 0 :=
  eq_zero_iff.2 (fst_columnClass 0)

/-- **Elementary abelian groups.** For a prime `p`, a commutative group is isomorphic to the
representative of the class `(1^r)` exactly when it has order `p ^ r` and is killed by `p`. -/
theorem nonempty_addEquiv_toGroup_columnClass_iff {p : ℕ} (hp : p.Prime) {G : Type*}
    [AddCommGroup G] (r : ℕ) :
    Nonempty (G ≃+ toGroup p (columnClass r)) ↔ Nat.card G = p ^ r ∧ ∀ x : G, p • x = 0 := by
  -- The representative of `(1^r)` is a product of groups `ZMod (p ^ 1)`, so it is killed by `p`.
  have hcol (x : toGroup p (columnClass r)) : p • x = 0 := by
    funext i
    have hi : ((columnClass r).2.parts.sort (· ≥ ·))[i] = 1 := by
      refine Multiset.eq_of_mem_replicate (n := r) ?_
      rw [← TauCeti.Nat.Partition.ones_parts, ← Multiset.mem_sort (· ≥ ·)]
      exact List.getElem_mem _
    rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (by rw [hi, pow_one]),
      zero_mul, Pi.zero_apply]
  refine ⟨fun ⟨e⟩ ↦ ⟨by rw [Nat.card_congr e.toEquiv, card_toGroup, fst_columnClass],
    fun x ↦ e.injective (by rw [map_nsmul, hcol, map_zero])⟩, fun ⟨hcard, hkill⟩ ↦ ?_⟩
  -- Both groups are elementary abelian of order `p ^ r`.
  obtain ⟨e⟩ := nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow (G := Multiplicative G) hp
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ by
      rw [← ofAdd_toAdd x, ← ofAdd_nsmul, hkill, ofAdd_zero])
    ((Nat.card_congr Multiplicative.toAdd).trans hcard)
  obtain ⟨f⟩ := nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow
    (G := Multiplicative (toGroup p (columnClass r))) hp
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ by
      rw [← ofAdd_toAdd x, ← ofAdd_nsmul, hcol, ofAdd_zero])
    ((Nat.card_congr Multiplicative.toAdd).trans (card_toGroup p _))
  exact ⟨AddEquiv.toMultiplicative.symm (e.trans f.symm)⟩

/-- A subgroup of type `(1^c)` has `p ^ c` elements and is killed by `p`. -/
theorem card_eq_and_le_torsionBy_of_addEquiv_columnClass {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {c : ℕ}
    (eH : H ≃+ toGroup p (columnClass c)) :
    Nat.card H = p ^ c ∧ H ≤ AddSubgroup.torsionBy G (p : ℤ) := by
  obtain ⟨hcard, hkill⟩ := (nonempty_addEquiv_toGroup_columnClass_iff hp c).1 ⟨eH⟩
  exact ⟨hcard, fun x hx ↦
    AddSubgroup.torsionBy.nsmul_iff.2 (congrArg Subtype.val (hkill ⟨x, hx⟩))⟩

/-- The representative of a class has at least one additive automorphism, so the automorphism
count `|Aut A_λ|` in the Cohen–Lenstra weights is positive. -/
theorem natCard_addEquiv_pos {p : ℕ} [NeZero p] (A : FinAbPGroupClass) :
    0 < Nat.card (toGroup p A ≃+ toGroup p A) :=
  Nat.card_pos_iff.2 ⟨⟨AddEquiv.refl _⟩, inferInstance⟩

end FinAbPGroupClass

end TauCeti
