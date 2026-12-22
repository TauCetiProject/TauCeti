/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factors
public import TauCeti.NumberTheory.Computational.PrattTree
import Mathlib.Algebra.Ring.Int.Units

/-!
# Integer factorization certificates

An *integer factor certificate* is finite data presenting a factorization of an integer into
primes: a sign `ε ∈ {1, -1}`, stored as a unit of `ℤ`, and a list of Pratt trees. It presents the
integer `ε * ∏ qᵢ`, where the `qᵢ` are the values of the trees, viewed in `ℤ`; repeated prime
factors are repeated trees, and the units `±1` have no trees. The certificate is
`IntFactorCertificate.Valid` when every tree is a valid Pratt tree, so that by soundness of Pratt
trees every `qᵢ` is prime. No condition is imposed on the order of the trees.

A valid certificate presents a nonzero integer `z`, and its trees present exactly the prime
factorization of `|z|`: their values are a permutation of `Nat.primeFactorsList z.natAbs`, so
every prime divisor of `z` is the value of one of the trees. Its sign is `Int.sign z`.
Conversely every nonzero integer is presented by a valid certificate, built from the prime
factors of its absolute value and completeness of Pratt trees. In particular `0` has no valid
certificate.

## Main definitions

* `TauCeti.Computational.IntFactorCertificate`: a sign and a list of Pratt trees.
* `TauCeti.Computational.IntFactorCertificate.value`: the presented integer.
* `TauCeti.Computational.IntFactorCertificate.Valid`: every tree is a valid Pratt tree.

## Main results

* `TauCeti.Computational.IntFactorCertificate.Valid.value_ne_zero`: a valid certificate presents
  a nonzero integer.
* `TauCeti.Computational.IntFactorCertificate.Valid.map_value_perm_primeFactorsList`: the tree
  values of a valid certificate are the prime factors of the absolute value of the presented
  integer, with multiplicity (soundness).
* `TauCeti.Computational.IntFactorCertificate.Valid.mem_map_value_iff`: a natural number is the
  value of one of the trees exactly when it is a prime divisor of the presented integer.
* `TauCeti.Computational.IntFactorCertificate.exists_valid_value_eq`: every nonzero integer is
  presented by a valid certificate (completeness).

## References

* V. R. Pratt, *Every prime has a succinct certificate*, SIAM J. Comput. 4 (1975), 214–220.
* V. Chvátal, *Pratt's primality proofs*, lecture notes, pp. 1–4.
-/

public section

namespace TauCeti.Computational

/-- An integer factor certificate: a sign `±1` and a list of Pratt trees presenting the prime
factors of the absolute value of an integer, repeated with multiplicity. It presents the integer
`IntFactorCertificate.value`; that the trees present primes is not part of the data but a
consequence of `IntFactorCertificate.Valid`. -/
structure IntFactorCertificate where
  /-- The sign of the presented integer. -/
  sign : ℤˣ
  /-- The Pratt trees presenting the prime factors of the absolute value, with multiplicity. -/
  factors : List PrattTree

namespace IntFactorCertificate

/-- The integer presented by an integer factor certificate: its sign times the product of the
values of its Pratt trees. -/
def value (c : IntFactorCertificate) : ℤ :=
  c.sign * ((c.factors.map PrattTree.value).prod : ℕ)

theorem value_def (c : IntFactorCertificate) :
    c.value = c.sign * ((c.factors.map PrattTree.value).prod : ℕ) := (rfl)

@[simp] theorem value_mk (u : ℤˣ) (l : List PrattTree) :
    (mk u l).value = u * ((l.map PrattTree.value).prod : ℕ) := (rfl)

/-- The absolute value of the presented integer is the product of the values of the trees. -/
@[simp] theorem natAbs_value (c : IntFactorCertificate) :
    c.value.natAbs = (c.factors.map PrattTree.value).prod := by
  rw [value_def, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast]

/-- Validity of an integer factor certificate: every Pratt tree of it is valid. -/
def Valid (c : IntFactorCertificate) : Prop :=
  ∀ t ∈ c.factors, t.Valid

theorem valid_iff {c : IntFactorCertificate} : c.Valid ↔ ∀ t ∈ c.factors, t.Valid := Iff.rfl

@[simp] theorem valid_mk {u : ℤˣ} {l : List PrattTree} :
    (mk u l).Valid ↔ ∀ t ∈ l, t.Valid := Iff.rfl

/-- The tree values of a valid integer factor certificate are all prime. -/
theorem Valid.prime_of_mem_map_value {c : IntFactorCertificate} (hc : c.Valid) {p : ℕ}
    (hp : p ∈ c.factors.map PrattTree.value) : p.Prime := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  exact (hc t ht).prime_value

/-- **Soundness of integer factor certificates**: the tree values of a valid certificate are,
up to order, the prime factors of the absolute value of the presented integer, repeated with
multiplicity. -/
theorem Valid.map_value_perm_primeFactorsList {c : IntFactorCertificate} (hc : c.Valid) :
    (c.factors.map PrattTree.value).Perm c.value.natAbs.primeFactorsList :=
  Nat.primeFactorsList_unique (natAbs_value c).symm fun _ hp => hc.prime_of_mem_map_value hp

/-- A valid integer factor certificate presents a nonzero integer. In particular `0` has no
valid certificate. -/
theorem Valid.value_ne_zero {c : IntFactorCertificate} (hc : c.Valid) : c.value ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_value, Ne, List.prod_eq_zero_iff]
  exact fun h => (hc.prime_of_mem_map_value h).ne_zero rfl

/-- The sign of a valid integer factor certificate is the sign of the presented integer. -/
theorem Valid.sign_value {c : IntFactorCertificate} (hc : c.Valid) :
    c.value.sign = c.sign := by
  have hpos : (0 : ℤ) < ((c.factors.map PrattTree.value).prod : ℕ) := by
    have := hc.value_ne_zero
    rw [← Int.natAbs_ne_zero, natAbs_value] at this
    exact_mod_cast Nat.pos_of_ne_zero this
  rw [value_def, Int.sign_mul, Int.sign_eq_one_of_pos hpos, mul_one]
  rcases Int.units_eq_one_or c.sign with h | h <;> simp [h]

/-- A natural number is the value of one of the trees of a valid integer factor certificate
exactly when it is a prime divisor of the presented integer. -/
theorem Valid.mem_map_value_iff {c : IntFactorCertificate} (hc : c.Valid) {p : ℕ} :
    p ∈ c.factors.map PrattTree.value ↔ p.Prime ∧ (p : ℤ) ∣ c.value := by
  rw [hc.map_value_perm_primeFactorsList.mem_iff, Nat.mem_primeFactorsList
    (Int.natAbs_ne_zero.mpr hc.value_ne_zero), Int.natCast_dvd]

/-- The presented integer of a valid integer factor certificate is a unit exactly when the
certificate has no trees. -/
theorem Valid.isUnit_value_iff {c : IntFactorCertificate} (hc : c.Valid) :
    IsUnit c.value ↔ c.factors = [] := by
  have hperm := hc.map_value_perm_primeFactorsList
  rw [Int.isUnit_iff_natAbs_eq, ← List.map_eq_nil_iff (f := PrattTree.value)]
  refine ⟨fun h => by rwa [h, Nat.primeFactorsList_one, List.perm_nil] at hperm, fun h => ?_⟩
  rw [h] at hperm
  exact ((Nat.primeFactorsList_eq_nil _).mp hperm.nil_eq.symm).resolve_left
    (Int.natAbs_ne_zero.mpr hc.value_ne_zero)

/-- **Completeness of integer factor certificates**: every nonzero integer is presented by a
valid integer factor certificate. -/
theorem exists_valid_value_eq {z : ℤ} (hz : z ≠ 0) :
    ∃ c : IntFactorCertificate, c.Valid ∧ c.value = z := by
  obtain ⟨l, hl⟩ : z.natAbs.primeFactorsList ∈ Set.range (List.map fun t :
      {t : PrattTree // t.Valid} => t.val.value) := by
    rw [Set.range_list_map]
    intro q hq
    obtain ⟨t, ht, rfl⟩ := PrattTree.exists_valid_value_eq (Nat.prime_of_mem_primeFactorsList hq)
    exact ⟨⟨t, ht⟩, rfl⟩
  have hprod : ((l.map Subtype.val).map PrattTree.value).prod = z.natAbs := by
    rw [List.map_map, Function.comp_def, hl, Nat.prod_primeFactorsList (Int.natAbs_ne_zero.2 hz)]
  have hvalid : ∀ t ∈ l.map Subtype.val, t.Valid := by
    simp only [List.mem_map]
    rintro _ ⟨t, -, rfl⟩
    exact t.property
  rcases Int.natAbs_eq z with h | h
  · exact ⟨mk 1 (l.map Subtype.val), valid_mk.2 hvalid, by
      rw [value_mk, hprod, Units.val_one, one_mul, ← h]⟩
  · exact ⟨mk (-1) (l.map Subtype.val), valid_mk.2 hvalid, by
      rw [value_mk, hprod, Units.val_neg, Units.val_one, neg_one_mul, ← h]⟩

/-- An integer is nonzero exactly when it is presented by a valid integer factor certificate. -/
theorem ne_zero_iff_exists_valid {z : ℤ} :
    z ≠ 0 ↔ ∃ c : IntFactorCertificate, c.Valid ∧ c.value = z :=
  ⟨exists_valid_value_eq, fun ⟨_, hc, hcz⟩ => hcz ▸ hc.value_ne_zero⟩

/-! ### Examples -/

/-- The negative sign with no trees is a valid certificate for `-1`. -/
example : (mk (-1) []).Valid ∧ (mk (-1) []).value = -1 := by simp

/-- Two copies of the leaf `two` and the valid tree `(3, 2, [two])` give a valid certificate
for `12`, and with the negative sign one for `-12`. -/
example : (mk 1 [.two, .two, .node 3 2 [.two]]).Valid ∧
    (mk 1 [.two, .two, .node 3 2 [.two]]).value = 12 ∧
    (mk (-1) [.two, .two, .node 3 2 [.two]]).value = -12 := by
  have h3 : (PrattTree.node 3 2 [.two]).Valid :=
    .node ⟨le_rfl, two_pos, by norm_num, by simp, by decide,
      by simp only [List.mem_singleton, forall_eq, PrattTree.value_two]; decide⟩ (by simp)
  refine ⟨by simp [h3], by simp, by simp⟩

/-- No valid certificate presents `0`. -/
example : ¬∃ c : IntFactorCertificate, c.Valid ∧ c.value = 0 :=
  fun ⟨_, hc, h⟩ => hc.value_ne_zero h

/-- The certificate with the single tree `(9, 2, [two, two, two])` has value `9` but is not
valid: the tree claims that `9` is prime. -/
example : (mk 1 [.node 9 2 [.two, .two, .two]]).value = 9 ∧
    ¬(mk 1 [.node 9 2 [.two, .two, .two]]).Valid := by
  refine ⟨by simp, fun h => ?_⟩
  exact absurd ((PrattTree.valid_node_iff.mp (h _ (List.mem_singleton_self _))).1.pow_modEq)
    (by decide)

end IntFactorCertificate

end TauCeti.Computational
