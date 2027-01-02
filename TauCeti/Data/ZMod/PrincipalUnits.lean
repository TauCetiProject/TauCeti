/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.Data.Nat.Prime.Finset
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Units
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.NumberTheory.Multiplicity
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

/-!
# Units congruent to one modulo a divisor of the modulus

Let `d ∣ N` with `N ≠ 0`, and let `N.primeFactors ⊆ d.primeFactors`. The units of `ZMod N` that
reduce to `1` in `ZMod d` form the kernel of the reduction `ZMod.unitsMap`. That kernel has `N / d`
elements, so its elements have `(N / d)`-th power `1`, and raising to a power `n` coprime to `N / d`
permutes it. The cases used below are `d = p`, `N = p ^ (k + 1)`, where the kernel has `p ^ k`
elements, and `d = N / p` with `p ^ 2 ∣ N`, where it has `p`. In particular, for odd `p` every unit
congruent to one modulo `p` is a square modulo every power `p ^ (k + 1)`. For a prime `p` this is
the finite-level, group-order form of the Hensel argument for principal units.

Consequently, for such `d` and `N`, for `n` coprime to `N / d` and for an integer `a` prime to `d`,
reduction modulo `d` is a bijection from the `n`-th roots of `a` modulo `N` to those modulo `d`. It
is surjective because a lift `y` of a root modulo `d` can be corrected by the `n`-th root of
`a / y ^ n` in the kernel, and injective because two `n`-th roots of `a` with the same reduction
differ by an element of the kernel whose `n`-th power is `1`. For a prime `p`, `d = p` and
`N = p ^ k` this is Hensel's lemma for `X ^ n - a`.

The statements here with the hypothesis `N.primeFactors ⊆ d.primeFactors` also hold for `N = 0`,
where the inclusion is automatic because `Nat.primeFactors 0` is empty.

## Main results

* `ZMod.card_ker_unitsMap_pow_succ`: for `p ≠ 0`, the kernel of `(ZMod (p ^ (k + 1)))ˣ → (ZMod p)ˣ`
  has `p ^ k` elements.
* `ZMod.pow_div_eq_one_of_unitsMap_eq_one`: if `d ∣ N` and `N.primeFactors ⊆ d.primeFactors`, a
  unit modulo `N` that is `1` modulo `d` has `(N / d)`-th power `1`.
* `ZMod.existsUnique_pow_eq_of_unitsMap_eq_one_of_primeFactors_subset`: for such `d` and `N`, and
  `n` coprime to `N / d`, a unit modulo `N` that is `1` modulo `d` has a unique `n`-th root among
  the units that are `1` modulo `d`.
* `ZMod.pow_eq_one_of_unitsMap_eq_one`: for every natural number `l`, a unit of
  `ZMod (l ^ (a + 1))` congruent to one modulo `l` has `l ^ a`-th power `1`.
* `ZMod.existsUnique_pow_eq_of_unitsMap_eq_one`: for `n` coprime to `p`, a unit of
  `ZMod (p ^ (k + 1))` congruent to one modulo `p` has a unique `n`-th root among the units
  congruent to one modulo `p`.
* `ZMod.isSquare_of_unitsMap_eq_one`: for odd `p`, a unit of `ZMod (p ^ (k + 1))` congruent to one
  modulo `p` is a square.
* `ZMod.pow_eq_one_of_unitsMap_div_eq_one`: if `p ^ 2 ∣ N`, every unit modulo `N` that is `1` modulo
  `N / p` has `p`-th power `1`.
* `ZMod.isSquare_of_unitsMap_div_eq_one`: for odd `p` with `p ^ 2 ∣ N`, every unit modulo `N` that
  is `1` modulo `N / p` is a square.
* `ZMod.bijOn_castHom_nthRoots_of_primeFactors_subset`: for such `d` and `N`, `n` coprime to
  `N / d` and an integer `a` that is a unit modulo `d`, reduction is a bijection from the `n`-th
  roots of `a` modulo `N` to those modulo `d`.
* `ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots`: for a prime `p`, `n` coprime to `p` and
  `k ≠ 0`, an integer `a` prime to `p` has as many `n`-th roots modulo `p ^ k` as modulo `p`.
* `ZMod.exists_unit_sq_eq_intCast_of_forall_prime`: an integer that is a nonzero square modulo
  every odd prime `p` with `p ∣ N`, and `1` modulo `gcd (N, 8)` if `2 ∣ N`, is the square of a unit
  modulo `N`; `ZMod.isSquare_intCast_of_forall_prime` is the form with the condition modulo `8`
  that concludes that it is a square.
* `ZMod.isPGroup_units_prime_pow_iff`: for a prime `p` and `k ≠ 0`, `(ZMod (p ^ k))ˣ` is a `p`-group
  exactly when `p = 2`.
* `ZMod.geom_sum_orderOf_mul_eq_zero_iff`: for a prime `p`, and unless `p = 2`, `r ≥ 2` and
  `u = -1`, the elements of `ZMod (p ^ r)` killed by `1 + u + ⋯ + u ^ (m - 1)`, with `m` the order
  of `u`, are the multiples of `u - 1`.

## References

* Keith Conrad, *Hensel's lemma*, Example 2.8.
-/

public section

namespace ZMod

/-- For `p ≠ 0`, the units of `ZMod (p ^ (k + 1))` congruent to one modulo `p` form a subgroup
with `p ^ k` elements. -/
theorem card_ker_unitsMap_pow_succ {p : ℕ} (hp : p ≠ 0) (k : ℕ) (h : p ∣ p ^ (k + 1)) :
    Nat.card (unitsMap h).ker = p ^ k := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp⟩
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)]
  exact (card_ker_unitsMap_of_primeFactors_subset h
    (Nat.primeFactors_pow p k.succ_ne_zero).subset).trans hdiv

/-- **Units that are `1` modulo `d` have `(N / d)`-th power `1`**, if `d ∣ N` and
`N.primeFactors ⊆ d.primeFactors`. For `N = 0` the inclusion is automatic and the exponent is
`0`. -/
theorem pow_div_eq_one_of_unitsMap_eq_one {d N : ℕ} {h : d ∣ N}
    (hs : N.primeFactors ⊆ d.primeFactors) {u : (ZMod N)ˣ} (hu : unitsMap h u = 1) :
    u ^ (N / d) = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.zero_div, pow_zero]
  have : NeZero N := ⟨hN⟩
  rw [← card_ker_unitsMap_of_primeFactors_subset h hs]
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((unitsMap h).ker.orderOf_dvd_natCard (MonoidHom.mem_ker.mpr hu))

/-- **`n`-th roots of units congruent to one modulo `d`.** Let `d ∣ N` with
`N.primeFactors ⊆ d.primeFactors`, and let `n` be coprime to `N / d`. Then every unit modulo `N`
that is `1` modulo `d` has exactly one `n`-th root among the units that are `1` modulo `d`. For
`N = 0` the inclusion is automatic, and the condition on `n` says `n = 1`. -/
theorem existsUnique_pow_eq_of_unitsMap_eq_one_of_primeFactors_subset {d N n : ℕ} {h : d ∣ N}
    (hs : N.primeFactors ⊆ d.primeFactors) (hn : n.Coprime (N / d)) {u : (ZMod N)ˣ}
    (hu : unitsMap h u = 1) : ∃! v : (ZMod N)ˣ, unitsMap h v = 1 ∧ v ^ n = u := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- A number coprime to `0 / d = 0` is `1`.
    obtain rfl := (Nat.coprime_zero_right n).1 (by rwa [Nat.zero_div] at hn)
    exact ⟨u, ⟨hu, pow_one u⟩, fun v hv ↦ (pow_one v).symm.trans hv.2⟩
  have : NeZero N := ⟨hN⟩
  have hcop : (Nat.card (unitsMap h).ker).Coprime n := by
    rw [card_ker_unitsMap_of_primeFactors_subset h hs]
    exact hn.symm
  -- The `n`-th power map is a bijection of the kernel, whose order `N / d` is coprime to `n`.
  obtain ⟨⟨v, hv⟩, hvu, huniq⟩ :=
    (Nat.Coprime.pow_left_bijective hcop).existsUnique ⟨u, MonoidHom.mem_ker.mpr hu⟩
  refine ⟨v, ⟨MonoidHom.mem_ker.mp hv, by simpa using congrArg Subtype.val hvu⟩,
    fun w ⟨hw, hwu⟩ ↦ ?_⟩
  simpa using congrArg Subtype.val
    (huniq ⟨w, MonoidHom.mem_ker.mpr hw⟩ (Subtype.ext (by simpa using hwu)))

/-- **Units congruent to one modulo `l` have order dividing a power of `l`.** For every natural
number `l`, a unit of `ZMod (l ^ (a + 1))` whose reduction to `ZMod l` is `1` has `l ^ a`-th power
`1`. For `l` not prime the order need not itself be a power of `l`. -/
theorem pow_eq_one_of_unitsMap_eq_one {l a : ℕ} {h : l ∣ l ^ (a + 1)}
    {u : (ZMod (l ^ (a + 1)))ˣ} (hu : unitsMap h u = 1) : u ^ l ^ a = 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · -- The modulus is `0`, and the reduction to `ZMod 0` is the identity.
    rw [eq_one_of_unitsMap_eq_one_of_eq (zero_pow a.succ_ne_zero).symm hu, one_pow]
  simpa [pow_succ, Nat.mul_div_cancel _ hl] using
    pow_div_eq_one_of_unitsMap_eq_one (Nat.primeFactors_pow l a.succ_ne_zero).subset hu

/-- **`n`-th roots of units congruent to one modulo `p`.** If `n` is coprime to `p`, every unit
of `ZMod (p ^ (k + 1))` congruent to one modulo `p` has exactly one `n`-th root among the units
congruent to one modulo `p`. -/
theorem existsUnique_pow_eq_of_unitsMap_eq_one {p k n : ℕ} (hn : n.Coprime p)
    {h : p ∣ p ^ (k + 1)} {u : (ZMod (p ^ (k + 1)))ˣ} (hu : unitsMap h u = 1) :
    ∃! v : (ZMod (p ^ (k + 1)))ˣ, unitsMap h v = 1 ∧ v ^ n = u := by
  refine existsUnique_pow_eq_of_unitsMap_eq_one_of_primeFactors_subset
    (Nat.primeFactors_pow p k.succ_ne_zero).subset ?_ hu
  exact (hn.pow_right (k + 1)).coprime_dvd_right (Nat.div_dvd_of_dvd h)

/-- **Units congruent to one modulo an odd number are squares.** For odd `p`, every unit
of `ZMod (p ^ (k + 1))` whose reduction to `ZMod p` is `1` is a square of a unit. -/
theorem isSquare_of_unitsMap_eq_one {p k : ℕ} (hp : Odd p)
    {h : p ∣ p ^ (k + 1)} {u : (ZMod (p ^ (k + 1)))ˣ} (hu : unitsMap h u = 1) : IsSquare u := by
  obtain ⟨v, ⟨-, hv⟩, -⟩ :=
    existsUnique_pow_eq_of_unitsMap_eq_one (Nat.coprime_two_left.2 hp) hu
  exact ⟨v, by rw [← hv, sq]⟩

/-- **Units that are `1` modulo `N / p` have `p`-th power `1`.** If `p ^ 2 ∣ N`, every unit modulo
`N` whose reduction modulo `N / p` is `1` has `p`-th power `1`. -/
theorem pow_eq_one_of_unitsMap_div_eq_one {N p : ℕ} (hN : p ^ 2 ∣ N) {h : N / p ∣ N}
    {u : (ZMod N)ˣ} (hu : unitsMap h u = 1) : u ^ p = 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · -- The reduction modulo `0 / p = 0` is the identity.
    rw [eq_one_of_unitsMap_eq_one_of_eq (Nat.zero_div p) hu, one_pow]
  have hpN : p ∣ N := (dvd_pow_self p two_ne_zero).trans hN
  simpa only [Nat.div_div_self hpN hN0] using
    pow_div_eq_one_of_unitsMap_eq_one (Nat.primeFactors_div_of_sq_dvd hN).symm.subset hu

/-- **Units that are `1` modulo `N / p` are squares.** For odd `p` with `p ^ 2 ∣ N`, every unit
modulo `N` whose reduction modulo `N / p` is `1` is a square of a unit. -/
theorem isSquare_of_unitsMap_div_eq_one {N p : ℕ} (hp : Odd p) (hN : p ^ 2 ∣ N) {h : N / p ∣ N}
    {u : (ZMod N)ˣ} (hu : unitsMap h u = 1) : IsSquare u :=
  -- The order of `u` divides `p`, so it is odd.
  TauCeti.isSquare_of_odd_orderOf <|
    hp.of_dvd_nat (orderOf_dvd_of_pow_eq_one (pow_eq_one_of_unitsMap_div_eq_one hN hu))

/-- **`n`-th roots and reduction.** Let `d ∣ N` with `N.primeFactors ⊆ d.primeFactors`, let `n` be
coprime to `N / d`, and let the integer `a` be a unit modulo `d`. Then reduction modulo `d` is a
bijection from the `n`-th roots of `a` modulo `N` to those modulo `d`: every `n`-th root of `a`
modulo `d` lifts to exactly one modulo `N`. For `N = 0` the inclusion is automatic and `n = 1`. -/
theorem bijOn_castHom_nthRoots_of_primeFactors_subset {d N n : ℕ} (h : d ∣ N)
    (hs : N.primeFactors ⊆ d.primeFactors) (hn : n.Coprime (N / d)) {a : ℤ}
    (ha : IsUnit (a : ZMod d)) :
    Set.BijOn (castHom h (ZMod d)) {x | x ^ n = a} {x | x ^ n = a} := by
  rcases eq_or_ne n 0 with rfl | hn0
  · -- A number whose quotient by `d` is coprime to `0` is `d`, and the reduction is the identity.
    obtain rfl := Nat.eq_of_dvd_of_div_eq_one h ((Nat.coprime_zero_left _).1 hn)
    rw [castHom_self]
    exact Set.bijOn_id _
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl := (Nat.coprime_zero_right n).1 (by rwa [Nat.zero_div] at hn)
    simp only [pow_one, Set.ofPred_eq_eq_singleton, Set.bijOn_singleton, map_intCast]
  have : NeZero N := ⟨hN⟩
  have haN : IsUnit (a : ZMod N) := by
    rw [Int.isUnit_intCast_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] at ha ⊢
    exact ((Nat.coprime_iff_forall_mem_primeFactors_not_dvd hN).2 fun p hp ↦
      (Nat.Coprime.symm ha).not_dvd_of_mem_primeFactors (hs hp)).symm
  have hunit {m : ℕ} {x : ZMod m} (hm : IsUnit (a : ZMod m)) (hx : x ^ n = a) : IsUnit x :=
    (isUnit_pow_iff hn0).1 (hx ▸ hm)
  refine ⟨fun x (hx : x ^ n = a) ↦ ?_, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← map_pow, hx, map_intCast]
  · -- The quotient of two `n`-th roots of `a` with the same reduction is the `n`-th root of `1`
    -- that reduces to `1`.
    obtain ⟨x, rfl⟩ := hunit haN hx
    obtain ⟨y, rfl⟩ := hunit haN hy
    have hred : unitsMap h x = unitsMap h y := Units.ext <| by
      rwa [castHom_unit_val, castHom_unit_val] at hxy
    have hpow : x ^ n = y ^ n := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hx, hy]
    have hxy1 : x * y⁻¹ = 1 :=
      (existsUnique_pow_eq_of_unitsMap_eq_one_of_primeFactors_subset hs hn
        (map_one (unitsMap h))).unique
        ⟨by rw [map_mul, map_inv, hred, mul_inv_cancel], by
          rw [mul_pow, inv_pow, hpow, mul_inv_cancel]⟩ ⟨map_one _, one_pow n⟩
    rw [mul_inv_eq_one.mp hxy1]
  · -- Lift the root `z` to a unit `y` modulo `N`; then `a / y ^ n` reduces to `1`, so it has an
    -- `n`-th root `w` that reduces to `1`, and `y * w` is the root wanted.
    obtain ⟨z, rfl⟩ := hunit ha hz
    obtain ⟨y, rfl⟩ := unitsMap_surjective h z
    obtain ⟨b, hb⟩ := haN
    have hred : unitsMap h (b * (y ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow]
      ext
      rw [← castHom_unit_val, hb, map_intCast, Units.val_pow_eq_pow_val, hz]
    obtain ⟨w, ⟨hw, hwn⟩, -⟩ :=
      existsUnique_pow_eq_of_unitsMap_eq_one_of_primeFactors_subset hs hn hred
    refine ⟨(y * w : (ZMod N)ˣ), ?_, by rw [castHom_unit_val, map_mul, hw, mul_one]⟩
    rw [Set.mem_ofPred_eq, ← Units.val_pow_eq_pow_val, mul_pow, hwn, mul_comm, inv_mul_cancel_right,
      hb]

/-- **Hensel's lemma for `n`-th roots, as a count.** For `n` coprime to the prime `p`, an integer
`a` prime to `p` and `k ≠ 0`, reduction modulo `p` is a bijection from the `n`-th roots of `a`
modulo `p ^ k` to those modulo `p`; so there are equally many. The bijection is
`ZMod.bijOn_castHom_nthRoots_of_primeFactors_subset`. -/
theorem natCard_nthRoots_prime_pow_eq_natCard_nthRoots {p n k : ℕ} [Fact p.Prime]
    (hn : n.Coprime p) (hk : k ≠ 0) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    Nat.card {x : ZMod (p ^ k) // x ^ n = a} = Nat.card {x : ZMod p // x ^ n = a} := by
  have hdvd : p ∣ p ^ k := dvd_pow_self p hk
  have h := Nat.card_congr (bijOn_castHom_nthRoots_of_primeFactors_subset hdvd
    (Nat.primeFactors_pow p hk).subset
    ((hn.pow_right k).coprime_dvd_right (Nat.div_dvd_of_dvd hdvd)) ha.isUnit).equiv
  simpa only [Set.coe_ofPred] using h

/-- **The units modulo a prime power form a `p`-group only for `p = 2`.** For a prime `p` and
`k ≠ 0`, the group `(ZMod (p ^ k))ˣ`, of order `p ^ (k - 1) * (p - 1)`, is a `p`-group exactly when
`p = 2`: otherwise its order has the factor `p - 1 > 1` prime to `p`. -/
theorem isPGroup_units_prime_pow_iff {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) :
    IsPGroup p (ZMod (p ^ k))ˣ ↔ p = 2 := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [IsPGroup.iff_card, Nat.card_eq_fintype_card, card_units_eq_totient,
    Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hk)]
  constructor
  · rintro ⟨n, hn⟩
    -- `p - 1` divides a power of `p` and is prime to `p`, so it is `1`.
    have hcop : Nat.Coprime (p - 1) p :=
      ((Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right p)).symm
    have h1 := (hcop.pow_right n).eq_one_of_dvd (hn ▸ dvd_mul_left (p - 1) (p ^ (k - 1)))
    have := hp.two_le
    omega
  · rintro rfl
    exact ⟨k - 1, mul_one _⟩

/-- Write a nonzero multiple `u - 1` of `p` in `ZMod (p ^ r)` as `p ^ s * W` with `W` prime to
`p`. Then `1 ≤ s < r`, and `s + 2 ≤ p * s` if `u ≡ 1` modulo `4` when `p = 2`. -/
private theorem exists_sub_one_eq_prime_pow_mul {p r : ℕ} [Fact p.Prime] {u : ZMod (p ^ r)}
    (hu : p = 2 → (4 : ZMod (p ^ r)) ∣ u - 1) (hpu : (p : ZMod (p ^ r)) ∣ u - 1) (hu1 : u ≠ 1) :
    ∃ s W, ¬ p ∣ W ∧ 1 ≤ s ∧ s < r ∧ s + 2 ≤ p * s ∧
      u - 1 = ((p ^ s * W : ℕ) : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hr : r ≠ 0 := by
    rintro rfl
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact hu1 (Subsingleton.elim _ _)
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpx : p ∣ (u - 1).val := (natCast_dvd_iff_dvd_val (dvd_pow_self p hr) _).1 hpu
  have hxlt : (u - 1).val < p ^ r := val_lt _
  have hux : u - 1 = ((u - 1).val : ZMod (p ^ r)) := (natCast_zmod_val _).symm
  generalize (u - 1).val = x at hpx hxlt hux
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hu1 (sub_eq_zero.1 (by simpa using hux))
  obtain ⟨s, W, hW, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 p hp.ne_one
  have hW0 : 0 < W := Nat.pos_of_ne_zero fun h ↦ hW (h ▸ dvd_zero p)
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 fun h ↦ hW (by simpa [h] using hpx)
  have hsr : s < r := (Nat.pow_lt_pow_iff_right hp.one_lt).1 <|
    (Nat.le_mul_of_pos_right _ hW0).trans_lt hxlt
  refine ⟨s, W, hW, hs1, hsr, ?_, hux⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have h4 : ((4 : ℕ) : ZMod (2 ^ r)) ∣ ((2 ^ s * W : ℕ) : ZMod (2 ^ r)) := by
      exact_mod_cast hux ▸ hu rfl
    have h42 : 4 ∣ 2 ^ r := Nat.pow_dvd_pow 2 (show 2 ≤ r by omega)
    rw [natCast_dvd_iff_dvd_val h42, val_natCast_of_lt hxlt] at h4
    have hs2 : 2 ≤ s := by
      by_contra hs
      obtain rfl : s = 1 := by omega
      exact hW (by omega)
    omega
  · have := hp.two_le
    have : 3 ≤ p := by rcases hodd with ⟨k, hk⟩; omega
    nlinarith

/-- The nontrivial direction of `ZMod.geom_sum_orderOf_mul_eq_zero_iff` when `u` is congruent to
one modulo `4` if `p = 2`. -/
private theorem sub_one_dvd_of_geom_sum_mul_eq_zero {p r : ℕ} [Fact p.Prime] {u : ZMod (p ^ r)}
    (hu : p = 2 → (4 : ZMod (p ^ r)) ∣ u - 1) {y : ZMod (p ^ r)}
    (hy : (∑ i ∈ Finset.range (orderOf u), u ^ i) * y = 0) : u - 1 ∣ y := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne r 0 with rfl | hr
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨0, Subsingleton.elim _ _⟩
  have : NeZero r := ⟨hr⟩
  -- If `p` does not divide `u - 1`, then `u - 1` is a unit of the local ring `ZMod (p ^ r)`.
  by_cases hpu : (p : ZMod (p ^ r)) ∣ u - 1
  swap
  · exact ((TauCeti.IsLocalRing.isUnit_iff_not_dvd
      (maximalIdeal_prime_pow_eq_span p r)).2 hpu).dvd
  rcases eq_or_ne u 1 with rfl | hu1
  · simpa using hy
  -- Write `u - 1 = p ^ s * W` with `W` prime to `p`, and `r = t + s`.
  obtain ⟨s, W, hW, hs1, hsr, hsp, hux⟩ := exists_sub_one_eq_prime_pow_mul hu hpu hu1
  obtain ⟨t, rfl⟩ : ∃ t, r = t + s := ⟨r - s, by omega⟩
  have hunit (c : ℕ) (hc : ¬ p ∣ c) : IsUnit (c : ZMod (p ^ (t + s))) :=
    (isUnit_natCast_iff_not_dvd_pow hp (by omega)).2 hc
  have hueq : u = ((p ^ s * W + 1 : ℕ) : ZMod (p ^ (t + s))) := by
    rw [← sub_add_cancel u 1, hux]
    push_cast
    ring
  -- The order of `u = 1 + p ^ s * W` is `p ^ t`, and the norm is `p ^ t * c` with `c` prime to `p`.
  have hord : orderOf u = p ^ t := by
    have hu2 : u = 1 + (p : ZMod (p ^ (t + s))) ^ s * ((W : ℤ) : ZMod (p ^ (t + s))) := by
      rw [hueq]
      push_cast
      ring
    rw [hu2]
    exact orderOf_one_add_mul_prime_pow hp s hsp W (by exact_mod_cast hW) t
  obtain ⟨c, hcp, hc⟩ := Nat.exists_geom_sum_prime_pow_eq (p := p) (a := p ^ s * W + 1)
    ((Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) W)).add_right 1)
    (fun h ↦ by
      subst h
      exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2
        (by omega : 2 ≤ s)) W)).add_right 1) t
  have hN : ∑ i ∈ Finset.range (orderOf u), u ^ i =
      (p : ZMod (p ^ (t + s))) ^ t * (c : ZMod (p ^ (t + s))) := by
    rw [hord, hueq, ← Nat.cast_pow, ← Nat.cast_mul, ← hc, Nat.cast_sum]
    simp only [Nat.cast_pow]
  -- So `p ^ t * y = 0`, that is, `p ^ s ∣ y`, and `u - 1` is `p ^ s` times the unit `W`.
  rw [hN, mul_comm ((p : ZMod (p ^ (t + s))) ^ t), mul_assoc, (hunit c hcp).mul_right_eq_zero,
    ← Nat.cast_pow, natCast_mul_eq_zero_iff (p ^ s) (pow_add p t s).symm
      (pow_ne_zero _ hp.ne_zero), castHom_eq_zero_iff_natCast_dvd _ (pow_add p t s).symm] at hy
  rwa [hux, Nat.cast_mul, (hunit W hW).mul_right_dvd]

/-- The nontrivial direction of `ZMod.geom_sum_orderOf_mul_eq_zero_iff` for `p = 2` and `u` not
congruent to one modulo `4`. The order of `u` is even, and the norm of `u` is `1 + u` times the norm
of `u ^ 2`, which is congruent to one modulo `4`. -/
private theorem sub_one_dvd_of_geom_sum_mul_eq_zero_of_not_four_dvd {r : ℕ} {u : ZMod (2 ^ r)}
    (hu : ¬ (2 ≤ r ∧ u = -1)) (h4 : ¬ (4 : ZMod (2 ^ r)) ∣ u - 1) {y : ZMod (2 ^ r)}
    (hy : (∑ i ∈ Finset.range (orderOf u), u ^ i) * y = 0) : u - 1 ∣ y := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact absurd ⟨0, Subsingleton.elim (α := ZMod 1) _ _⟩ h4
  have : NeZero r := ⟨hr0⟩
  have hunit := fun x : ZMod (2 ^ r) ↦
    (TauCeti.IsLocalRing.isUnit_iff_not_dvd (maximalIdeal_prime_pow_eq_span 2 r) (z := x))
  by_cases h2 : ((2 : ℕ) : ZMod (2 ^ r)) ∣ u - 1
  swap
  · exact ((hunit _).2 h2).dvd
  -- Write `u - 1 = 2 * a`; then `a` is a unit, and `r ≥ 2`, so `u + 1 ≠ 0`.
  obtain ⟨a, ha⟩ := h2
  have hau : IsUnit a := (hunit a).2 fun ⟨b, hb⟩ ↦ h4 ⟨b, by rw [ha, hb]; push_cast; ring⟩
  have hr : 2 ≤ r := by
    by_contra! hr
    obtain rfl : r = 1 := by omega
    exact h4 ⟨0, by rw [ha, (natCast_eq_zero_iff 2 (2 ^ 1)).2 (by norm_num)]; ring⟩
  have hu1 : u + 1 ≠ 0 := fun h0 ↦ hu ⟨hr, by linear_combination h0⟩
  -- The square `u ^ 2` is congruent to one modulo `4`, and the order of `u` is even.
  have hv : (4 : ZMod (2 ^ r)) ∣ u ^ 2 - 1 :=
    ⟨a * (a + 1), by push_cast at ha; linear_combination (u + 1 + 2 * a) * ha⟩
  obtain ⟨k, hk⟩ : 2 ∣ orderOf u := by
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hodd)
    obtain ⟨c, hc⟩ := hv.trans (sub_one_dvd_pow_sub_one (u ^ 2) k)
    have h1 := pow_orderOf_eq_one u
    rw [hk, pow_succ, pow_mul] at h1
    exact h4 ⟨-(u * c), by linear_combination h1 - u * hc⟩
  have hord : orderOf (u ^ 2) = k := by
    rw [orderOf_pow_of_dvd two_ne_zero ⟨k, hk⟩, hk, Nat.mul_div_cancel_left k two_pos]
  -- So `(u + 1) * y` is killed by the norm of `u ^ 2`, hence `(u + 1) * y = (u ^ 2 - 1) * z`.
  have hy' : (∑ i ∈ Finset.range (orderOf (u ^ 2)), (u ^ 2) ^ i) * ((u + 1) * y) = 0 := by
    rw [← hy, hk, TauCeti.geom_sum_range_mul, hord, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  obtain ⟨z, hz⟩ := sub_one_dvd_of_geom_sum_mul_eq_zero (fun _ ↦ hv) hy'
  -- Then `(u + 1) * (y - (u - 1) * z) = 0` with `u + 1 ≠ 0`, so `2 ∣ y - (u - 1) * z`.
  have key : (u + 1) * (y - (u - 1) * z) = 0 := by linear_combination hz
  have h2' : ((2 : ℕ) : ZMod (2 ^ r)) ∣ y - (u - 1) * z := by
    by_contra hnd
    exact hu1 (((hunit _).2 hnd).mul_left_eq_zero.1 key)
  have h2a : ((2 : ℕ) : ZMod (2 ^ r)) * a ∣ y - (u - 1) * z := hau.mul_right_dvd.2 h2'
  rw [← ha] at h2a
  exact (dvd_sub_left (dvd_mul_right _ _)).1 h2a

/-- **The norm of a unit modulo a prime power.** Let `p` be a prime, and let `u ∈ ZMod (p ^ r)`,
with `u ≠ -1` if `p = 2` and `r ≥ 2`. Let `m` be the multiplicative order of `u`. Then an element
`y` is killed by `1 + u + ⋯ + u ^ (m - 1)` exactly when it is a multiple of `u - 1`.

For a unit `u` this says that the first cohomology of the cyclic group generated by `u`, acting on
`ZMod (p ^ r)` by multiplication, vanishes. The hypothesis is needed: modulo `4` the unit `u = -1`
has order `2`, and `1 + u = 0` kills `1`, which is not a multiple of `u - 1 = 2`. -/
theorem geom_sum_orderOf_mul_eq_zero_iff {p r : ℕ} [Fact p.Prime] {u : ZMod (p ^ r)}
    (hu : ¬ (p = 2 ∧ 2 ≤ r ∧ u = -1)) (y : ZMod (p ^ r)) :
    (∑ i ∈ Finset.range (orderOf u), u ^ i) * y = 0 ↔ u - 1 ∣ y := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  swap
  · rintro ⟨z, rfl⟩
    rw [← mul_assoc, geom_sum_mul, pow_orderOf_eq_one, sub_self, zero_mul]
  by_cases h4 : p = 2 → (4 : ZMod (p ^ r)) ∣ u - 1
  · exact sub_one_dvd_of_geom_sum_mul_eq_zero h4 hy
  obtain ⟨rfl, h4⟩ := not_imp.1 h4
  exact sub_one_dvd_of_geom_sum_mul_eq_zero_of_not_four_dvd (fun h ↦ hu ⟨rfl, h⟩) h4 hy

/-- The case of a prime power in `ZMod.exists_unit_sq_eq_intCast_of_forall_prime`. -/
private theorem isSquare_intCast_prime_pow {p k : ℕ} {a : ℤ} (hp : p.Prime) (hk : k ≠ 0)
    (h : p ≠ 2 → p ∣ p ^ k → (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p))
    (h2 : 2 ∣ p ^ k → a ≡ 1 [ZMOD ((p ^ k).gcd 8 : ℕ)]) :
    IsSquare (a : ZMod (p ^ k)) := by
  have hpk : p ∣ p ^ k := dvd_pow_self p hk
  rcases eq_or_ne p 2 with rfl | hp2
  · have ha2 := h2 hpk
    rcases le_or_gt k 3 with hk3 | hk3
    · -- The modulus divides `8`, so `a` is `1` modulo `2 ^ k`.
      rw [Nat.gcd_eq_left (show 2 ^ k ∣ 8 from pow_dvd_pow 2 hk3)] at ha2
      exact ⟨1, by rw [(intCast_eq_intCast_iff a 1 _).2 ha2, Int.cast_one, mul_one]⟩
    · rw [Nat.gcd_eq_right (show 8 ∣ 2 ^ k from pow_dvd_pow 2 hk3.le)] at ha2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      obtain ⟨u, hu⟩ := exists_unit_sq_mul_intCast_eq_of_modEq_eight k odd_one ha2
      exact ⟨u, by rw [← hu, Int.cast_one, one_mul, sq]⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ha, x, hx⟩ := h hp2 hpk
    have hcop : Nat.Coprime 2 (p ^ k / p) :=
      (((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm).pow_right k).coprime_dvd_right
        (Nat.div_dvd_of_dvd hpk)
    obtain ⟨y, hy, -⟩ := (bijOn_castHom_nthRoots_of_primeFactors_subset hpk
      (Nat.primeFactors_pow p hk).subset hcop ha.isUnit).surjOn
      (show x ^ 2 = a by rw [hx, sq])
    exact ⟨y, by rw [← sq]; exact hy.symm⟩

/-- The square root in `ZMod.exists_unit_sq_eq_intCast_of_forall_prime`, by the Chinese remainder
theorem from the case of a prime power. -/
private theorem isSquare_intCast_of_forall_prime_of_modEq_gcd {N : ℕ} {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N → (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p))
    (h2 : 2 ∣ N → a ≡ 1 [ZMOD (N.gcd 8 : ℕ)]) : IsSquare (a : ZMod N) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero =>
    -- No prime divides `a`, so `a` is `1` or `-1`, and the latter is not `1` modulo `8`.
    have ha8 : a % 8 = 1 := by simpa [Int.ModEq] using h2 (dvd_zero 2)
    have ha : a.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
      rcases eq_or_ne p 2 with rfl | hp2
      · omega
      · exact (h p hp hp2 (dvd_zero p)).1 <|
          (intCast_zmod_eq_zero_iff_dvd a p).2 (Int.natCast_dvd.2 hpa)
    obtain rfl : a = 1 := by omega
    exact ⟨1, by simp⟩
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    exact isSquare_intCast_prime_pow hp hk.ne' (h p hp) h2
  | coprime m n _ _ hmn ihm ihn =>
    obtain ⟨x, hx⟩ := ihm (fun p hp hp2 hpm ↦ h p hp hp2 (hpm.mul_right n)) fun h' ↦
      (h2 (h'.mul_right n)).of_dvd <|
        Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_gcd_of_dvd_left 8 (dvd_mul_right m n))
    obtain ⟨y, hy⟩ := ihn (fun p hp hp2 hpn ↦ h p hp hp2 (hpn.mul_left m)) fun h' ↦
      (h2 (h'.mul_left m)).of_dvd <|
        Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_gcd_of_dvd_left 8 (dvd_mul_left n m))
    refine ⟨(chineseRemainder hmn).symm (x, y), (chineseRemainder hmn).injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, map_intCast]
    exact Prod.ext hx hy

/-- **Unit square roots modulo `N` from square roots modulo its prime factors.** Suppose that an
integer `a` is a nonzero square modulo every odd prime `p` with `p ∣ N`, and that
`a ≡ 1` modulo `gcd (N, 8)` if `2 ∣ N`. Then `a` is the square of a unit modulo `N`. For `N = 0`
every prime divides `N` and `gcd (0, 8) = 8`, and the hypotheses leave only `a = 1`. -/
theorem exists_unit_sq_eq_intCast_of_forall_prime {N : ℕ} {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N → (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p))
    (h2 : 2 ∣ N → a ≡ 1 [ZMOD (N.gcd 8 : ℕ)]) : ∃ u : (ZMod N)ˣ, (u : ZMod N) ^ 2 = a := by
  -- No prime divides both `N` and `a`, so `a` is a unit, and so is every square root of `a`.
  have hnd (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : ¬ p ∣ a.natAbs := fun hpa ↦ by
    have hpa := Int.natCast_dvd.2 hpa
    rcases eq_or_ne p 2 with rfl | hp2
    · have := (h2 hpN).of_dvd (Int.natCast_dvd_natCast.2 (Nat.dvd_gcd hpN (by norm_num)))
      rw [Int.ModEq] at this
      omega
    · exact (h p hp hp2 hpN).1 ((intCast_zmod_eq_zero_iff_dvd a p).2 hpa)
  have hau : IsUnit (a : ZMod N) := by
    rw [Int.isUnit_intCast_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact (Nat.coprime_of_dvd hnd).symm
  obtain ⟨x, hx⟩ := isSquare_intCast_of_forall_prime_of_modEq_gcd h h2
  obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_left (hx ▸ hau)
  exact ⟨u, by rw [hx, sq]⟩

/-- **Squares modulo `N` from squares modulo its prime factors.** An integer that is a nonzero
square modulo every odd prime `p` with `p ∣ N`, and is `1` modulo `8` if `2 ∣ N`, is a square
modulo `N`. For `N = 0` every prime divides `N`, and the hypotheses leave only the integer `1`.
`ZMod.exists_unit_sq_eq_intCast_of_forall_prime` gives a unit square root, under a weaker condition
at `2`. -/
theorem isSquare_intCast_of_forall_prime {N : ℕ} {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N → (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p))
    (h2 : 2 ∣ N → a % 8 = 1) : IsSquare (a : ZMod N) := by
  obtain ⟨u, hu⟩ := exists_unit_sq_eq_intCast_of_forall_prime h fun hN ↦ by
    have h8 : a ≡ 1 [ZMOD 8] := by simp [Int.ModEq, h2 hN]
    exact h8.of_dvd (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right N 8))
  exact ⟨u, by rw [← hu, sq]⟩

/-! Modulo `9`, the units `4` and `7` are `2 ^ 2` and `4 ^ 2`. The hypothesis that `p` is odd is
needed: `5` is congruent to one modulo `2` but is not a square modulo `8`. -/

example : (2 : ZMod 9) ^ 2 = 4 ∧ (4 : ZMod 9) ^ 2 = 7 := by decide

example : ¬ ∃ x : ZMod 8, x ^ 2 = 5 := by decide

end ZMod
