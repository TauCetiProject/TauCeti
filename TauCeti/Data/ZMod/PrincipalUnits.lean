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
import Mathlib.RingTheory.Artinian.Module
-- Supplies completeness of Artinian local rings, needed by the Henselian instance.
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.NumberTheory.Multiplicity
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

/-!
# Units congruent to one modulo a divisor of the modulus

Let `d ∣ N` with `N ≠ 0`, and let every prime factor of `N` divide `d`. The units of `ZMod N` that
reduce to `1` in `ZMod d` form the kernel of the reduction `ZMod.unitsMap`. That kernel has `N / d`
elements, so its elements have `(N / d)`-th power `1`, and raising to a power `n` coprime to `N / d`
permutes it. The cases used below are `d = p`, `N = p ^ (k + 1)`, where the kernel has `p ^ k`
elements, and `d = N / p` with `p ^ 2 ∣ N`, where it has `p`. In particular, for odd `p` every unit
congruent to one modulo `p` is a square modulo every power `p ^ (k + 1)`. For a prime `p` this is
the finite-level, group-order form of the Hensel argument for principal units.

Consequently, for a prime `p`, for `n` coprime to `p` and for an integer `a` prime to `p`, reduction
modulo `p` is a bijection from the `n`-th roots of `a` modulo `p ^ k` (`k ≠ 0`) to those modulo `p`.
Surjectivity is Hensel's lemma `TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq` in the
Henselian local ring `ZMod (p ^ k)`, and injectivity holds because two `n`-th roots of `a` with the
same reduction differ by a principal unit whose `n`-th power is `1`.

## Main results

* `ZMod.card_ker_unitsMap_pow_succ`: for `p ≠ 0`, the kernel of `(ZMod (p ^ (k + 1)))ˣ → (ZMod p)ˣ`
  has `p ^ k` elements.
* `ZMod.pow_div_eq_one_of_unitsMap_eq_one`: if `d ∣ N` and every prime factor of `N` divides `d`,
  a unit modulo `N` that is `1` modulo `d` has `(N / d)`-th power `1`.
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
* `ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots`: for a prime `p`, `n` coprime to `p` and
  `k ≠ 0`, an integer `a` prime to `p` has as many `n`-th roots modulo `p ^ k` as modulo `p`.
* `ZMod.isSquare_intCast_of_forall_prime`: an integer that is a nonzero square modulo every odd
  prime factor of `N`, and `1` modulo `8` if `N` is even, is a square modulo `N`.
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

/-- If `d ∣ N`, `N ≠ 0` and every prime factor of `N` divides `d`, the kernel of the reduction
`(ZMod N)ˣ → (ZMod d)ˣ` has `N / d` elements. -/
private theorem card_ker_unitsMap_of_primeFactors_subset {d N : ℕ} [NeZero N] (h : d ∣ N)
    (hs : N.primeFactors ⊆ d.primeFactors) : Nat.card (unitsMap h).ker = N / d :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ MonoidHom.mem_ker)).trans
    (card_unitsMap_fiber_of_primeFactors_subset h hs 1)

/-- For `p ≠ 0`, the units of `ZMod (p ^ (k + 1))` congruent to one modulo `p` form a subgroup
with `p ^ k` elements. -/
theorem card_ker_unitsMap_pow_succ {p : ℕ} (hp : p ≠ 0) (k : ℕ) (h : p ∣ p ^ (k + 1)) :
    Nat.card (unitsMap h).ker = p ^ k := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp⟩
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)]
  exact (card_ker_unitsMap_of_primeFactors_subset h
    (Nat.primeFactors_pow p k.succ_ne_zero).subset).trans hdiv

/-- A unit whose reduction to the full modulus is `1` is `1`. -/
private theorem eq_one_of_unitsMap_eq_one_of_eq {d N : ℕ} (hd : d = N) {h : d ∣ N} {u : (ZMod N)ˣ}
    (hu : unitsMap h u = 1) : u = 1 := by
  subst hd
  simpa [unitsMap_self] using hu

/-- **Units that are `1` modulo `d` have `(N / d)`-th power `1`**, if `d ∣ N` and every prime factor
of `N` divides `d`. For `N = 0` the exponent is `0`. -/
theorem pow_div_eq_one_of_unitsMap_eq_one {d N : ℕ} {h : d ∣ N}
    (hs : N.primeFactors ⊆ d.primeFactors) {u : (ZMod N)ˣ} (hu : unitsMap h u = 1) :
    u ^ (N / d) = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.zero_div, pow_zero]
  have : NeZero N := ⟨hN⟩
  rw [← card_ker_unitsMap_of_primeFactors_subset h hs]
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((unitsMap h).ker.orderOf_dvd_natCard (MonoidHom.mem_ker.mpr hu))

/-- **`n`-th roots of units congruent to one modulo `d`.** Let `d ∣ N`, let every prime factor of
`N` divide `d`, and let `n` be coprime to `N / d`. Then every unit modulo `N` that is `1` modulo `d`
has exactly one `n`-th root among the units that are `1` modulo `d`. -/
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
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using hn
  · rw [pow_succ, Nat.mul_div_cancel _ hp]
    exact hn.pow_right k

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
  have hpNp : p ∣ N / p := (Nat.dvd_div_iff_mul_dvd hpN).mpr (by rwa [← sq])
  -- A prime factor of `N = p * (N / p)` divides `N / p`, since `p` does.
  have hs : N.primeFactors ⊆ (N / p).primeFactors := by
    have hdvd : N ∣ (N / p) ^ 2 := by
      rw [sq]
      nth_rw 1 [← Nat.mul_div_cancel' hpN]
      exact mul_dvd_mul_right hpNp _
    have hNp : N / p ≠ 0 := fun h0 ↦ hN0 (Nat.eq_zero_of_zero_dvd (h0 ▸ h))
    exact (Nat.primeFactors_mono hdvd (pow_ne_zero 2 hNp)).trans
      (Nat.primeFactors_pow _ two_ne_zero).subset
  simpa only [Nat.div_div_self hpN hN0] using pow_div_eq_one_of_unitsMap_eq_one hs hu

/-- **Units that are `1` modulo `N / p` are squares.** For odd `p` with `p ^ 2 ∣ N`, every unit
modulo `N` whose reduction modulo `N / p` is `1` is a square of a unit. -/
theorem isSquare_of_unitsMap_div_eq_one {N p : ℕ} (hp : Odd p) (hN : p ^ 2 ∣ N) {h : N / p ∣ N}
    {u : (ZMod N)ˣ} (hu : unitsMap h u = 1) : IsSquare u :=
  -- The order of `u` divides `p`, so it is odd.
  TauCeti.isSquare_of_odd_orderOf <|
    hp.of_dvd_nat (orderOf_dvd_of_pow_eq_one (pow_eq_one_of_unitsMap_div_eq_one hN hu))

/-- **Hensel's lemma for `n`-th roots, as a count.** For `n` coprime to the prime `p`, an integer
`a` prime to `p` and `k ≠ 0`, reduction modulo `p` is a bijection from the `n`-th roots of `a`
modulo `p ^ k` to those modulo `p`; so there are equally many. -/
theorem natCard_nthRoots_prime_pow_eq_natCard_nthRoots {p n k : ℕ} [Fact p.Prime]
    (hn : n.Coprime p) (hk : k ≠ 0) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    Nat.card {x : ZMod (p ^ k) // x ^ n = a} = Nat.card {x : ZMod p // x ^ n = a} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p hk
  set π := castHom hdvd (ZMod p)
  have hunit (x : ZMod (p ^ (k + 1))) (hx : π x ^ n = a) : IsUnit x := by
    refine (isUnit_prime_pow_iff_castHom_ne_zero p (k + 1) k.succ_ne_zero x).mpr fun h0 ↦ ha ?_
    rw [← hx, h0, zero_pow]
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.mp hn)
  have hπ (x : ZMod (p ^ (k + 1))) (hx : x ^ n = a) : π x ^ n = a := by
    rw [← map_pow, hx, map_intCast]
  refine Finset.card_bij (fun x _ ↦ π x) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun z hz ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hπ x hx
  · -- Two `n`-th roots of `a` with the same reduction differ by a principal unit `w` with
    -- `w ^ n = 1`, which is `1` by uniqueness of principal `n`-th roots.
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have huniq := existsUnique_pow_eq_of_unitsMap_eq_one hn (map_one _) (h := hdvd)
    have hw : (hunit y (hπ y hy)).unit * (hunit x (hπ x hx)).unit⁻¹ = 1 := by
      refine huniq.unique ⟨?_, ?_⟩ ⟨map_one _, one_pow n⟩
      · rw [map_mul, map_inv, mul_inv_eq_one]
        ext
        simpa [unitsMap_val, π] using hxy.symm
      · rw [mul_pow, inv_pow, mul_inv_eq_one]
        ext
        simp [hx, hy]
    simpa using congrArg Units.val (mul_inv_eq_one.mp hw).symm
  · -- `ZMod (p ^ (k + 1))` is a Henselian local ring whose residue map is the reduction `π`, so a
    -- lift of the simple root `z` of `X ^ n - a` modulo `p` lifts to a root.
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let : IsArtinianRing (ZMod (p ^ (k + 1))) := isArtinian_of_finite
    set x₀ : ZMod (p ^ (k + 1)) := (z.val : ZMod (p ^ (k + 1)))
    have hπx₀ : π x₀ ^ n = a := by rw [map_natCast, natCast_zmod_val, hz]
    obtain ⟨x, hx, hxx₀⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
      (u := (a : ZMod (p ^ (k + 1)))) ((isUnit_iff_coprime n _).mpr (hn.pow_right _))
      (hunit x₀ hπx₀)
      (by rw [← map_pow, residue_eq_residue_iff_castHom_eq p (k + 1),
        map_pow, hπx₀, map_intCast])
    exact ⟨x, by simpa using hx, by
      rw [(residue_eq_residue_iff_castHom_eq p (k + 1) x x₀).mp hxx₀,
        map_natCast, natCast_zmod_val]⟩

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

/-- **Squares modulo `N` from squares modulo its prime factors.** An integer that is a nonzero
square modulo every odd prime factor of `N`, and is `1` modulo `8` if `N` is even, is a square
modulo `N`. For `N = 0` the hypotheses leave only the integer `1`. -/
theorem isSquare_intCast_of_forall_prime {N : ℕ} {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N → (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p))
    (h2 : 2 ∣ N → a % 8 = 1) : IsSquare (a : ZMod N) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero =>
    -- No prime divides `a`, so `a` is `1` or `-1`, and the latter is not `1` modulo `8`.
    have ha8 := h2 (dvd_zero 2)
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
    have hpk : p ∣ p ^ k := dvd_pow_self p hk.ne'
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      obtain ⟨u, hu⟩ := exists_unit_sq_mul_intCast_eq_of_modEq_eight k (θ := a) odd_one
        (h2 hpk)
      exact ⟨u, by rw [← hu, Int.cast_one, one_mul, sq]⟩
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨ha, x, hx⟩ := h p hp hp2 hpk
      have hcard := natCard_nthRoots_prime_pow_eq_natCard_nthRoots (n := 2)
        ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm) hk.ne' ha
      have : Nonempty {x : ZMod p // x ^ 2 = a} := ⟨x, by rw [hx, sq]⟩
      have hpos : 0 < Nat.card {y : ZMod (p ^ k) // y ^ 2 = a} := by
        rw [hcard]
        exact Nat.card_pos
      obtain ⟨⟨y, hy⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨y, by rw [← hy, sq]⟩
  | coprime m n _ _ hmn ihm ihn =>
    obtain ⟨x, hx⟩ := ihm (fun p hp hp2 hpm ↦ h p hp hp2 (hpm.mul_right n))
      fun h' ↦ h2 (h'.mul_right n)
    obtain ⟨y, hy⟩ := ihn (fun p hp hp2 hpn ↦ h p hp hp2 (hpn.mul_left m))
      fun h' ↦ h2 (h'.mul_left m)
    refine ⟨(chineseRemainder hmn).symm (x, y), (chineseRemainder hmn).injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, map_intCast]
    exact Prod.ext hx hy

/-! Modulo `9`, the units `4` and `7` are `2 ^ 2` and `4 ^ 2`. The hypothesis that `p` is odd is
needed: `5` is congruent to one modulo `2` but is not a square modulo `8`. -/

example : (2 : ZMod 9) ^ 2 = 4 ∧ (4 : ZMod 9) ^ 2 = 7 := by decide

example : ¬ ∃ x : ZMod 8, x ^ 2 = 5 := by decide

end ZMod
