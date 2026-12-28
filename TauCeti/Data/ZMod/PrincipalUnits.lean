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
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Artinian.Module
-- Supplies completeness of Artinian local rings, needed by the Henselian instance.
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

/-!
# Units congruent to one modulo a prime

For a prime `p`, the units of `ZMod (p ^ (k + 1))` that reduce to `1` in `ZMod p` form the kernel
of the reduction `ZMod.unitsMap`. That kernel has `p ^ k` elements, so raising to a power `n`
coprime to `p` permutes it. In particular, for an odd prime `p` every unit congruent to one
modulo `p` is a square modulo every power of `p`. This is the finite-level, group-order form of
the Hensel argument for principal units.

Consequently, for `n` coprime to `p` and an integer `a` prime to `p`, reduction modulo `p` is a
bijection from the `n`-th roots of `a` modulo `p ^ k` (`k ≠ 0`) to those modulo `p`. Surjectivity
is Hensel's lemma `TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq` in the Henselian
local ring `ZMod (p ^ k)`, and injectivity holds because two `n`-th roots of `a` with the same
reduction differ by a principal unit whose `n`-th power is `1`.

## Main results

* `ZMod.card_ker_unitsMap_prime_pow`: the kernel of `(ZMod (p ^ (k + 1)))ˣ → (ZMod p)ˣ` has
  `p ^ k` elements.
* `ZMod.pow_eq_one_of_unitsMap_eq_one`: for every natural number `l`, a unit of
  `ZMod (l ^ (a + 1))` congruent to one modulo `l` has `l ^ a`-th power `1`.
* `ZMod.existsUnique_pow_eq_of_unitsMap_eq_one`: for `n` coprime to `p`, a unit congruent to one
  modulo `p` has a unique `n`-th root among the units congruent to one modulo `p`.
* `ZMod.isSquare_of_unitsMap_eq_one`: for an odd prime `p`, a unit of `ZMod (p ^ (k + 1))`
  congruent to one modulo `p` is a square.
* `ZMod.isSquare_of_unitsMap_div_eq_one`: for an odd prime `p` with `p ^ 2 ∣ N`, every unit
  modulo `N` that is `1` modulo `N / p` is a square.
* `ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots`: for `n` coprime to `p`, a unit `a` has
  as many `n`-th roots modulo `p ^ k` as modulo `p`.
* `ZMod.isPGroup_units_prime_pow_iff`: for `k ≠ 0`, `(ZMod (p ^ k))ˣ` is a `p`-group exactly when
  `p = 2`.
* `ZMod.geom_sum_orderOf_mul_eq_zero_iff`: for `u` congruent to one modulo `4` when `p = 2`, the
  elements of `ZMod (p ^ r)` killed by `1 + u + ⋯ + u ^ (m - 1)`, with `m` the order of `u`, are
  the multiples of `u - 1`.

## References

* Keith Conrad, *Hensel's lemma*, Example 2.8.
-/

public section

open scoped TauCeti.ExactDivisor

namespace ZMod

/-- The units of `ZMod (p ^ (k + 1))` congruent to one modulo the prime `p` form a subgroup
with `p ^ k` elements. -/
theorem card_ker_unitsMap_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (h : p ∣ p ^ (k + 1)) :
    Nat.card (unitsMap h).ker = p ^ k := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard := card_ker_unitsMap_mul_totient h
  rw [Nat.totient_prime hp, Nat.totient_prime_pow_succ hp] at hcard
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hcard

/-- **Units congruent to one modulo `l` have `l`-power order.** For every natural number `l`, a
unit of `ZMod (l ^ (a + 1))` whose reduction to `ZMod l` is `1` has `l ^ a`-th power `1`. -/
theorem pow_eq_one_of_unitsMap_eq_one {l a : ℕ} {h : l ∣ l ^ (a + 1)}
    {u : (ZMod (l ^ (a + 1)))ˣ} (hu : unitsMap h u = 1) : u ^ l ^ a = 1 := by
  -- An integer lift `U` of `u` is `1` modulo `l`, so `U ^ l ^ a` is `1` modulo `l ^ (a + 1)`.
  set U : ℤ := cast (u : ZMod (l ^ (a + 1)))
  have h1 : (l : ℤ) ∣ U - 1 := (intCast_eq_intCast_iff_dvd_sub 1 U l).1 <| by
    simpa [U, ← unitsMap_val h] using (congrArg Units.val hu).symm
  have h2 := dvd_sub_pow_of_dvd_sub h1 a
  ext
  simpa [U] using ((intCast_eq_intCast_iff_dvd_sub 1 (U ^ l ^ a) (l ^ (a + 1))).2
    (by simpa using h2)).symm

/-- **`n`-th roots of units congruent to one modulo a prime.** If `n` is coprime to the prime
`p`, every unit of `ZMod (p ^ (k + 1))` congruent to one modulo `p` has exactly one `n`-th root
among the units congruent to one modulo `p`. -/
theorem existsUnique_pow_eq_of_unitsMap_eq_one {p k n : ℕ} (hp : p.Prime) (hn : n.Coprime p)
    {h : p ∣ p ^ (k + 1)} {u : (ZMod (p ^ (k + 1)))ˣ} (hu : unitsMap h u = 1) :
    ∃! v : (ZMod (p ^ (k + 1)))ˣ, unitsMap h v = 1 ∧ v ^ n = u := by
  have hcop : (Nat.card (unitsMap h).ker).Coprime n := by
    rw [card_ker_unitsMap_prime_pow hp k h]
    exact (hn.pow_right k).symm
  -- The `n`-th power map is a bijection of the kernel, whose order `p ^ k` is prime to `n`.
  obtain ⟨⟨v, hv⟩, hvu, huniq⟩ := (Nat.Coprime.pow_left_bijective hcop).existsUnique ⟨u, hu⟩
  refine ⟨v, ⟨hv, by simpa using congrArg Subtype.val hvu⟩, fun w ⟨hw, hwu⟩ ↦ ?_⟩
  simpa using congrArg Subtype.val (huniq ⟨w, hw⟩ (Subtype.ext (by simpa using hwu)))

/-- **Units congruent to one modulo an odd prime are squares.** For an odd prime `p`, every unit
of `ZMod (p ^ (k + 1))` whose reduction to `ZMod p` is `1` is a square of a unit. -/
theorem isSquare_of_unitsMap_eq_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {h : p ∣ p ^ (k + 1)} {u : (ZMod (p ^ (k + 1)))ˣ} (hu : unitsMap h u = 1) : IsSquare u := by
  have hn : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  obtain ⟨v, ⟨-, hv⟩, -⟩ := existsUnique_pow_eq_of_unitsMap_eq_one hp hn hu
  exact ⟨v, by rw [← hv, sq]⟩

/-- **Units that are `1` modulo `N / p` are squares, for an odd prime `p` with `p ^ 2 ∣ N`.**
Modulo the exact power `p ^ k` of `p` in `N` such a unit is `1` modulo `p`, so it is a square
there (`ZMod.isSquare_of_unitsMap_eq_one`); modulo the prime-to-`p` part it is `1`. The Chinese
remainder theorem glues the two square roots. -/
theorem isSquare_of_unitsMap_div_eq_one {N p : ℕ} [NeZero N] (hp : p.Prime) (hp2 : p ≠ 2)
    (hN : p ^ 2 ∣ N) {h : N / p ∣ N} {u : (ZMod N)ˣ} (hu : unitsMap h u = 1) : IsSquare u := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hk : 2 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN0).mp hN
  obtain ⟨k, hk'⟩ : ∃ k, N.factorization p = k + 1 := ⟨N.factorization p - 1, by omega⟩
  have hQ : p ^ (k + 1) ∥ N := hk' ▸ TauCeti.Nat.isExactDivisor_primePow
  -- Both `p` and the prime-to-`p` part `N / p ^ (k + 1)` divide `N / p`.
  have hpN : p ∣ N := (dvd_pow_self p two_ne_zero).trans hN
  have hpNp : p ∣ N / p := (Nat.dvd_div_iff_mul_dvd hpN).mpr (by rwa [← sq])
  have hp1 : p ∣ p ^ (k + 1) := dvd_pow_self p k.succ_ne_zero
  have hcomp : N / p ^ (k + 1) ∣ N / p := Nat.div_dvd_div_left hQ.dvd hp1
  have h1 : unitsMap hp1 (hQ.unitsEquivProd u).1 = 1 := by
    rw [hQ.unitsEquivProd_apply_fst, ← MonoidHom.comp_apply, unitsMap_comp,
      ← unitsMap_comp hpNp h, MonoidHom.comp_apply, hu, map_one]
  have h2 : (hQ.unitsEquivProd u).2 = 1 := by
    rw [hQ.unitsEquivProd_apply_snd, ← unitsMap_comp hcomp h, MonoidHom.comp_apply, hu, map_one]
  obtain ⟨v, hv⟩ := isSquare_of_unitsMap_eq_one hp hp2 h1
  refine ⟨hQ.unitsEquivProd.symm (v, 1), hQ.unitsEquivProd.injective ?_⟩
  rw [map_mul, MulEquiv.apply_symm_apply, Prod.mk_mul_mk, mul_one, ← hv, ← h2]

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
    have huniq := existsUnique_pow_eq_of_unitsMap_eq_one (Fact.out : p.Prime) hn (map_one _)
      (h := hdvd)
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
    (hu : p = 2 → (4 : ZMod (p ^ r)) ∣ u - 1) (hr : r ≠ 0) (hpu : (p : ZMod (p ^ r)) ∣ u - 1)
    (hu1 : u ≠ 1) :
    ∃ s W, ¬ p ∣ W ∧ 1 ≤ s ∧ s < r ∧ s + 2 ≤ p * s ∧
      u - 1 = ((p ^ s * W : ℕ) : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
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

/-- For `1 ≤ s` with `s + 2 ≤ p * s` and `W` prime to `p`, the geometric sum
`∑_{i < p ^ t} (1 + p ^ s * W) ^ i` is `p ^ t` times a natural number prime to `p`. -/
private theorem exists_geom_sum_prime_pow_eq {p s W : ℕ} (hp : p.Prime) (hs1 : 1 ≤ s)
    (hsp : s + 2 ≤ p * s) (hW : ¬ p ∣ W) (t : ℕ) :
    ∃ c, ¬ p ∣ c ∧ ∑ i ∈ Finset.range (p ^ t), (p ^ s * W + 1) ^ i = p ^ t * c := by
  -- `(1 + p ^ s * W) ^ p ^ t = 1 + p ^ (t + s) * (W + p * Y)`, so the geometric sum `S`
  -- satisfies `S * W = p ^ t * (W + p * Y)`.
  obtain ⟨Y, hY⟩ := exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := p ^ s) (v := p) hp
    (dvd_pow_self p (by omega)) (by
      rw [Nat.cast_id, ← pow_mul, show p * p ^ s * p = p ^ (s + 2) by ring]
      exact pow_dvd_pow p (by linarith [mul_comm p s])) W t
  rw [Nat.cast_id] at hY
  set S := ∑ i ∈ Finset.range (p ^ t), (p ^ s * W + 1) ^ i with hS
  have hgeom : S * (p ^ s * W) + 1 = 1 + p ^ t * p ^ s * (W + p * Y) := by
    rw [hS, geom_sum_mul_add, add_comm _ 1, hY]
  have hSW : S * W = p ^ t * (W + p * Y) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) ?_
    calc p ^ s * (S * W) = S * (p ^ s * W) := by ring
      _ = p ^ t * p ^ s * (W + p * Y) := by omega
      _ = p ^ s * (p ^ t * (W + p * Y)) := by ring
  obtain ⟨c, hc⟩ : p ^ t ∣ S :=
    (Nat.Coprime.pow_left t ((hp.coprime_iff_not_dvd).2 hW)).dvd_of_dvd_mul_right ⟨_, hSW⟩
  refine ⟨c, fun hpc ↦ ?_, hc⟩
  have hcW : c * W = W + p * Y := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos t) <| by
    rw [← mul_assoc, ← hc, hSW]
  exact hW ((Nat.dvd_add_left (dvd_mul_right p Y)).1 (hcW ▸ dvd_mul_of_dvd_left hpc W))

/-- **The norm of a principal unit.** Let `p` be a prime, and let `u ∈ ZMod (p ^ r)` be congruent
to one modulo `4` if `p = 2`. Let `m` be the multiplicative order of `u`. Then an element `y` is
killed by `1 + u + ⋯ + u ^ (m - 1)` exactly when it is a multiple of `u - 1`.

For a unit `u` this says that the first cohomology of the cyclic group generated by `u`, acting on
`ZMod (p ^ r)` by multiplication, vanishes. The hypothesis at `p = 2` is needed: modulo `4` the
unit `u = -1` has order `2`, and `1 + u = 0` kills `1`, which is not a multiple of `u - 1 = 2`. -/
theorem geom_sum_orderOf_mul_eq_zero_iff {p r : ℕ} [Fact p.Prime] {u : ZMod (p ^ r)}
    (hu : p = 2 → (4 : ZMod (p ^ r)) ∣ u - 1) (y : ZMod (p ^ r)) :
    (∑ i ∈ Finset.range (orderOf u), u ^ i) * y = 0 ↔ u - 1 ∣ y := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hy ↦ ?_, ?_⟩
  swap
  · rintro ⟨z, rfl⟩
    rw [← mul_assoc, geom_sum_mul, pow_orderOf_eq_one, sub_self, zero_mul]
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
  obtain ⟨s, W, hW, hs1, hsr, hsp, hux⟩ := exists_sub_one_eq_prime_pow_mul hu hr hpu hu1
  obtain ⟨t, rfl⟩ : ∃ t, r = t + s := ⟨r - s, by omega⟩
  have hunit (c : ℕ) (hc : ¬ p ∣ c) : IsUnit (c : ZMod (p ^ (t + s))) :=
    (isUnit_iff_coprime c _).2 (Nat.Coprime.pow_right _ (Nat.coprime_comm.1
      ((hp.coprime_iff_not_dvd).2 hc)))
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
  obtain ⟨c, hcp, hc⟩ := exists_geom_sum_prime_pow_eq hp hs1 hsp hW t
  have hN : ∑ i ∈ Finset.range (orderOf u), u ^ i =
      (p : ZMod (p ^ (t + s))) ^ t * (c : ZMod (p ^ (t + s))) := by
    rw [hord, hueq, ← Nat.cast_pow, ← Nat.cast_mul, ← hc, Nat.cast_sum]
    simp only [Nat.cast_pow]
  -- So `p ^ t * y = 0`, that is, `p ^ s ∣ y`, and `u - 1` is `p ^ s` times the unit `W`.
  rw [hN, mul_comm ((p : ZMod (p ^ (t + s))) ^ t), mul_assoc, (hunit c hcp).mul_right_eq_zero]
    at hy
  rw [← natCast_zmod_val y, ← Nat.cast_pow, ← Nat.cast_mul, natCast_eq_zero_iff] at hy
  obtain ⟨k, hk⟩ : p ^ s ∣ y.val :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos t) (by rwa [← pow_add])
  rw [hux, Nat.cast_mul, (hunit W hW).mul_right_dvd, ← natCast_zmod_val y, hk, Nat.cast_mul]
  exact dvd_mul_right _ _

/-! Modulo `9`, the units `4` and `7` are `2 ^ 2` and `4 ^ 2`. The hypothesis that `p` is odd is
needed: `5` is congruent to one modulo `2` but is not a square modulo `8`. -/

example : (2 : ZMod 9) ^ 2 = 4 ∧ (4 : ZMod 9) ^ 2 = 7 := by decide

example : ¬ ∃ x : ZMod 8, x ^ 2 = 5 := by decide

end ZMod
