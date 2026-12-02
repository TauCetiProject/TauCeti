/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.NumberTheory.Multiplicity

/-!
# Minimal periods and Frobenius orbits of prime-power roots of unity

For a commutative monoid `M`, `q > 1`, and a primitive `(q ^ n - 1)`-th root of unity `ξ : M`,
if `r ∣ q - 1` for every prime `r ∣ n` (and `4 ∣ q - 1` when `2 ∣ n`), then every prime power
`ξ ^ l ^ a` (`l` prime) has full minimal period `n` under `x ↦ x ^ q`, so `(ξ ^ l ^ a) ^ q ^ i`
(`0 ≤ i < n`) are pairwise distinct. Over a finite field `k` of order `q`,
`TauCeti.FiniteField.pow_card_pow_eq_self_iff` yields `(minpoly k (ξ ^ l ^ a)).natDegree = n`.

## Main results

* `IsPrimitiveRoot.minimalPeriod_pow_prime_pow`: `Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n`.
* `IsPrimitiveRoot.injOn_Iio_pow_pow_prime_pow`: `(ξ ^ l ^ a) ^ q ^ i` are distinct for `i < n`.
* `TauCeti.FiniteField.natDegree_minpoly_pow_prime_pow`: `(minpoly k (ξ ^ l ^ a)).natDegree = n`.

## Attribution

Adapted from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/LocalGL/Green/LabelCharacters.lean`
(`New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`), generalized to an arbitrary commutative monoid
`M`, `q > 1`, and degree `n` whose prime factors `r` divide `q - 1` (with `4 ∣ q - 1` if `2 ∣ n`).
-/

public section

namespace IsPrimitiveRoot

/-- If `1 < q`, `r ∣ q - 1` for every prime `r ∣ n`, and `4 ∣ q - 1` when `2 ∣ n`, then any
prime power `ξ ^ l ^ a` (`l` prime) of a primitive `(q ^ n - 1)`-th root of unity `ξ` has minimal
period `n` under `x ↦ x ^ q`. -/
theorem minimalPeriod_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) (h4 : 2 ∣ n → 4 ∣ q - 1)
    (hl : l.Prime) (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n := by
  have hn : n ≠ 0 := Nat.ne_zero_of_forall_prime_dvd (Nat.sub_ne_zero_of_lt hq) hdvd
  have hqn_pos : 0 < q ^ n - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq hn)
  obtain ⟨u, hu⟩ := (hξ.isUnit hqn_pos.ne').pow (l ^ a)
  have hper_iff (k : ℕ) :
      Function.IsPeriodicPt (· ^ q) k (ξ ^ l ^ a) ↔ (ξ ^ l ^ a) ^ (q ^ k - 1) = 1 := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_pow k q (by omega)), pow_succ]
    exact ⟨fun h ↦ by simpa [← hu, mul_assoc] using congrArg (· * ((u⁻¹ : Mˣ) : M)) h,
      fun h ↦ by rw [h, one_mul]⟩
  have hd_dvd : Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) ∣ n :=
    ((hper_iff n).mpr (by rw [pow_right_comm, hξ.pow_eq_one, one_pow])).minimalPeriod_dvd
  refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) (le_of_not_gt fun hd_lt ↦ ?_)
  set d := Function.minimalPeriod (· ^ q) (ξ ^ l ^ a)
  set r := (n / d).minFac
  have hr : r.Prime :=
    Nat.minFac_prime ((Nat.lt_div_iff_mul_lt' hd_dvd 1).mpr (by simpa using hd_lt)).ne'
  have hr_dvd_n : r ∣ n := (Nat.minFac_dvd (n / d)).trans (Nat.div_dvd_of_dvd hd_dvd)
  set k := n / r
  have hkr : k * r = n := Nat.div_mul_cancel hr_dvd_n
  have hper_k : (ξ ^ l ^ a) ^ (q ^ k - 1) = 1 := by
    obtain ⟨c, hc⟩ := Nat.minFac_dvd (n / d)
    have hd_eq : k = d * c := Nat.eq_of_mul_eq_mul_right hr.pos
      (by rw [hkr, mul_right_comm, mul_assoc, ← hc, Nat.mul_div_cancel' hd_dvd])
    exact (hper_iff k).mp (hd_eq ▸ (Function.isPeriodicPt_minimalPeriod (· ^ q) _).mul_const c)
  have hqk_gt : 1 < q ^ k := one_lt_pow₀ hq (fun hk0 ↦ hn (by rw [← hkr, hk0, zero_mul]))
  have hmod_r : q ^ k ≡ 1 [MOD r] := by
    simpa only [one_pow] using ((Nat.modEq_iff_dvd' hq.le).mpr (hdvd r hr hr_dvd_n)).symm.pow k
  have hmod_4 : r = 2 → q ^ k ≡ 1 [MOD 4] := fun hr2 ↦ by
    simpa only [one_pow] using
      ((Nat.modEq_iff_dvd' hq.le).mpr (h4 (hr2 ▸ hr_dvd_n))).symm.pow k
  have hgeom : (q ^ k - 1) * ∑ i ∈ Finset.range r, (q ^ k) ^ i = q ^ n - 1 := by
    rw [mul_comm, geom_sum_mul_of_one_le hqk_gt.le, ← pow_mul, hkr]
  have : Fact r.Prime := ⟨hr⟩
  exact Nat.geom_sum_not_dvd_prime_pow a hqk_gt hmod_r hmod_4 hl
    ((hξ.pow hqn_pos hgeom.symm).dvd_of_pow_eq_one (l ^ a) (by rw [pow_right_comm, hper_k]))

/-- If `1 < q`, `r ∣ q - 1` for every prime `r ∣ n`, and `4 ∣ q - 1` when `2 ∣ n`, then
`(ξ ^ l ^ a) ^ q ^ i` (`0 ≤ i < n`) are pairwise distinct for any primitive `(q ^ n - 1)`-th root
of unity `ξ` and prime `l`. -/
theorem injOn_Iio_pow_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) (h4 : 2 ∣ n → 4 ∣ q - 1)
    (hl : l.Prime) (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    (Set.Iio n).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ q ^ i := by
  simpa only [hξ.minimalPeriod_pow_prime_pow a hq hdvd h4 hl, pow_iterate] using
    Function.iterate_injOn_Iio_minimalPeriod (f := fun y : M ↦ y ^ q) (x := ξ ^ l ^ a)

end IsPrimitiveRoot

namespace TauCeti.FiniteField

/-- Over a finite field `k` of order `q`, if `r ∣ q - 1` for every prime `r ∣ n`, `4 ∣ q - 1` when
`2 ∣ n`, `l` is prime, and `ξ` is a primitive `(q ^ n - 1)`-th root of unity in an integral domain
`k`-algebra `K`, then the minimal polynomial of `ξ ^ l ^ a` over `k` has degree `n`. -/
theorem natDegree_minpoly_pow_prime_pow {k K : Type*} [Field k] [Fintype k] [CommRing K]
    [IsDomain K] [Algebra k K] {ξ : K} {n l : ℕ} (a : ℕ)
    (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ Fintype.card k - 1)
    (h4 : 2 ∣ n → 4 ∣ Fintype.card k - 1) (hl : l.Prime)
    (hξ : IsPrimitiveRoot ξ (Fintype.card k ^ n - 1)) :
    (minpoly k (ξ ^ l ^ a)).natDegree = n := by
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hmin := hξ.minimalPeriod_pow_prime_pow a hq hdvd h4 hl
  have hfix_n : (ξ ^ l ^ a) ^ Fintype.card k ^ n = ξ ^ l ^ a := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate, hmin] using
      Function.isPeriodicPt_minimalPeriod (· ^ Fintype.card k) (ξ ^ l ^ a)
  have hqn_pos : 0 < Fintype.card k ^ n - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ hq
      (Nat.ne_zero_of_forall_prime_dvd (Nat.sub_ne_zero_of_lt hq) hdvd))
  have hint : IsIntegral k (ξ ^ l ^ a) :=
    .of_pow hqn_pos (by rw [pow_right_comm, hξ.pow_eq_one, one_pow]; exact isIntegral_one)
  have hiff (m : ℕ) :=
    pow_card_pow_eq_self_iff (n := m) (minpoly.irreducible hint) (minpoly.aeval k (ξ ^ l ^ a))
  have hper : Function.IsPeriodicPt (· ^ Fintype.card k) (minpoly k (ξ ^ l ^ a)).natDegree
      (ξ ^ l ^ a) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]; exact (hiff _).mpr dvd_rfl
  exact Nat.dvd_antisymm ((hiff n).mp hfix_n) (hmin ▸ hper.minimalPeriod_dvd)

end TauCeti.FiniteField
