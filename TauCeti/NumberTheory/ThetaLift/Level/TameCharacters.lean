/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OrderOfElement.PPart
public import TauCeti.NumberTheory.ThetaLift.TypePrimeExceptions
import TauCeti.GroupTheory.OrderOfElement.Interval

/-!
# Tame character separation at type primes

For a generator of the units of the type residue field, the even powers with exponents
from `-2m` to `2m` give the tame labels of a chain with `m` steps. They are distinct,
and taking prime-to-`ℓ` parts preserves this separation outside the type prime's
exceptional set. The separation is the tame distinctness condition used in Levent
Alpöge's proof of Dirichlet GRH, `Formalism.MainNotions.TameDistinctF` in
[`AlignN.lean`][source].

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/LevelLetterCocycles/AlignN.lean
-/

public section

namespace TauCeti

open Set

/-- Outside the exceptional set, the primary part of `g - 1` is at most the fourth
root of a positive `g`, provided the exceptional set tests the first power of `g`. -/
theorem ordProj_sub_one_le_rpow_of_notMem_typePrimeExceptions {r g ℓ : ℕ} (hg : 0 < g)
    (hr : 0 < r) (hℓ : ℓ ∉ typePrimeExceptions r g) :
    (ordProj[ℓ] (g - 1) : ℝ) ≤ (g : ℝ) ^ (1 / 4 : ℝ) := by
  have hpow : (ordProj[ℓ] (g - 1)) ^ 4 ≤ g := by
    by_contra! hgt
    have hmem : ℓ ∈ (g - 1).primeFactors := by
      by_contra hnot
      have hzero : (g - 1).factorization ℓ = 0 := by
        exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hnot)
      simp [hzero] at hgt
      omega
    exact hℓ (mem_typePrimeExceptions.mpr (Or.inr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩,
      by simpa using hmem, by simpa using hgt⟩))
  rw [div_eq_mul_inv, one_mul, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by norm_num : (0 : ℝ) < 4), ← (Nat.cast_ofNat (R := ℝ) (n := 4)), Real.rpow_natCast]
  exact_mod_cast hpow

/-- The signed even powers of an element of order `g - 1` give distinct square labels
for `|j| ≤ m`. Their prime-to-`ℓ` parts are still distinct at every prime `ℓ` outside
the exceptional set. This applies to a generator of the units at a type prime `g`. -/
theorem injOn_typePrime_zpow_two_mul {G : Type*} [CommGroup G] {g m r : ℕ} {ω : G}
    (hω : orderOf ω = g - 1) (hr : 0 < r)
    (hsize : 4 * (m : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) < (g : ℝ) - 1) :
    (Icc (-(m : ℤ)) m).InjOn (fun j ↦ ω ^ (2 * j)) ∧
      ∀ ℓ ∉ typePrimeExceptions r g,
        (Icc (-(m : ℤ)) m).InjOn (fun j ↦ pFreePart ℓ (ω ^ (2 * j))) := by
  have hg : 1 < g := Nat.one_lt_cast.mp (sub_pos.mp
    ((by positivity : 0 ≤ 4 * (m : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)).trans_lt hsize))
  have hfin : IsOfFinOrder ω := orderOf_pos_iff.mp (by omega)
  have hsep (ℓ : ℕ) (hℓ : (ordProj[ℓ] (g - 1) : ℝ) ≤ (g : ℝ) ^ (1 / 4 : ℝ)) :
      (Icc (-(m : ℤ)) m).InjOn (fun j ↦ pFreePart ℓ (ω ^ (2 * j))) := by
    let u := pFreePart ℓ ω
    let n := ordProj[ℓ] (g - 1)
    have hmul : 4 * m * n < g - 1 := by
      have hh := (mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ 4 * (m : ℝ))).trans_lt hsize
      have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
      rw [← hcast] at hh
      exact_mod_cast hh
    have hu : orderOf u = ordCompl[ℓ] (g - 1) := by rw [orderOf_pFreePart, hω]
    have horder : g - 1 ≤ 2 * n * orderOf (u ^ (2 : ℕ)) := calc
      _ = n * orderOf u := hu ▸ (Nat.ordProj_mul_ordCompl_eq_self (g - 1) ℓ).symm
      _ = n * (orderOf (u ^ (2 : ℕ)) * (orderOf u).gcd 2) := by
        rw [orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ ≤ n * (orderOf (u ^ (2 : ℕ)) * 2) := by gcongr; exact Nat.gcd_le_right _ (by decide)
      _ = _ := by ring
    have hwidth : 2 * m < orderOf (u ^ (2 : ℕ)) := by
      by_contra! h
      refine hmul.not_ge (horder.trans ?_)
      calc
        _ ≤ 2 * n * (2 * m) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    have hwidth' : (m : ℤ) - -(m : ℤ) < (orderOf (u ^ (2 : ℕ)) : ℤ) := by
      rw [sub_neg_eq_add, ← Nat.cast_add]
      exact_mod_cast (by omega : m + m < orderOf (u ^ (2 : ℕ)))
    have hufin : IsOfFinOrder (u ^ (2 : ℕ)) := orderOf_pos_iff.mp (by omega)
    have hinj := (zpow_injOn_Icc_iff hufin (-(m : ℤ)) m).mpr hwidth'
    have he (j : ℤ) : pFreePart ℓ (ω ^ j) = u ^ j :=
      (map_pFreePart (p := ℓ) (zpowGroupHom j) hfin).symm
    have hs (j : ℤ) : pFreePart ℓ (ω ^ (2 * j)) = (u ^ (2 : ℕ)) ^ j := by
      rw [he, zpow_mul]
      norm_num
    simpa only [hs] using hinj
  refine ⟨?_, fun ℓ hℓ ↦ hsep ℓ (ordProj_sub_one_le_rpow_of_notMem_typePrimeExceptions
    (by omega) hr hℓ)⟩
  -- The same order estimate gives ordinary separation: the `1`-free part is the identity.
  simpa only [pFreePart_of_not_prime Nat.not_prime_one] using hsep 1 (by
    simp only [one_pow, Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hg.le) (by norm_num))

/-- The integer size condition `16 * m ^ 2 < g` suffices for tame separation. In particular
it follows from `16 * (r + t) ^ 2 < g` when the chain has at most `r + t` steps. -/
theorem injOn_typePrime_zpow_two_mul_of_sq_lt {G : Type*} [CommGroup G] {g m r : ℕ} {ω : G}
    (hω : orderOf ω = g - 1) (hr : 0 < r) (hsize : 16 * m ^ 2 < g) :
    (Icc (-(m : ℤ)) m).InjOn (fun j ↦ ω ^ (2 * j)) ∧
      ∀ ℓ ∉ typePrimeExceptions r g,
        (Icc (-(m : ℤ)) m).InjOn (fun j ↦ pFreePart ℓ (ω ^ (2 * j))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  apply injOn_typePrime_zpow_two_mul hω hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsize' : 16 * (m : ℝ) ^ 2 + 1 ≤ g := by
    exact_mod_cast Nat.succ_le_of_lt hsize
  have hg : (16 : ℝ) < g := by nlinarith
  have hfour : ((g : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = g := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g)]
    norm_num
  have hsq : ((g : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) < (g : ℝ) - 1 := by
    apply (sq_lt_sq₀ (by positivity) (by linarith)).mp
    rw [← pow_mul, hfour]
    nlinarith [sq_nonneg ((g : ℝ) - 2)]
  apply (sq_lt_sq₀ (by positivity) (by linarith)).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : (4 * (m : ℝ)) ^ 2 ≤ (g : ℝ) - 1)
    (by positivity)).trans_lt (by
      rw [pow_two ((g : ℝ) - 1)]
      exact mul_lt_mul_of_pos_left hsq (by linarith))

end TauCeti
