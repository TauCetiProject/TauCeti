/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Orders of roots of unity in cyclotomic extensions of number fields

Over `ℚ`, a cyclotomic field of even positive level contains a root of unity exactly when
its order divides the level (`IsPrimitiveRoot.mem_iff_dvd_of_isCyclotomicExtension_even`).
If the order is `np` for a prime `p`, a proper subfield containing a primitive `n`-th root
has no roots of unity of order not dividing `n`.

The degree of a number field containing primitive `m`-th and `n`-th roots of unity is at least
`φ(lcm(m, n))` (`IsPrimitiveRoot.lcm_totient_le_finrank_rat`).

Over a number field `K`, the degree `[K : ℚ]` bounds the new roots of unity in an `n`-th
cyclotomic extension `F / K`: a primitive `m`-th root in `F` forces
`φ(lcm(n, m)) ≤ φ(n) [K : ℚ]` (`IsPrimitiveRoot.totient_lcm_le_totient_mul_finrank`), so
`φ(m) ≤ [K : ℚ]` when `m` and `n` are coprime
(`IsPrimitiveRoot.totient_le_finrank_of_coprime`). For instance, adjoining to a quadratic field
the roots of unity of an order prime to `5` never produces a primitive fifth root, as
`φ(5) = 4 > 2`.

See Washington, *Introduction to Cyclotomic Fields*, Chapter 2.
-/

public section

open Module Polynomial

namespace IsPrimitiveRoot

/-- A number field with a primitive `m`-th and a primitive `n`-th root of unity has degree at least
`φ(lcm(m, n))`. This is `IsPrimitiveRoot.lcm_totient_le_finrank` over `ℚ`, where the cyclotomic
polynomials are irreducible. -/
theorem lcm_totient_le_finrank_rat {E : Type*} [Field E] [NumberField E] {m n : ℕ} {ζ ξ : E}
    (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n) :
    (m.lcm n).totient ≤ finrank ℚ E := by
  rcases Nat.eq_zero_or_pos (m.lcm n) with h | h
  · simp [h]
  · exact hζ.lcm_totient_le_finrank hξ (cyclotomic.irreducible_rat h)

/-- In an even `n`-th cyclotomic extension of `ℚ`, the positive order of a root of unity
divides `n`. -/
theorem dvd_of_isCyclotomicExtension_even {F : Type*} [Field F] [CharZero F]
    {n m : ℕ} [IsCyclotomicExtension {n} ℚ F] {z : F}
    (hz : IsPrimitiveRoot z m) (hm : m ≠ 0) (hn : Even n) : m ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact dvd_zero m
  have : NeZero n := ⟨hn0⟩
  have : NeZero m := ⟨hm⟩
  have : NumberField F := IsCyclotomicExtension.numberField {n} ℚ F
  have h := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hz
  rwa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), ite_eq_left hn] at h

/-- A primitive `n`-th root in an ambient field lies in its rational cyclotomic subfield of
even positive level `m` exactly when `n ∣ m`. -/
theorem mem_iff_dvd_of_isCyclotomicExtension_even {L : Type*} [Field L] [CharZero L]
    {ζ : L} {n m : ℕ} [NeZero n] [NeZero m] (hζ : IsPrimitiveRoot ζ n)
    (F : IntermediateField ℚ L) [IsCyclotomicExtension {m} ℚ F] (hm : Even m) :
    ζ ∈ F ↔ n ∣ m := by
  constructor
  · intro hz
    have h : IsPrimitiveRoot (⟨ζ, hz⟩ : F) n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    exact h.dvd_of_isCyclotomicExtension_even (NeZero.ne n) hm
  · intro hnm
    have hζm : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd _).mpr hnm
    exact IsCyclotomicExtension.mem_of_pow_eq_one {m} F.toSubalgebra (Set.mem_singleton m)
      (NeZero.ne m) hζm

/-- Let `p` be prime with `np` even. If a field embeds in the `np`-th rational cyclotomic
extension but has degree less than `φ(np)`, then every root of unity in it has order dividing `n`,
provided it contains a primitive `n`-th root. -/
theorem dvd_of_finrank_lt_totient_mul_prime {E F : Type*} [Field E] [CharZero E] [Field F]
    [CharZero F] {n p m : ℕ} [IsCyclotomicExtension {n * p} ℚ F]
    {z ζ : E} (hz : IsPrimitiveRoot z m) (hm : m ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (f : E →ₐ[ℚ] F) (heven : Even (n * p)) (hp : p.Prime)
    (hdeg : finrank ℚ E < (n * p).totient) : m ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact dvd_zero m
  have : NumberField F := IsCyclotomicExtension.numberField {n * p} ℚ F
  have : FiniteDimensional ℚ E := FiniteDimensional.of_injective f.toLinearMap f.injective
  have hdiv : m ∣ n * p :=
    (hz.map_of_injective f.injective).dvd_of_isCyclotomicExtension_even hm heven
  -- The only divisors of `np` that are multiples of `n` are `n` and `np`.
  obtain ⟨k, hk⟩ := dvd_lcm_left n m
  have hkdiv : k ∣ p := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hn0)
    rw [← hk]
    exact Nat.lcm_dvd (dvd_mul_right n p) hdiv
  rcases (Nat.dvd_prime hp).mp hkdiv with rfl | rfl
  · exact (dvd_lcm_right n m).trans (by simp [hk])
  · have : NumberField E := ⟨⟩
    exact False.elim (hdeg.not_ge (hk ▸ hζ.lcm_totient_le_finrank_rat hz))

/-- Let `F / K` be an `n`-th cyclotomic extension of a number field. If `F` contains a primitive
`m`-th root of unity, then `φ(lcm(n, m)) ≤ φ(n) [K : ℚ]`. -/
theorem totient_lcm_le_totient_mul_finrank {K F : Type*} [Field K] [NumberField K] [Field F]
    [Algebra K F] {n m : ℕ} [IsCyclotomicExtension {n} K F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) : (n.lcm m).totient ≤ n.totient * finrank ℚ K := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : FiniteDimensional K F := IsCyclotomicExtension.finiteDimensional {n} K F
  have : FiniteDimensional ℚ F := FiniteDimensional.trans ℚ K F
  have : NumberField F := ⟨⟩
  -- `F` contains a primitive `lcm(n, m)`-th root of unity, and `[F : K] ≤ φ(n)`.
  calc (n.lcm m).totient ≤ finrank ℚ F :=
        (IsCyclotomicExtension.zeta_spec n K F).lcm_totient_le_finrank_rat hζ
    _ = finrank ℚ K * finrank K F := (finrank_mul_finrank ℚ K F).symm
    _ ≤ finrank ℚ K * n.totient :=
        Nat.mul_le_mul_left _ (IsCyclotomicExtension.finrank_le_totient K F)
    _ = n.totient * finrank ℚ K := mul_comm _ _

/-- Let `F / K` be an `n`-th cyclotomic extension of a number field. If `F` contains a primitive
`m`-th root of unity with `m` prime to `n`, then `φ(m) ≤ [K : ℚ]`. In particular `F` contains no
primitive `m`-th root of unity once `[K : ℚ] < φ(m)`. -/
theorem totient_le_finrank_of_coprime {K F : Type*} [Field K] [NumberField K] [Field F]
    [Algebra K F] {n m : ℕ} [IsCyclotomicExtension {n} K F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (hmn : m.Coprime n) : m.totient ≤ finrank ℚ K := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp hmn, Nat.totient_one]
    exact finrank_pos
  have h := hζ.totient_lcm_le_totient_mul_finrank (K := K) (n := n)
  rw [hmn.symm.lcm_eq_mul, Nat.totient_mul hmn.symm] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))

end IsPrimitiveRoot
