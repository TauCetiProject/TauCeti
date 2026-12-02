/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Root-indexed multiplicative characters for Green's cuspidal functions

Given a multiplicative character `T : MulChar K ℂ` and a positive root order `n : ℕ`, every `n`-th
root of unity `x ∈ K` maps under `T` to an `n`-th root of unity in `ℂ`, hence to a power
`exp (2πi / n) ^ e`. Defining `T.thetaChar n x := T ^ e` produces a symmetric pairing on `n`-th
roots of unity used to parameterize Green's cuspidal functions `τ_P` on `GL_n(k)` by irreducible
polynomials `P` (with `n = Q - 1`).

* `MulChar.thetaExponent`: the unique natural number `j < n` with
  `T x = exp (2πi / n) ^ j` (when `x ^ n = 1`).
* `MulChar.thetaExponent_lt`: `T.thetaExponent n x < n` for `n ≠ 0` and `x ^ n = 1`.
* `MulChar.apply_eq_exp_pow_thetaExponent`: `T x = exp (2πi / n) ^ T.thetaExponent n x`
  for `n ≠ 0` and `x ^ n = 1`.
* `MulChar.thetaExponent_eq_iff`: uniqueness characterization `T.thetaExponent n x = j ↔
  T x = exp (2πi / n) ^ j` for `x ^ n = 1` and `j < n`.
* `MulChar.thetaExponent_one`, `MulChar.thetaChar_one`: values at the identity root `x = 1`.
* `MulChar.thetaChar`: the multiplicative character `T ^ T.thetaExponent n x`.
* `MulChar.thetaChar_def`: defining equation `T.thetaChar n x = T ^ T.thetaExponent n x`.
* `MulChar.thetaChar_apply_pow`: symmetry `T.thetaChar n x (z ^ m) = (T ^ a) x`.
* `MulChar.thetaChar_comm`: root-pairing symmetry `T.thetaChar n x z = T.thetaChar n z x`.
* `MulChar.thetaChar_mul`: multiplicativity in the indexing root `x`.
* `MulChar.thetaChar_eq_apply_norm_pow`: base-change formula relating `Q - 1` and `Q ^ r - 1`
  via the norm exponent `∑ i ∈ Finset.range r, Q ^ i`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.thetaExponent`,
  `New.apply_eq_exp_pow_thetaExponent`, `New.thetaChar`, `New.thetaChar_apply_pow`,
  `New.thetaChar_mul`, `New.thetaChar_eq_apply_norm_pow`).
-/

public section

open Complex Finset

namespace MulChar

variable {K : Type*} [CommMonoid K] (T : MulChar K ℂ) {n m Q : ℕ} {x y z : K}

/-- The canonical natural number `j < n` with `T x = exp (2πi / n) ^ j`
(arbitrary if none exists). -/
noncomputable def thetaExponent (n : ℕ) (x : K) : ℕ :=
  Classical.epsilon fun j : ℕ ↦ j < n ∧ T x = exp (2 * Real.pi * I / (n : ℕ)) ^ j

private lemma thetaExponent_spec (hn : n ≠ 0) (hx : x ^ n = 1) :
    T.thetaExponent n x < n ∧
      T x = exp (2 * Real.pi * I / (n : ℕ)) ^ T.thetaExponent n x := by
  have : NeZero n := ⟨hn⟩
  have h_root : T x ^ n = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨j, hj_lt, hj⟩ :=
    (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h_root
  exact Classical.epsilon_spec (p := fun j : ℕ ↦ j < n ∧ T x = _ ^ j) ⟨j, hj_lt, hj.symm⟩

/-- If `n ≠ 0` and `x ^ n = 1`, then `T.thetaExponent n x < n`. -/
theorem thetaExponent_lt (hn : n ≠ 0) (hx : x ^ n = 1) :
    T.thetaExponent n x < n :=
  (T.thetaExponent_spec hn hx).1

/-- If `n ≠ 0` and `x ^ n = 1`, then `T x = exp (2πi / n) ^ T.thetaExponent n x`. -/
theorem apply_eq_exp_pow_thetaExponent (hn : n ≠ 0) (hx : x ^ n = 1) :
    T x = exp (2 * Real.pi * I / (n : ℕ)) ^ T.thetaExponent n x :=
  (T.thetaExponent_spec hn hx).2

/-- Uniqueness characterization of `MulChar.thetaExponent`: for `x ^ n = 1` and
`j < n`, `T.thetaExponent n x = j` iff `T x = exp (2πi / n) ^ j`. -/
theorem thetaExponent_eq_iff (hx : x ^ n = 1) {j : ℕ} (hj : j < n) :
    T.thetaExponent n x = j ↔ T x = exp (2 * Real.pi * I / (n : ℕ)) ^ j := by
  have hn : n ≠ 0 := by omega
  refine ⟨by rintro rfl; exact T.apply_eq_exp_pow_thetaExponent hn hx, fun h ↦ ?_⟩
  exact (Complex.isPrimitiveRoot_exp n hn).injOn_pow
    (mem_coe.mpr (mem_range.mpr (T.thetaExponent_lt hn hx)))
    (mem_coe.mpr (mem_range.mpr hj))
    ((T.apply_eq_exp_pow_thetaExponent hn hx).symm.trans h)

/-- At the identity `1`, the canonical exponent is `0`. -/
@[simp]
theorem thetaExponent_one (hn : n ≠ 0) : T.thetaExponent n 1 = 0 :=
  (T.thetaExponent_eq_iff (one_pow _) (Nat.pos_of_ne_zero hn)).mpr (by simp)

/-- The multiplicative character `θ_x = T ^ (T.thetaExponent n x)`. -/
noncomputable def thetaChar (n : ℕ) (x : K) : MulChar K ℂ :=
  T ^ T.thetaExponent n x

/-- Defining equation for `MulChar.thetaChar`. -/
theorem thetaChar_def (n : ℕ) (x : K) :
    T.thetaChar n x = T ^ T.thetaExponent n x := (rfl)

/-- At the identity root `1`, `T.thetaChar n 1` is the trivial multiplicative character `1`. -/
@[simp]
theorem thetaChar_one (hn : n ≠ 0) : T.thetaChar n 1 = 1 := by
  rw [thetaChar_def, T.thetaExponent_one hn, pow_zero]

/-- Core symmetry for `MulChar.thetaChar`: if `x ^ n = 1`, `N = n * m ≠ 0`, and
`T z = exp (2πi / N) ^ a`, then `T.thetaChar n x (z ^ m) = (T ^ a) x`. -/
theorem thetaChar_apply_pow (hx : x ^ n = 1) {a N : ℕ} (hN : N ≠ 0)
    (hN_eq : N = n * m) (hTz : T z = exp (2 * Real.pi * I / N) ^ a) :
    T.thetaChar n x (z ^ m) = (T ^ a) x := by
  have hn : n ≠ 0 := left_ne_zero_of_mul (hN_eq.symm.trans_ne hN)
  obtain ⟨x, rfl⟩ : IsUnit x := IsUnit.of_pow_eq_one hx hn
  obtain ⟨z, rfl⟩ : IsUnit z :=
    T.apply_ne_zero_iff.mp (hTz.trans_ne (pow_ne_zero a (exp_ne_zero _)))
  have hTx := T.apply_eq_exp_pow_thetaExponent hn hx
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hN_eq.symm.trans_ne hN))
  rw [thetaChar_def, map_pow, MulChar.pow_apply_coe, MulChar.pow_apply_coe, hTz, hTx, hN_eq]
  have h_exp :
      (m : ℂ) * ((T.thetaExponent n (x : K) : ℂ) *
          (a * (2 * Real.pi * I / ((n : ℕ) * m)))) =
        a * ((T.thetaExponent n (x : K) : ℂ) * (2 * Real.pi * I / (n : ℕ))) := by
    field_simp
  simp only [← exp_nsmul, nsmul_eq_mul, Nat.cast_mul, h_exp]

/-- Symmetry of the root pairing `MulChar.thetaChar`: for `n ≠ 0` and `n`-th roots of unity
`x, z ∈ K`, `T.thetaChar n x z = T.thetaChar n z x`. -/
theorem thetaChar_comm (hn : n ≠ 0) (hx : x ^ n = 1) (hz : z ^ n = 1) :
    T.thetaChar n x z = T.thetaChar n z x := by
  have hTz := T.apply_eq_exp_pow_thetaExponent hn hz
  simpa [thetaChar_def] using
    T.thetaChar_apply_pow hx hn (mul_one _).symm hTz

/-- Multiplicativity of `MulChar.thetaChar` in the indexing root: for `n ≠ 0` and `n`-th
roots of unity `x, y, z ∈ K`,
`T.thetaChar n (x * y) z = T.thetaChar n x z * T.thetaChar n y z`. -/
@[simp]
theorem thetaChar_mul (hn : n ≠ 0) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hz : z ^ n = 1) :
    T.thetaChar n (x * y) z = T.thetaChar n x z * T.thetaChar n y z := by
  rw [T.thetaChar_comm hn hx hz, T.thetaChar_comm hn hy hz,
    T.thetaChar_comm hn (by rw [mul_pow, hx, hy, one_mul]) hz, map_mul]

/-- Base-change formula for `MulChar.thetaChar`: if `2 ≤ Q`, `r ≠ 0`, `x ^ (Q - 1) = 1`, and
`z ^ (Q ^ r - 1) = 1`, then
`T.thetaChar (Q ^ r - 1) (x ^ a) z =
  T.thetaChar (Q - 1) x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a`. -/
theorem thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) {r : ℕ} (hr : r ≠ 0) (a : ℕ)
    (hx : x ^ (Q - 1) = 1) (hz : z ^ (Q ^ r - 1) = 1) :
    T.thetaChar (Q ^ r - 1) (x ^ a) z =
      T.thetaChar (Q - 1) x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by
  have hQr : 2 ≤ Q ^ r := by
    calc 2 ≤ Q := hQ
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ r := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.mpr hr)
  have hQr_sub : Q ^ r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hQr
  have hTz := T.apply_eq_exp_pow_thetaExponent hQr_sub hz
  have h_geom : Q ^ r - 1 = (Q - 1) * ∑ i ∈ Finset.range r, Q ^ i := by
    rw [mul_comm, geom_sum_mul_of_one_le (by omega)]
  have hxa : (x ^ a) ^ (Q ^ r - 1) = 1 := by
    simp [pow_right_comm x a, h_geom, pow_mul, hx]
  rw [T.thetaChar_comm hQr_sub hxa hz, thetaChar_def,
    T.thetaChar_apply_pow hx hQr_sub h_geom hTz, map_pow]

end MulChar
