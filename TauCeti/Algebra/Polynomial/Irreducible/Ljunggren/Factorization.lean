/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Irreducible.Ljunggren.Basic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Polynomial.Primitive
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.Ring.Int.Units

/-!
# Ljunggren's exceptional factorization

Let `m < n` with `n ≠ 2m`, let `ε, ε'` be units of `ℤ`, and write `d = gcd(n, m)`,
`n₁ = n / d`, `m₁ = m / d` and `c = ε^(m₁) ε'^(n₁)`. If the trinomial `f = Xⁿ + ε Xᵐ + ε'` is
exceptional in the sense of `TauCeti.IsLjunggrenExceptional`, then
`f = (X^(2d) + c X^d + 1) g` with `g` irreducible in `ℤ[X]`. Together with Ljunggren's
theorem `TauCeti.irreducible_X_pow_add_C_mul_X_pow_add_C` this gives the irreducibility of
`Xⁿ + X + 1` in `ℤ[X]` exactly when `n = 2` or `n ≢ 2 (mod 3)`.

The proof follows Ljunggren. The quadratic factor `q = X^(2d) + c X^d + 1` divides `f`, because
a root `ρ` of `T² + c T + 1` satisfies `ρ³ = c`, and the exceptional sign pattern makes
`ρ^(n₁) + ε ρ^(m₁) + ε'` vanish. Conversely every common complex root of `f` and its mirror `f*`
is a root of `q`, and it is a simple root of `f`. Hence the cofactor `g` and its mirror have no
common complex root. Since `q` is its own mirror, a polynomial `k` with `k k* = g g*` gives
`(q k)(q k)* = f f*`, and for the unit trinomial `f` this forces `q k = ±f` or `q k = ±f*`,
so `k = ±g` or `k = ±g*`. Mathlib's `Polynomial.irreducible_of_mirror` then shows that `g` is
irreducible.

## Main results

* `TauCeti.IsLjunggrenExceptional.pos`: for `m < n`, an exceptional trinomial has `0 < m`.
* For exceptional `f` with `0 < m`, `TauCeti.IsLjunggrenExceptional.pow_eq_and_pow_eq` gives
  `c^(n₁) = ε'` and `c^(m₁) = ε ε'`. Every root of `q` in any ring is a root of `f`
  (`TauCeti.IsLjunggrenExceptional.aeval_eq_zero`), and `q ∣ f`
  (`TauCeti.IsLjunggrenExceptional.dvd`).
* `TauCeti.sq_add_mul_add_one_eq_zero_of_aeval_eq_zero_of_aeval_mirror_eq_zero`: for exceptional
  `f` with `m < n`, every common root of `f` and `f*` in a commutative ring is a root of `q`.
* `TauCeti.not_sq_dvd_of_aeval_eq_zero_of_aeval_mirror_eq_zero`: for `0 < m < n`, any common
  root of `f` and `f*` in a characteristic-zero commutative ring is simple in `f`.
* `TauCeti.IsLjunggrenExceptional.isRelPrime_mirror`: for exceptional `f` with `m < n`, the
  cofactor of `q` is relatively prime to its mirror.
* `TauCeti.IsLjunggrenExceptional.exists_eq_mul`: **Ljunggren's exceptional factorization**.
* `TauCeti.irreducible_X_pow_add_C_mul_X_pow_add_C_iff`: for `0 < m < n` and `n ≠ 2m`,
  `f` is irreducible exactly when it is not exceptional.
* `TauCeti.irreducible_X_pow_add_X_add_one_iff`: `Xⁿ + X + 1` is irreducible in `ℤ[X]` exactly
  when `n = 2` or `n ≢ 2 (mod 3)`.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorems 2.3.4 and 2.3.5, p. 63.
* The statements follow B. Braams, `lean-POLY`, `POLY/Irreducibility/Trinomial.lean`
  (<https://github.com/bjbraams/lean-POLY>); the proofs here are written anew.
-/

public section

open Polynomial

namespace TauCeti

variable {n m : ℕ} {ε ε' : ℤˣ}

/-- For `m < n`, an exceptional trinomial `Xⁿ + ε Xᵐ + ε'` has `0 < m`. -/
theorem IsLjunggrenExceptional.pos (hmn : m < n) (h : IsLjunggrenExceptional n m ε ε') :
    0 < m := by
  refine Nat.pos_of_ne_zero fun hm ↦ ?_
  have h3 := (isLjunggrenExceptional_iff.1 h).1
  rw [hm, Nat.gcd_zero_right, Nat.div_self (by omega), Nat.zero_div] at h3
  norm_num at h3

/-- The sign `c = ε^(m₁) ε'^(n₁)` of Ljunggren's quadratic factor, with `d = gcd(n, m)`,
`n₁ = n / d` and `m₁ = m / d`, satisfies `c^(n₁) = ε'` and `c^(m₁) = ε ε'` in the exceptional
case for `0 < m`. -/
theorem IsLjunggrenExceptional.pow_eq_and_pow_eq (hm : 0 < m)
    (h : IsLjunggrenExceptional n m ε ε') :
    (ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m)) ^ (n / n.gcd m) = ε' ∧
      (ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m)) ^ (m / n.gcd m) = ε * ε' := by
  have hd := Nat.gcd_pos_of_pos_right n hm
  obtain ⟨-, h⟩ := (isLjunggrenExceptional_iff_three_dvd_and_pow_eq hd).1 h
  have hc := Nat.coprime_div_gcd_div_gcd hd
  generalize n / n.gcd m = a, m / n.gcd m = b at hc h ⊢
  -- only the parities of `a` and `b` matter, and they are not both even
  have hab : ¬(a % 2 = 0 ∧ b % 2 = 0) := fun ⟨ha, hb⟩ ↦ Nat.not_coprime_of_dvd_of_dvd one_lt_two
    (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb) hc
  simp only [mul_pow, ← pow_mul] at h ⊢
  rw [Int.units_pow_eq_pow_mod_two ε' b, Int.units_pow_eq_pow_mod_two ε a,
    Int.units_pow_eq_pow_mod_two ε' a] at h
  rw [Int.units_pow_eq_pow_mod_two ε (b * a), Int.units_pow_eq_pow_mod_two ε' (a * a),
    Int.units_pow_eq_pow_mod_two ε (b * b), Int.units_pow_eq_pow_mod_two ε' (a * b),
    Nat.mul_mod b a, Nat.mul_mod a a, Nat.mul_mod b b, Nat.mul_mod a b]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp only [ha, hb] at h hab ⊢ <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp_all

/-- In any ring, a root `z` of `X^(2d) + c X^d + 1`, `c = ε^(m₁) ε'^(n₁)`, is a root of the
exceptional trinomial `Xⁿ + ε Xᵐ + ε'` for `0 < m`. -/
theorem IsLjunggrenExceptional.aeval_eq_zero {R : Type*} [Ring R] (hm : 0 < m)
    (h : IsLjunggrenExceptional n m ε ε') {z : R}
    (hz : (z ^ n.gcd m) ^ 2 + (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ) : R) *
      z ^ n.gcd m + 1 = 0) :
    aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0 := by
  -- the computation takes place in the commutative subalgebra `S` generated by `z`
  let S := Algebra.adjoin ℤ {z}
  let x : S := ⟨z, Algebra.self_mem_adjoin_singleton ℤ z⟩
  suffices aeval x (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0 by
    simpa [x] using congrArg Subtype.val this
  replace hz : (x ^ n.gcd m) ^ 2 + (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ) : S) *
      x ^ n.gcd m + 1 = 0 := Subtype.ext (by simpa [x] using hz)
  open scoped IsMulCommutative in
  obtain ⟨hcn, hcm⟩ := h.pow_eq_and_pow_eq hm
  have hd := Nat.gcd_pos_of_pos_right n hm
  have hc := Nat.coprime_div_gcd_div_gcd hd
  have h3 := ((isLjunggrenExceptional_iff_three_dvd_and_pow_eq hd).1 h).1
  simp only [map_add, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
  have hna := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have hmb := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
  generalize n.gcd m = d at hna hmb hz hcn hcm hc h3
  rw [hna, hmb, pow_mul, pow_mul]
  generalize x ^ d = ρ at hz ⊢
  generalize n / d = a, m / d = b at hcn hcm h3 hc hz ⊢
  generalize ε ^ b * ε' ^ a = c at hcn hcm hz
  obtain ⟨t, ht⟩ := h3
  have hc2 := Int.cast_units_sq (R := S) c
  have he := Int.cast_units_sq (R := S) ε
  have he' := Int.cast_units_sq (R := S) ε'
  have hcn' : ((ε' : ℤ) : S) = ((c : ℤ) : S) ^ a := by
    rw [← hcn, Units.val_pow_eq_pow_val, Int.cast_pow]
  have hcm' : ((ε : ℤ) : S) * ((ε' : ℤ) : S) = ((c : ℤ) : S) ^ b := by
    rw [← Int.cast_mul, ← Units.val_mul, ← hcm, Units.val_pow_eq_pow_val, Int.cast_pow]
  have hρ3 := pow_three_eq_of_sq_add_mul_add_one_eq_zero hz hc2
  -- `ρ^a ρ^b = c^t = c^(3t) = c^(a+b) = ε`
  have hAB : ρ ^ a * ρ ^ b = (ε : ℤ) := by
    have h3t : ((c : ℤ) : S) ^ t = ((c : ℤ) : S) ^ (a + b) := by
      have hsq : (((c : ℤ) : S) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc2, one_pow]
      rw [ht, pow_mul', pow_succ, hsq, one_mul]
    rw [← pow_add, ht, pow_mul, hρ3, h3t, pow_add, ← hcn', ← hcm']
    linear_combination ((ε : ℤ) : S) * he'
  -- `A = ρ^a` is a root of `T² + ε' T + 1`
  have hA : (ρ ^ a) ^ 2 + ((ε' : ℤ) : S) * ρ ^ a + 1 = 0 := by
    rw [hcn', pow_sq_add_pow_mul_pow_eq_of_pow_three_eq hρ3 hc2 (a := a) ?_]
    · exact hz
    intro h3a
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h3a
      ((Nat.dvd_add_right h3a).1 ⟨t, ht⟩) hc
  -- `A (A + ε ρ^b + ε') = A² + ε' A + 1 = 0`, and `A⁶ = 1`
  have hA6 : (ρ ^ a) ^ 6 = 1 := by
    rw [← pow_mul, show a * 6 = 3 * (2 * a) by ring, pow_mul, hρ3, pow_mul, hc2, one_pow]
  have hmul : ρ ^ a * (ρ ^ a + ((ε : ℤ) : S) * ρ ^ b + ((ε' : ℤ) : S)) = 0 := by
    linear_combination hA + ((ε : ℤ) : S) * hAB + he
  linear_combination (ρ ^ a) ^ 5 * hmul -
    (ρ ^ a + ((ε : ℤ) : S) * ρ ^ b + ((ε' : ℤ) : S)) * hA6

/-- **Divisibility in the exceptional case**: `X^(2d) + c X^d + 1`, with `d = gcd(n, m)` and
`c = ε^(m₁) ε'^(n₁)`, divides the exceptional trinomial `Xⁿ + ε Xᵐ + ε'` for `0 < m`. -/
theorem IsLjunggrenExceptional.dvd (hm : 0 < m) (h : IsLjunggrenExceptional n m ε ε') :
    (X ^ (2 * n.gcd m) + C (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) *
      X ^ n.gcd m + 1 : ℤ[X]) ∣ X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) := by
  set q : ℤ[X] := X ^ (2 * n.gcd m) + C (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) *
    X ^ n.gcd m + 1 with hq
  -- the class of `X` in `ℤ[X] ⧸ (q)` is a root of `q`, hence of the trinomial
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  refine h.aeval_eq_zero hm ?_
  have h0 : aeval (AdjoinRoot.root q) q = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa only [hq, map_add, map_mul, map_pow, aeval_X, map_one, pow_mul', eq_intCast,
    map_intCast] using h0

variable {R : Type*} [CommRing R]

/-- **The common roots lie on the quadratic factor**: in a commutative ring, a common root
`z` of an exceptional trinomial `Xⁿ + ε Xᵐ + ε'` and its mirror satisfies `(z^d)² + c z^d + 1 = 0`,
with `d = gcd(n, m)` and `c = ε^(m₁) ε'^(n₁)`. -/
theorem sq_add_mul_add_one_eq_zero_of_aeval_eq_zero_of_aeval_mirror_eq_zero
    (hmn : m < n) (h : IsLjunggrenExceptional n m ε ε') {z : R}
    (hz : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0)
    (hz' : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0) :
    (z ^ n.gcd m) ^ 2 + (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ) : R) *
      z ^ n.gcd m + 1 = 0 := by
  have hm := h.pos hmn
  obtain ⟨hcn, hcm⟩ := h.pow_eq_and_pow_eq hm
  obtain ⟨-, hquad⟩ := mul_eq_and_quadratic_of_aeval_eq_zero_of_aeval_mirror_eq_zero hm hmn hz hz'
  obtain ⟨hn3, hm3⟩ := cube_eq_and_cube_eq_of_aeval_eq_zero_of_aeval_mirror_eq_zero hm hmn hz hz'
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hm)
  have ha : ¬ 3 ∣ n / n.gcd m := by
    intro h3
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h3
      ((Nat.dvd_add_right h3).1 (isLjunggrenExceptional_iff.1 h).1) hc
  have hna := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have hmb := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
  generalize n.gcd m = d at ha hna hmb hcn hcm hc ⊢
  rw [hna, pow_mul] at hquad hn3
  rw [hmb, pow_mul] at hm3
  generalize z ^ d = w at hquad hn3 hm3 ⊢
  generalize n / d = a, m / d = b at ha hcn hcm hc hquad hn3 hm3 ⊢
  generalize ε ^ b * ε' ^ a = c at hcn hcm ⊢
  have hc2 := Int.cast_units_sq (R := R) c
  have he := Int.cast_units_sq (R := R) ε
  have he' := Int.cast_units_sq (R := R) ε'
  have hcast (u : ℤˣ) (k : ℕ) : (((u ^ k : ℤˣ) : ℤ) : R) = ((u : ℤ) : R) ^ k := by
    simp only [Units.val_pow_eq_pow_val, Int.cast_pow]
  have hcn' := hcast c a
  have hcm' := hcast c b
  rw [hcn] at hcn'
  rw [hcm] at hcm'
  rw [Units.val_mul, Int.cast_mul] at hm3 hcm'
  symm at hcn' hcm'
  -- `y = w³ c` satisfies `y^a = y^b = 1`, so `y = 1` and `w³ = c`
  have hya : (w ^ 3 * (c : ℤ)) ^ a = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul, hn3, hcn', ← sq, he']
  have hyb : (w ^ 3 * (c : ℤ)) ^ b = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul, hm3, hcm']
    linear_combination ((ε' : ℤ) : R) ^ 2 * he + he'
  have hy := pow_gcd_eq_one.2 ⟨hya, hyb⟩
  rw [Nat.Coprime.gcd_eq_one hc, pow_one] at hy
  have hw3 : w ^ 3 = (c : ℤ) := by linear_combination ((c : ℤ) : R) * hy - w ^ 3 * hc2
  rwa [← hcn', pow_sq_add_pow_mul_pow_eq_of_pow_three_eq hw3 hc2 ha] at hquad

/-- For `0 < m < n`, a common root of `Xⁿ + ε Xᵐ + ε'` and its mirror in a characteristic-zero
commutative ring is a simple root of the trinomial. -/
theorem not_sq_dvd_of_aeval_eq_zero_of_aeval_mirror_eq_zero [CharZero R]
    (hm : 0 < m) (hmn : m < n) {z : R}
    (hz : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0)
    (hz' : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0) :
    ¬(X - C z) ^ 2 ∣ (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).map (algebraMap ℤ R) := by
  intro hdvd
  obtain ⟨hprod, -⟩ := mul_eq_and_quadratic_of_aeval_eq_zero_of_aeval_mirror_eq_zero hm hmn hz hz'
  obtain ⟨-, hm3⟩ := cube_eq_and_cube_eq_of_aeval_eq_zero_of_aeval_mirror_eq_zero hm hmn hz hz'
  have hmon : (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).Monic := by
    rw [X_pow_add_C_mul_X_pow_add_C_eq_trinomial]
    exact trinomial_monic hm hmn
  have hf0 := (hmon.map (algebraMap ℤ R)).ne_zero
  -- the derivative vanishes at `z`: `n z^(n-1) + ε m z^(m-1) = 0`
  obtain ⟨-, hder⟩ := (one_lt_rootMultiplicity_iff_isRoot hf0).1
    ((le_rootMultiplicity_iff hf0).2 hdvd)
  rw [derivative_map, IsRoot, eval_map_algebraMap] at hder
  simp only [derivative_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C, add_zero]
    at hder
  simp only [map_add, map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast] at hder
  -- hence `m (z^m)² = -n`, while `(z^m)⁶ = 1`
  have hn1 := mul_pow_sub_one (by omega : n ≠ 0) z
  have hm1 := mul_pow_sub_one hm.ne' z
  have he := Int.cast_units_sq (R := R) ε
  have key : (m : R) * (z ^ m) ^ 2 = -n := by
    linear_combination ((ε : ℤ) : R) * z * z ^ m * hder - ((ε : ℤ) : R) * n * z ^ m * hn1 -
      ((ε : ℤ) : R) ^ 2 * m * z ^ m * hm1 - ((ε : ℤ) : R) * n * hprod -
      (m * (z ^ m) ^ 2 + n) * he
  have hc := congrArg (fun x : R ↦ x ^ 3) key
  simp only [mul_pow, pow_right_comm (z ^ m) 2 3, hm3, Int.cast_units_sq, mul_one,
    Odd.neg_pow (by decide : Odd 3)] at hc
  have hzero : (m : R) ^ 3 + (n : R) ^ 3 = 0 := eq_neg_iff_add_eq_zero.mp hc
  have : m ^ 3 + n ^ 3 = 0 := by exact_mod_cast hzero
  exact (by positivity : 0 < m ^ 3 + n ^ 3).ne' this

/-- The cofactor `g` of `X^(2d) + c X^d + 1` in an exceptional trinomial `Xⁿ + ε Xᵐ + ε'`,
`m < n`, is relatively prime to its mirror. -/
theorem IsLjunggrenExceptional.isRelPrime_mirror (hmn : m < n)
    (h : IsLjunggrenExceptional n m ε ε') {g : ℤ[X]}
    (hfg : (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) =
      (X ^ (2 * n.gcd m) + C (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) *
        X ^ n.gcd m + 1) * g) :
    IsRelPrime g g.mirror := by
  have hm := h.pos hmn
  set f : ℤ[X] := X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) with hf
  set q : ℤ[X] := X ^ (2 * n.gcd m) + C (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) *
    X ^ n.gcd m + 1 with hq
  have hd := Nat.gcd_pos_of_pos_right n hm
  have hgmon : g.Monic := by
    refine Monic.of_mul_monic_left (p := q) ?_ (hfg ▸ ?_)
    · rw [hq, ← C_1, X_pow_add_C_mul_X_pow_add_C_eq_trinomial]
      exact trinomial_monic hd (by omega)
    · rw [hf, X_pow_add_C_mul_X_pow_add_C_eq_trinomial]
      exact trinomial_monic hm hmn
  refine hgmon.isPrimitive.isRelPrime_of_isCoprime_map (algebraMap ℤ ℂ)
    (by simp [hgmon.leadingCoeff])
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z ↦ ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  by_contra! hz
  -- A common root of `g` and `g*` would lie on `q`, hence be a double root of `f`.
  have hzf : aeval z f = 0 := by rw [hfg, map_mul, hz.1, mul_zero]
  have hzf' : aeval z f.mirror = 0 := by
    rw [hfg, mirror_mul_of_domain, map_mul, hz.2, mul_zero]
  have hzq : aeval z q = 0 := by
    have := sq_add_mul_add_one_eq_zero_of_aeval_eq_zero_of_aeval_mirror_eq_zero hmn h hzf hzf'
    simpa only [hq, map_add, map_mul, map_pow, aeval_X, map_one, pow_mul', eq_intCast,
      map_intCast] using this
  refine (not_sq_dvd_of_aeval_eq_zero_of_aeval_mirror_eq_zero hm hmn hzf hzf' ?_).elim
  rw [← hf, hfg, Polynomial.map_mul, sq]
  exact mul_dvd_mul (dvd_iff_isRoot.2 (by rwa [IsRoot, eval_map_algebraMap]))
    (dvd_iff_isRoot.2 (by rw [IsRoot, eval_map_algebraMap]; exact hz.1))

/-- **Ljunggren's exceptional factorization.** For `m < n` with `n ≠ 2m`, an exceptional
trinomial `Xⁿ + ε Xᵐ + ε'` factors as `(X^(2d) + c X^d + 1) g` with `g` irreducible in `ℤ[X]`,
where `d = gcd(n, m)` and `c = ε^(m₁) ε'^(n₁)`. -/
theorem IsLjunggrenExceptional.exists_eq_mul (hmn : m < n) (hn : n ≠ 2 * m)
    (h : IsLjunggrenExceptional n m ε ε') :
    ∃ g : ℤ[X], Irreducible g ∧
      (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) =
        (X ^ (2 * n.gcd m) +
          C (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) * X ^ n.gcd m + 1) * g := by
  have hm := h.pos hmn
  obtain ⟨g, hfg⟩ := h.dvd hm
  refine ⟨g, ?_, hfg⟩
  have hd := Nat.gcd_pos_of_pos_right n hm
  set f : ℤ[X] := X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) with hf
  set q : ℤ[X] := X ^ (2 * n.gcd m) + C (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) *
    X ^ n.gcd m + 1 with hq
  have hft : f.IsUnitTrinomial := ⟨0, m, n, hm, hmn, ε', ε, 1,
    X_pow_add_C_mul_X_pow_add_C_eq_trinomial n m (ε : ℤ) (ε' : ℤ)⟩
  have hfmon : f.Monic := by
    rw [hf, X_pow_add_C_mul_X_pow_add_C_eq_trinomial]
    exact trinomial_monic hm hmn
  have hq' : q = trinomial 0 (n.gcd m) (2 * n.gcd m) 1
      (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)) 1 := by
    rw [hq, ← C_1, X_pow_add_C_mul_X_pow_add_C_eq_trinomial]
  have hqmon : q.Monic := hq' ▸ trinomial_monic hd (by omega)
  have hqmir : q.mirror = q := mirror_X_pow_two_mul_add_C_mul_X_pow_add_one _ _
  have hgmon : g.Monic := hqmon.of_mul_monic_left (hfg ▸ hfmon)
  -- `deg g = n - 2d > 0`, since `d ≤ m`, `d ≤ n - m` and `n ≠ 2m`
  have hdeg : f.natDegree = n := by
    rw [hf, X_pow_add_C_mul_X_pow_add_C_eq_trinomial, trinomial_natDegree hm hmn one_ne_zero]
  rw [hfg, hqmon.natDegree_mul hgmon, hq', trinomial_natDegree hd (by omega) one_ne_zero] at hdeg
  have hdm : n.gcd m ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)
  have hdnm : n.gcd m ≤ n - m := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_left n m) (Nat.gcd_dvd_right n m))
  have hg0 : 0 < g.natDegree := by omega
  refine irreducible_of_mirror (fun hu ↦ by rw [natDegree_eq_zero_of_isUnit hu] at hg0; omega)
    (fun k hk ↦ hft.eq_or_eq_neg_or_eq_mirror_or_eq_neg_mirror_of_eq_mul_of_mul_mirror_eq
      hfg hqmir hk) ?_
  exact h.isRelPrime_mirror hmn hfg

/-- For `0 < m < n` with `n ≠ 2m`, a signed trinomial is irreducible over the integers
exactly when it is not Ljunggren exceptional. -/
theorem irreducible_X_pow_add_C_mul_X_pow_add_C_iff (hm : 0 < m) (hmn : m < n)
    (hn : n ≠ 2 * m) :
    Irreducible (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) ↔
      ¬ IsLjunggrenExceptional n m ε ε' := by
  refine ⟨fun hirr h ↦ ?_, irreducible_X_pow_add_C_mul_X_pow_add_C hm hmn⟩
  obtain ⟨g, hg, hfg⟩ := h.exists_eq_mul hmn hn
  have hu := (hirr.isUnit_or_isUnit hfg).resolve_right hg.not_isUnit
  have hd := Nat.gcd_pos_of_pos_right n hm
  have hdeg := natDegree_eq_zero_of_isUnit hu
  rw [← C_1, X_pow_add_C_mul_X_pow_add_C_eq_trinomial,
    trinomial_natDegree hd (by omega) one_ne_zero] at hdeg
  omega

/-- `Xⁿ + X + 1` is irreducible in `ℤ[X]` exactly when `n = 2` or `n ≢ 2 (mod 3)`. For
`n ≡ 2 (mod 3)`, `n ≥ 5`, it is divisible by `X² + X + 1`. -/
theorem irreducible_X_pow_add_X_add_one_iff (n : ℕ) :
    Irreducible (X ^ n + X + 1 : ℤ[X]) ↔ n = 2 ∨ n % 3 ≠ 2 := by
  have hX (k : ℕ) : (X ^ k + C ((1 : ℤˣ) : ℤ) * X ^ 1 + C ((1 : ℤˣ) : ℤ) : ℤ[X]) =
      X ^ k + X + 1 := by simp
  rcases n with _ | _ | _ | k
  · rw [pow_zero, add_comm (1 : ℤ[X]) X]
    exact iff_of_true (Monic.irreducible_of_degree_eq_one (by compute_degree!) (by monicity!))
      (by decide)
  · refine iff_of_true (irreducible_of_degree_eq_one_of_isRelPrime_coeff
      (by rw [pow_one]; compute_degree!) ?_) (by decide)
    simp [isRelPrime_one_left]
  · exact iff_of_true (cyclotomic_three ℤ ▸ cyclotomic.irreducible three_pos) (Or.inl rfl)
  · have hex : IsLjunggrenExceptional (k + 3) 1 1 1 ↔ (k + 3) % 3 = 2 := by
      rw [isLjunggrenExceptional_iff_three_dvd_and_pow_eq (by simp)]
      simp only [Nat.gcd_one_right, Nat.div_one, mul_one, one_pow, and_true]
      omega
    rw [← hX, irreducible_X_pow_add_C_mul_X_pow_add_C_iff one_pos (by omega) (by omega), hex]
    omega

end TauCeti
