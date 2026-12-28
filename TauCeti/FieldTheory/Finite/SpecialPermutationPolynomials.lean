/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Polynomial.PermutationPolynomial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Special classes of permutation polynomials of a finite field

Let `K` be a finite field with `q` elements. This file characterises when monomials and the
binomials `X ^ ((q + 1) / 2) + a X` permute `K`, and gives a sufficient condition for the
polynomials `X ^ r g(X ^ s) ^ ((q - 1) / s)`.

* **Monomials.** For `k ≥ 1`, `X ^ k` permutes `K` exactly when `gcd(k, q - 1) = 1`, since the
  unit group of `K` is cyclic of order `q - 1`.
* **A family through `X ^ s`.** If `r ≥ 1` is coprime to `q - 1`, `s ∣ q - 1` and `g(X ^ s)` has
  no nonzero root in `K`, then `X ^ r g(X ^ s) ^ ((q - 1) / s)` permutes `K`. For `x ≠ 0` the
  factor `g(x ^ s) ^ ((q - 1) / s)` is an `s`-th root of unity that depends only on `x ^ s`, while
  the `s`-th power of the value is `(x ^ s) ^ r`.
* **A binomial family.** For odd `q`, `X ^ ((q + 1) / 2) + a X` permutes `K` exactly when
  `a ^ 2 - 1` is a nonzero square. The value at `x` is `x (χ(x) + a)` for the quadratic character
  `χ`, by Euler's criterion.

The criterion for Dickson polynomials, `Polynomial.isPermutationPolynomial_dickson_iff`, is in
`TauCeti.FieldTheory.Finite.PermutationPolynomial.Dickson`.

The monomial criterion is adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/FiniteField/PermutationPolynomial.lean`.

## Main results

* `Polynomial.isPermutationPolynomial_X_pow_iff`: `X ^ k`, `k ≥ 1`, permutes `𝔽_q` iff
  `gcd(k, q - 1) = 1`.
* `Polynomial.isPermutationPolynomial_X_pow_mul_comp_pow`: if `r ≥ 1` is coprime to `q - 1`,
  `s ∣ q - 1` and `g(X ^ s)` has no nonzero root in `𝔽_q`, then `X ^ r g(X ^ s) ^ ((q - 1) / s)`
  permutes `𝔽_q`.
* `Polynomial.isPermutationPolynomial_X_pow_add_C_mul_X_iff`: for odd `q`,
  `X ^ ((q + 1) / 2) + a X` permutes `𝔽_q` iff `a ^ 2 - 1` is a nonzero square.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Theorem 7.8, p. 351; Theorem 7.10, p. 351;
  Theorem 7.11, p. 352.
-/

public section

namespace Polynomial

section Finite

variable {K : Type*} [Field K] [Finite K]

/-- **Monomial permutation polynomials.** For `k ≥ 1`, the monomial `X ^ k` is a permutation
polynomial of a finite field with `q` elements exactly when `gcd(k, q - 1) = 1`. -/
theorem isPermutationPolynomial_X_pow_iff {k : ℕ} (hk : 1 ≤ k) :
    IsPermutationPolynomial (X ^ k : K[X]) ↔ Nat.Coprime k (Nat.card K - 1) := by
  have hcard : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  simp only [eval_pow, eval_X]
  constructor
  · -- Injectivity on `K` restricts to the units, so the `k`-th power map of `Kˣ` is onto.
    intro h
    have hinj : Function.Injective (powMonoidHom k : Kˣ →* Kˣ) := fun u v huv ↦ by
      refine Units.val_injective (h ?_)
      simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val] using congrArg Units.val huv
    rw [← hcard]
    exact ((TauCeti.powMonoidHom_range_eq_top_iff_coprime (G := Kˣ)).1
      (MonoidHom.range_eq_top.2 (Finite.injective_iff_surjective.1 hinj))).symm
  · intro hc
    exact (TauCeti.pow_left_bijective_of_coprime (Nat.ne_of_gt hk) hc.symm).injective

omit [Finite K] in
/-- **A family of permutation polynomials through `X ^ s`.** If `r ≥ 1` is coprime to `q - 1`,
`s` divides `q - 1` and `g(X ^ s)` has no nonzero root in `𝔽_q`, then
`X ^ r g(X ^ s) ^ ((q - 1) / s)` is a permutation polynomial of `𝔽_q`. For an infinite field,
where `Nat.card K = 0`, the hypotheses force `r = 1` and the polynomial is `X`. -/
theorem isPermutationPolynomial_X_pow_mul_comp_pow {r s : ℕ} (hr : 0 < r)
    (hrq : Nat.Coprime r (Nat.card K - 1)) (hs : s ∣ Nat.card K - 1) {g : K[X]}
    (hg : ∀ c : K, c ≠ 0 → (g.comp (X ^ s)).eval c ≠ 0) :
    IsPermutationPolynomial (X ^ r * (g.comp (X ^ s)) ^ ((Nat.card K - 1) / s)) := by
  cases finite_or_infinite K
  swap
  · rw [Nat.card_eq_zero_of_infinite, zero_tsub, Nat.coprime_zero_right] at hrq
    rw [Nat.card_eq_zero_of_infinite, zero_tsub, Nat.zero_div, pow_zero, mul_one, hrq, pow_one]
    exact isPermutationPolynomial_X
  have := Fintype.ofFinite K
  have hpow := (TauCeti.pow_left_bijective_of_coprime hr.ne' hrq.symm).injective
  set m := (Nat.card K - 1) / s
  -- For `x ≠ 0` the factor `g(x ^ s) ^ m` is an `s`-th root of unity.
  have hu : ∀ x : K, x ≠ 0 → ((g.comp (X ^ s)).eval x ^ m) ^ s = 1 := fun x hx ↦ by
    rw [← pow_mul, Nat.div_mul_cancel hs, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (hg x hx)
  have hzero : ∀ x : K, x ≠ 0 → x ^ r * (g.comp (X ^ s)).eval x ^ m ≠ 0 := fun x hx ↦
    mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (hg x hx))
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  intro x y hxy
  simp only [eval_mul, eval_pow, eval_X] at hxy
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow hr.ne', zero_mul] at hxy
    by_contra hy
    exact hzero y (Ne.symm hy) hxy.symm
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr.ne', zero_mul] at hxy
    exact absurd hxy (hzero x hx)
  -- Taking `s`-th powers gives `(x ^ s) ^ r = (y ^ s) ^ r`, hence `x ^ s = y ^ s`.
  have hs' : (x ^ s) ^ r = (y ^ s) ^ r := by
    have h := congrArg (· ^ s) hxy
    simp only [mul_pow, hu x hx, hu y hy, mul_one] at h
    rwa [← pow_mul, ← pow_mul, mul_comm r s, pow_mul, pow_mul] at h
  have hgxy : (g.comp (X ^ s)).eval x = (g.comp (X ^ s)).eval y := by
    simp only [eval_comp, eval_pow, eval_X, hpow hs']
  rw [hgxy] at hxy
  exact hpow (mul_right_cancel₀ (pow_ne_zero _ (hg y hy)) hxy)

end Finite

section Fintype

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- For odd `q`, the value of `X ^ ((q + 1) / 2) + a X` at `x` is `x (χ(x) + a)`, with `χ` the
quadratic character, by Euler's criterion `x ^ ((q - 1) / 2) = χ(x)`. -/
private theorem eval_X_pow_add_C_mul_X (hK : ringChar K ≠ 2) (a x : K) :
    (X ^ ((Nat.card K + 1) / 2) + C a * X).eval x = x * ((quadraticChar K x : K) + a) := by
  have hodd := FiniteField.odd_card_of_char_ne_two hK
  have h : (Nat.card K + 1) / 2 = Fintype.card K / 2 + 1 := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [quadraticChar_eq_pow_of_char_ne_two' hK, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    eval_X, h, pow_succ]
  ring

/-- If `x` is a nonzero square, `y` a nonsquare and `x (1 + a) = y (-1 + a)`, then `a ^ 2 - 1` is
not a nonzero square. -/
private theorem quadraticChar_sq_sub_one_ne_one {a x y : K} (hx : quadraticChar K x = 1)
    (hy : quadraticChar K y = -1) (h : x * (1 + a) = y * (-1 + a)) :
    quadraticChar K (a ^ 2 - 1) ≠ 1 := by
  have hχ := congrArg (quadraticChar K) h
  rw [map_mul, map_mul, hx, hy, one_mul, neg_one_mul] at hχ
  rw [show a ^ 2 - 1 = (1 + a) * (-1 + a) by ring, map_mul, hχ, neg_mul, ← sq]
  rcases eq_or_ne (-1 + a) 0 with h0 | h0
  · rw [h0, quadraticChar_zero]
    norm_num
  · rw [quadraticChar_sq_one h0]
    norm_num

/-- If `a ^ 2 - 1` is a nonzero square, then `x ↦ x (χ(x) + a)` is injective. -/
private theorem injective_mul_quadraticChar_add_of_quadraticChar_eq_one {a : K}
    (h : quadraticChar K (a ^ 2 - 1) = 1) :
    Function.Injective fun x : K ↦ x * ((quadraticChar K x : K) + a) := by
  intro x y hxy
  dsimp only at hxy
  have hne : a ^ 2 - 1 ≠ 0 := fun h0 ↦ by simp [h0] at h
  -- A nonzero point has a nonzero value.
  have hval : ∀ z : K, z ≠ 0 → z * ((quadraticChar K z : K) + a) ≠ 0 := fun z hz ↦ by
    refine mul_ne_zero hz fun h0 ↦ hne ?_
    rcases quadraticChar_dichotomy hz with hz' | hz' <;> rw [hz'] at h0 <;> push_cast at h0
    · linear_combination (a - 1) * h0
    · linear_combination (a + 1) * h0
  rcases eq_or_ne x 0 with rfl | hx
  · by_contra hy
    exact hval y (Ne.symm hy) (by rw [← hxy]; simp)
  rcases eq_or_ne y 0 with rfl | hy
  · exact absurd (hxy.trans (by simp)) (hval x hx)
  rcases quadraticChar_dichotomy hx with hx' | hx' <;>
    rcases quadraticChar_dichotomy hy with hy' | hy' <;>
    rw [hx', hy'] at hxy <;> push_cast at hxy
  · exact mul_right_cancel₀ (fun h0 ↦ hval x hx (by rw [hx']; push_cast; rw [h0, mul_zero]))
      hxy
  · exact absurd h (quadraticChar_sq_sub_one_ne_one hx' hy' hxy)
  · exact absurd h (quadraticChar_sq_sub_one_ne_one hy' hx' hxy.symm)
  · exact mul_right_cancel₀ (fun h0 ↦ hval x hx (by rw [hx']; push_cast; rw [h0, mul_zero]))
      hxy

end Fintype

variable {K : Type*} [Field K] [Finite K]

/-- **A binomial family of permutation polynomials.** For a finite field `𝔽_q` of odd
characteristic, `X ^ ((q + 1) / 2) + a X` is a permutation polynomial exactly when `a ^ 2 - 1` is
a nonzero square, that is, its quadratic character is `1`. -/
theorem isPermutationPolynomial_X_pow_add_C_mul_X_iff (hK : ringChar K ≠ 2) (a : K) :
    IsPermutationPolynomial (X ^ ((Nat.card K + 1) / 2) + C a * X) ↔
      IsSquare (a ^ 2 - 1) ∧ a ^ 2 - 1 ≠ 0 := by
  classical
  have := Fintype.ofFinite K
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective]
  simp only [eval_X_pow_add_C_mul_X hK]
  have h1 : quadraticChar K 1 = 1 := map_one _
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hK
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  constructor
  · intro hinj
    -- `a = -1` makes the value at `1` vanish, `a = 1` the value at a nonsquare.
    have ha1 : 1 + a ≠ 0 := fun h ↦ one_ne_zero (hinj (a₁ := 1) (a₂ := 0) (by simp [h1, h]))
    have ha2 : -1 + a ≠ 0 := fun h ↦ hn0 (hinj (a₂ := 0) (by simp [hn, h]))
    have hne : a ^ 2 - 1 ≠ 0 := by
      rw [show a ^ 2 - 1 = (1 + a) * (-1 + a) by ring]
      exact mul_ne_zero ha1 ha2
    refine ⟨(quadraticChar_one_iff_isSquare hne).mp ?_, hne⟩
    rcases quadraticChar_dichotomy hne with h | h
    · exact h
    -- Otherwise `z = (1 + a) / (-1 + a)` is a nonsquare with the same value as `1`.
    exfalso
    have hz : quadraticChar K ((1 + a) / (-1 + a)) = -1 := by
      have hz' : (1 + a) / (-1 + a) * (-1 + a) ^ 2 = a ^ 2 - 1 := by
        field_simp
        ring
      rw [← h, ← hz', map_mul, quadraticChar_sq_one' ha2, mul_one]
    have hz1 : (1 + a) / (-1 + a) ≠ 1 := by
      intro hz1
      rw [hz1, h1] at hz
      norm_num at hz
    refine hz1 (hinj ?_)
    simp only [hz, h1, Int.cast_neg, Int.cast_one]
    field_simp
  · rintro ⟨hsq, hne⟩
    exact injective_mul_quadraticChar_add_of_quadraticChar_eq_one
      ((quadraticChar_one_iff_isSquare hne).mpr hsq)

end Polynomial
