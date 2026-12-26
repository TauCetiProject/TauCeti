/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.Dwork.ExponentDatum
import TauCeti.Algebra.BigOperators.Finset.Involution
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Data.ZMod.Pow
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Qian's Gauss-sum formula for the determinant of a Dwork motive

Let `F` be a finite field with `q` elements, `χ` a multiplicative character of `F` of exact odd
order `N` and `ψ` a primitive additive character, both with values in a domain `R`. Qian's
normalised Gauss sums are

```text
g(a) = -∑_{x ∈ F} χ^a(x) ψ(x),   a ∈ ℤ/Nℤ,
```

so that `g(0) = 1`. For a zero-shaped Dwork exponent datum `a` of rank `n` with index set `B`, this
file proves the identity

```text
∏_{b ∈ B} ∏_j g(a_j + b) = (∏_{b ∈ B} g(b))^n · q^(n(N - n)/2).
```

The motivation is geometric, and none of it is formalised here. On the Fermat hypersurface of degree
`N` in the variables `X₁, …, X_N`, Frobenius acts on the eigenline attached to an exponent vector
`c` with every `c_j ≠ 0` through the product `∏_j g(c_j)`, up to a power of `q` (Deligne, §7). The
vectors `a + b` with all entries nonzero are those with `b ∈ B`, and the Fermat fibre of the Dwork
motive attached to `a` is the sum of the corresponding `n` eigenlines. Given these facts, the
identity implies that the Frobenius determinant of the motive is an `n`-th power up to a power of
`q` (Qian, Lemma 3.8).

The proof combines two facts.

* *Pairing.* For `u ≠ 0`, `g(u) g(-u) = q`. This is Mathlib's
  `gaussSum_mul_gaussSum_eq_card`, together with `χ(-1) = 1`, which holds since `χ` has odd order.
  Pairing `u` with `-u ≠ u` gives `∏_{u ∈ ℤ/Nℤ} g(u) = q^((N - 1)/2)`, and pairing `b - b'` with
  `b' - b` gives `∏_{b, b' ∈ B} g(b - b') = q^(n(n - 1)/2)`.
* *Combinatorics.* For every `b`, `∏_j g(a_j + b) · ∏_{b' ∈ B} g(b - b') = g(b)^n ∏_u g(u)`
  (`TauCeti.Dwork.ZeroShapedDatum.prod_add_mul_prod_indexSet_sub`): `0` occurs `n + 1` times among
  the `a_j`, the other values once, and the complement of `B` is the set of negatives of the values
  of `a`.

Multiplying the second identity over `b ∈ B` and cancelling the power of `q`, which is nonzero in
`R` because `ψ` is primitive, gives the formula. It holds for the trivial additive character too,
both sides then vanishing unless `n = 0`, so the final statement assumes nothing of `ψ`.

## Main definitions

* `TauCeti.Dwork.qianGauss`: Qian's normalised Gauss sum `g(a) = -∑_x χ^a(x) ψ(x)`.

## Main results

* `TauCeti.Dwork.qianGauss_eq_neg_gaussSum`: `g(a) = -gaussSum (χ ^ a.val) ψ`.
* `TauCeti.Dwork.qianGauss_natCast`, `TauCeti.Dwork.qianGauss_add`, `TauCeti.Dwork.qianGauss_neg`:
  the values of `g` at the class of a natural number, at a sum and at a negative, as Gauss sums of
  `χ ^ k`, of a product of powers of `χ` and of an inverse power, when `χ ^ N = 1`.
* `TauCeti.Dwork.qianGauss_zero`: `g(0) = 1` for nontrivial `ψ`.
* `TauCeti.Dwork.qianGauss_one_right`: for the trivial `ψ`, `g(a) = 0` when `χ^a` is nontrivial.
* `TauCeti.Dwork.qianGauss_mul_qianGauss_neg`: `g(u) g(-u) = q` for `u ≠ 0`.
* `TauCeti.Dwork.prod_qianGauss`: `∏_{u ∈ ℤ/Nℤ} g(u) = q^((N - 1)/2)`.
* `TauCeti.Dwork.zeroShaped_gauss_product`: Qian's formula
  `∏_{b ∈ B} ∏_j g(a_j + b) = (∏_{b ∈ B} g(b))^n · q^(n(N - n)/2)` for a zero-shaped datum.

The pairing and the product over `ℤ/Nℤ` assume that `χ` has exact odd order `N` and that `ψ` is
primitive; `g(0) = 1` needs only `ψ ≠ 1`.

## References

* L. Qian, *Potential automorphy for GL_n*, arXiv:2104.09761, Lemma 3.8 and formula (3.1)
  (published as Lemma 3.9).
* P. Deligne, *Hodge cycles on abelian varieties*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Chapter I, §7.
-/

public section

open Finset

namespace TauCeti.Dwork

variable {F R : Type*} [CommRing R] {N : ℕ}

section Def

variable [CommRing F]

/-- **Qian's normalised Gauss sum** `g(a) = -∑_{x ∈ F} χ^a(x) ψ(x)` for `a ∈ ℤ/Nℤ`, where `χ^a`
is `χ ^ a.val`. Over a finite field it is `-gaussSum (χ ^ a.val) ψ`
(`TauCeti.Dwork.qianGauss_eq_neg_gaussSum`), and the sign makes `g(0) = 1` for nontrivial `ψ`
(`TauCeti.Dwork.qianGauss_zero`). -/
noncomputable def qianGauss (χ : MulChar F R) (ψ : AddChar F R) (a : ZMod N) : R :=
  -∑ᶠ x : F, (χ ^ a.val) x * ψ x

theorem qianGauss_eq_neg_gaussSum [Fintype F] (χ : MulChar F R) (ψ : AddChar F R) (a : ZMod N) :
    qianGauss χ ψ a = -gaussSum (χ ^ a.val) ψ := by
  rw [qianGauss, finsum_eq_sum_of_fintype, gaussSum]

/-- Qian's Gauss sum at the class of a natural number `k`: if `χ ^ N = 1`, the reduced exponent
`(k : ZMod N).val` may be replaced by `k`. -/
theorem qianGauss_natCast [Fintype F] {χ : MulChar F R} (hχ : χ ^ N = 1) (ψ : AddChar F R)
    (k : ℕ) : qianGauss χ ψ (k : ZMod N) = -gaussSum (χ ^ k) ψ := by
  rw [qianGauss_eq_neg_gaussSum, pow_val_natCast hχ]

/-- Qian's Gauss sum at a sum of exponents: if `χ ^ N = 1`, it is the Gauss sum of the product of
the two powers of `χ`, up to sign. -/
theorem qianGauss_add [Fintype F] [NeZero N] {χ : MulChar F R} (hχ : χ ^ N = 1)
    (ψ : AddChar F R) (a b : ZMod N) :
    qianGauss χ ψ (a + b) = -gaussSum (χ ^ a.val * χ ^ b.val) ψ := by
  rw [qianGauss_eq_neg_gaussSum, pow_val_add hχ]

/-- Qian's Gauss sum at the negative of an exponent: if `χ ^ N = 1`, it is the Gauss sum of the
inverse power of `χ`, up to sign. -/
theorem qianGauss_neg [Fintype F] [NeZero N] {χ : MulChar F R} (hχ : χ ^ N = 1)
    (ψ : AddChar F R) (a : ZMod N) : qianGauss χ ψ (-a) = -gaussSum (χ ^ a.val)⁻¹ ψ := by
  rw [qianGauss_eq_neg_gaussSum, pow_val_neg hχ]

/-- Qian's Gauss sum against the trivial additive character vanishes when `χ ^ a.val` is
nontrivial. -/
theorem qianGauss_one_right [Finite F] [IsDomain R] {χ : MulChar F R} {a : ZMod N}
    (h : χ ^ a.val ≠ 1) : qianGauss χ (1 : AddChar F R) a = 0 := by
  have := Fintype.ofFinite F
  rw [qianGauss_eq_neg_gaussSum, gaussSum_one_right h, neg_zero]

end Def

variable [Field F] [Finite F] {χ : MulChar F R} {ψ : AddChar F R}

/-- Qian's Gauss sum of the trivial exponent is `1`: the trivial character has Gauss sum `-1`
against a nontrivial additive character. -/
@[simp]
theorem qianGauss_zero [IsDomain R] (hψ : ψ ≠ 1) : qianGauss χ ψ (0 : ZMod N) = 1 := by
  have := Fintype.ofFinite F
  rw [qianGauss_eq_neg_gaussSum, ZMod.val_zero, pow_zero, gaussSum_one_left hψ, neg_neg]

/-- **The pairing of Qian's Gauss sums.** If `χ` has exact odd order `N` and `ψ` is primitive,
then `g(u) g(-u) = q` for every `u ≠ 0` in `ℤ/Nℤ`, where `q` is the number of elements of `F`. -/
theorem qianGauss_mul_qianGauss_neg [IsDomain R] (hN : Odd N) (hχ : orderOf χ = N)
    (hψ : ψ.IsPrimitive) {u : ZMod N} (hu : u ≠ 0) :
    qianGauss χ ψ u * qianGauss χ ψ (-u) = Nat.card F := by
  have := Fintype.ofFinite F
  have hN0 : NeZero N := ⟨hN.pos.ne'⟩
  have hχN : χ ^ N = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hneg : (χ ^ u.val)⁻¹ (-1) = 1 :=
    MulChar.val_neg_one_eq_one_of_odd_order hN (by rw [inv_pow, ← pow_mul, mul_comm, pow_mul,
      hχN, one_pow, inv_one])
  rw [qianGauss_neg hχN, qianGauss_eq_neg_gaussSum, neg_mul_neg,
    ← mul_gaussSum_inv_eq_gaussSum (χ ^ u.val)⁻¹ ψ, hneg, one_mul,
    gaussSum_mul_gaussSum_eq_card (pow_val_ne_one hχ hu) hψ, Nat.card_eq_fintype_card]

/-- **The product of all of Qian's Gauss sums.** If `χ` has exact odd order `N` and `ψ` is
primitive, then `∏_{u ∈ ℤ/Nℤ} g(u) = q^((N - 1)/2)`, pairing `u` with `-u`. -/
theorem prod_qianGauss [IsDomain R] [NeZero N] (hN : Odd N) (hχ : orderOf χ = N)
    (hψ : ψ.IsPrimitive) :
    ∏ u : ZMod N, qianGauss χ ψ u = (Nat.card F : R) ^ ((N - 1) / 2) := by
  -- `-u = u` forces `2 * u.val = N`, which is impossible for odd `N`.
  have hne : ∀ u ∈ univ.erase (0 : ZMod N), -u ≠ u := fun u hu h ↦ by
    rcases (ZMod.neg_eq_self_iff u).1 h with h0 | h2
    · exact ne_of_mem_erase hu h0
    · exact Nat.not_even_iff_odd.2 hN ⟨u.val, by omega⟩
  rw [← mul_prod_erase univ _ (mem_univ 0), qianGauss_zero hψ.ne_one, one_mul,
    prod_eq_pow_card_div_two_of_involution (f := qianGauss χ ψ) (univ.erase 0) Neg.neg
      (fun u hu ↦ by simpa using hu) (fun u _ ↦ neg_neg u) hne
      (fun u hu ↦ qianGauss_mul_qianGauss_neg hN hχ hψ (ne_of_mem_erase hu)),
    card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]

/-- The exponent identity `n(N - n)/2 + n(n - 1)/2 = n(N - 1)/2` for odd `N` and `n < N`, with
truncated natural-number division; both summands on the left are exact halves. -/
private theorem mul_sub_div_two_add_choose_two {n : ℕ} (hN : Odd N) (hn : n + 1 ≤ N) :
    n * (N - n) / 2 + n.choose 2 = (N - 1) / 2 * n := by
  obtain ⟨m, rfl⟩ := hN
  have hsum : n * (2 * m + 1 - n) + n * (n - 1) = 2 * (m * n) := by
    rcases n.eq_zero_or_pos with rfl | hpos
    · simp
    · rw [← Nat.mul_add, show 2 * m + 1 - n + (n - 1) = 2 * m by omega]
      ring
  have heven : n * (2 * m + 1 - n) % 2 = 0 := by
    rcases Nat.even_or_odd n with h | h
    · exact Nat.even_iff.1 (h.mul_right _)
    · exact Nat.even_iff.1 ((Nat.Odd.sub_odd (odd_two_mul_add_one m) h).mul_left n)
  rw [Nat.choose_two_right, show (2 * m + 1 - 1) / 2 = m by omega]
  omega

/-- Qian's formula for a primitive additive character: multiply the index-set product identity
`TauCeti.Dwork.ZeroShapedDatum.prod_add_mul_prod_indexSet_sub` over `b ∈ B` and cancel the power
of `q` contributed by the products `∏_{b' ∈ B} g(b - b')`. -/
private theorem zeroShaped_gauss_product_of_isPrimitive [IsDomain R] [NeZero N] (hN : Odd N)
    {n : ℕ} (D : ZeroShapedDatum N n) (hχ : orderOf χ = N) (hψ : ψ.IsPrimitive) :
    ∏ b ∈ D.indexSet, ∏ j, qianGauss χ ψ (D.a j + b) =
      (∏ b ∈ D.indexSet, qianGauss χ ψ b) ^ n * (Nat.card F : R) ^ (n * (N - n) / 2) := by
  set g := qianGauss χ ψ (N := N)
  set q : R := (Nat.card F : R)
  have hq0 : q ≠ 0 := hψ.natCast_card_ne_zero
  have hg0 : g 0 = 1 := qianGauss_zero hψ.ne_one
  -- The products `∏_{b' ∈ B} g(b - b')` over `b ∈ B` together give `q ^ (n.choose 2)`.
  have hQ : ∏ b ∈ D.indexSet, ∏ b' ∈ D.indexSet, g (b - b') = q ^ n.choose 2 := by
    calc _ = ∏ b ∈ D.indexSet, ∏ b' ∈ D.indexSet.erase b, g (b - b') :=
          prod_congr rfl fun b hb ↦ by rw [← mul_prod_erase _ _ hb, sub_self, hg0, one_mul]
      _ = q ^ (#D.indexSet).choose 2 :=
          prod_prod_erase_eq_pow_choose_two _ fun i _ j _ hij ↦ by
            rw [← neg_sub i j]
            exact qianGauss_mul_qianGauss_neg hN hχ hψ (sub_ne_zero.2 hij)
      _ = q ^ n.choose 2 := by rw [D.card_indexSet]
  -- Multiply the index-set product identity over `b ∈ B`.
  have hmul := prod_congr rfl fun b (_ : b ∈ D.indexSet) ↦ D.prod_add_mul_prod_indexSet_sub g b
  rw [prod_mul_distrib, prod_mul_distrib, hQ, prod_qianGauss hN hχ hψ, prod_pow, prod_const,
    D.card_indexSet, ← pow_mul] at hmul
  -- Cancel `q ^ n.choose 2`; the exponents agree since `n(N - n) + n(n - 1) = n(N - 1)`.
  refine mul_right_cancel₀ (pow_ne_zero (n.choose 2) hq0) (hmul.trans ?_)
  rw [mul_assoc, ← pow_add, mul_sub_div_two_add_choose_two hN D.succ_le]

/-- **Qian's Gauss-sum formula for the determinant of a zero-shaped Dwork motive.** Let `F` be a
finite field with `q` elements and `χ` a multiplicative character of `F` of exact odd order `N`,
with values in a domain. For a zero-shaped datum `a` of rank `n` with index set `B` and every
additive character `ψ`,
`∏_{b ∈ B} ∏_j g(a_j + b) = (∏_{b ∈ B} g(b))^n · q^(n(N - n)/2)`, where `g` is
`TauCeti.Dwork.qianGauss χ ψ`. The case of interest is a primitive `ψ`; for the trivial character
both sides vanish unless `n = 0`. -/
theorem zeroShaped_gauss_product [IsDomain R] [NeZero N] (hN : Odd N) {n : ℕ}
    (D : ZeroShapedDatum N n) (χ : MulChar F R) (hχ : orderOf χ = N) (ψ : AddChar F R) :
    ∏ b ∈ D.indexSet, ∏ j, qianGauss χ ψ (D.a j + b) =
      (∏ b ∈ D.indexSet, qianGauss χ ψ b) ^ n * (Nat.card F : R) ^ (n * (N - n) / 2) := by
  by_cases hψ : ψ.IsPrimitive
  · exact zeroShaped_gauss_product_of_isPrimitive hN D hχ hψ
  -- Over a field a non-primitive additive character is trivial, and then `g(b) = 0` for `b ≠ 0`.
  obtain rfl : ψ = 1 := not_not.1 (mt AddChar.IsPrimitive.of_ne_one hψ)
  have hg : ∀ b ∈ D.indexSet, qianGauss χ (1 : AddChar F R) b = 0 := fun b hb ↦
    qianGauss_one_right (pow_val_ne_one hχ (ne_of_mem_of_not_mem hb D.zero_notMem_indexSet))
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [card_eq_zero.1 D.card_indexSet]
  obtain ⟨b, hb⟩ := card_pos.1 (D.card_indexSet ▸ hn)
  obtain ⟨j, hj⟩ := D.exists_eq_zero
  rw [prod_eq_zero hb (prod_eq_zero (mem_univ j) (by rw [hj, zero_add, hg b hb])),
    prod_eq_zero hb (hg b hb), zero_pow hn.ne', zero_mul]

end TauCeti.Dwork
