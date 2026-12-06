/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.Algebra.Polynomial.Expand
import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
import Mathlib.FieldTheory.Finite.Extension

/-!
# Hasse derivatives of `q`-th powers, and evaluation, over a finite field

Over a finite field `K` with `q` elements, the Hasse derivatives of `f ^ q` vanish at every
order not divisible by `q` (`Polynomial.hasseDeriv_pow_natCard_eq_zero` with `q = Nat.card K`,
and `Polynomial.hasseDeriv_pow_card_eq_zero` with `q = Fintype.card K`). The `Nat.card` form
also holds over an infinite field, where `Nat.card K = 0`. In particular they vanish
at every order `k` with `0 < k < q`, since `Nat.not_dvd_of_pos_of_lt` shows that `q` does not
divide such a `k`. Mathlib's `FiniteField.card'` writes `q` as a power of the characteristic, which
reduces the claim to `Polynomial.hasseDeriv_pow_expChar_pow_eq_zero`. Consequently a Hasse
derivative of order `k < q` commutes with multiplication by a `q`-th power
(`Polynomial.hasseDeriv_mul_pow_natCard`).

The polynomial `X ^ q ^ n - X` is separable for `n ≠ 0` over any commutative ring with `q`
elements (`Polynomial.separable_X_pow_card_pow_sub_X`). Over a finite field its splitting field
has degree `n` (`TauCeti.finrank_splittingField_X_pow_card_pow_sub_X`).

Over a finite field with `q` elements, `(X - a) ^ q = X ^ q - a` (`Polynomial.X_sub_C_pow_natCard`),
so `(X - a) ^ q` divides `A(X, X ^ q) - A(X, a)` for `A ∈ K[X][Y]`
(`Polynomial.X_sub_C_pow_natCard_dvd_eval_sub_eval`). In particular `f ^ q ≡ f(a)` modulo
`(X - a) ^ q` for `f ∈ K[X]` (`Polynomial.X_sub_C_pow_natCard_dvd_pow_natCard_sub_C_eval`).

For any polynomial `c ∈ K[X]` over a finite field `K`, the real product
`∏_{P ∈ normalizedFactors c} (|K| ^ deg P - 1)` is strictly positive
(`Polynomial.prod_map_pow_natDegree_sub_one_pos`).

Finally, for a squarefree polynomial `p ∈ k[X]` over a finite field `k`, `p` divides
`X ^ q ^ n - X` (and, when `p.coeff 0 ≠ 0`, `X ^ (q ^ n - 1) - 1`) if and only if every
irreducible factor of `p` has degree dividing `n`
(`Squarefree.dvd_X_pow_card_pow_sub_X_iff`,
`Squarefree.dvd_X_pow_card_pow_sub_one_sub_one_iff`).
-/

public section

namespace Polynomial

/-- `X ^ q ^ n - X` is separable over a commutative ring with `q` elements, for `n ≠ 0`: its
derivative is `q ^ n X ^ (q ^ n - 1) - 1 = -1` (Mathlib's `galois_poly_separable`). Over an
infinite ring, where `Nat.card R = 0`, the polynomial is `1 - X`, also separable. -/
theorem separable_X_pow_card_pow_sub_X {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (X ^ Nat.card R ^ n - X : R[X]).Separable := by
  refine galois_poly_separable (ringChar R) _ (dvd_pow ?_ hn)
  rw [← CharP.cast_eq_zero_iff R, ← nsmul_one, card_nsmul_eq_zero']

variable {K : Type*} [Field K]

/-- Over a finite field with `q = Nat.card K` elements, the Hasse derivatives of `f ^ q` vanish at
every order `k` not divisible by `q`, for instance at every `k` with `0 < k < q`. The statement also
holds over an infinite field, where `Nat.card K = 0`, `k ≠ 0` and `f ^ 0 = 1`. -/
@[simp]
theorem hasseDeriv_pow_natCard_eq_zero {k : ℕ} (hk : ¬Nat.card K ∣ k) (f : K[X]) :
    hasseDeriv k (f ^ Nat.card K) = 0 := by
  cases finite_or_infinite K with
  | inl _ =>
    have := Fintype.ofFinite K
    -- Mathlib's `FiniteField.card'` writes `q` as a power `p ^ n` of the characteristic.
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_eq_fintype_card, hcard] at hk ⊢
    exact hasseDeriv_pow_expChar_pow_eq_zero hk f
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, zero_dvd_iff] at hk
    rw [Nat.card_eq_zero_of_infinite, pow_zero, hasseDeriv_apply_one k (Nat.pos_of_ne_zero hk)]

/-- Over a finite field with `q = Nat.card K` elements, a Hasse derivative of order `k < q`
commutes with multiplication by a `q`-th power. -/
@[simp]
theorem hasseDeriv_mul_pow_natCard {k : ℕ} (hk : k < Nat.card K) (f g : K[X]) :
    hasseDeriv k (f * g ^ Nat.card K) = hasseDeriv k f * g ^ Nat.card K := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  -- Mathlib's `FiniteField.card'` writes `q` as a power `p ^ n` of the characteristic.
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have hq : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  -- `g ^ q` is the expansion of `g` by `q = p ^ n`, which `hasseDeriv_expand_mul` pulls out.
  have hg : g ^ Nat.card K = expand K (p ^ (n : ℕ)) g := by
    rw [← hq, Nat.card_eq_fintype_card, FiniteField.Polynomial.expand_card]
  rw [hq] at hk
  simpa only [hg, mul_comm] using hasseDeriv_expand_mul hk g f

/-- Over a finite field with `q = Fintype.card K` elements, the Hasse derivatives of `f ^ q` vanish
at every order `k` not divisible by `q`, for instance at every `k` with `0 < k < q`. -/
@[simp]
theorem hasseDeriv_pow_card_eq_zero [Fintype K] {k : ℕ} (hk : ¬Fintype.card K ∣ k) (f : K[X]) :
    hasseDeriv k (f ^ Fintype.card K) = 0 := by
  rw [← Nat.card_eq_fintype_card] at hk ⊢
  exact hasseDeriv_pow_natCard_eq_zero hk f

/-- Over a finite field with `q` elements, `(X - a) ^ q = X ^ q - a`. -/
theorem X_sub_C_pow_natCard [Finite K] (a : K) :
    (X - C a) ^ Nat.card K = X ^ Nat.card K - C a := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, ← FiniteField.Polynomial.expand_card, map_sub, expand_X, expand_C]

/-- Over a finite field with `q` elements, `(X - a) ^ q` divides `A(X, X ^ q) - A(X, a)` for every
`A ∈ K[X][Y]`. Over an infinite field `Nat.card K = 0`, and the statement is `1 ∣ _`. -/
theorem X_sub_C_pow_natCard_dvd_eval_sub_eval (a : K) (A : K[X][X]) :
    (X - C a) ^ Nat.card K ∣ A.eval (X ^ Nat.card K) - A.eval (C a) := by
  cases finite_or_infinite K with
  | inl _ =>
    rw [X_sub_C_pow_natCard]
    exact sub_dvd_eval_sub _ _ _
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact one_dvd _

/-- Over a finite field with `q` elements, `f ^ q ≡ f(a)` modulo `(X - a) ^ q` for every
`f ∈ K[X]`: `f ^ q = f(X ^ q)` with the coefficients of `f` fixed, so this is
`X_sub_C_pow_natCard_dvd_eval_sub_eval` for `f` read in `K[X][Y]`. Over an infinite field
`Nat.card K = 0`, and the statement is `1 ∣ _`. -/
theorem X_sub_C_pow_natCard_dvd_pow_natCard_sub_C_eval (a : K) (f : K[X]) :
    (X - C a) ^ Nat.card K ∣ f ^ Nat.card K - C (f.eval a) := by
  cases finite_or_infinite K with
  | inl _ =>
    have := Fintype.ofFinite K
    have h : f ^ Nat.card K = (f.map C).eval (X ^ Nat.card K) := by
      rw [eval_map, Nat.card_eq_fintype_card, ← FiniteField.Polynomial.expand_card, coe_expand]
    rw [h, ← eval₂_at_apply, ← eval_map]
    exact X_sub_C_pow_natCard_dvd_eval_sub_eval a _
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact one_dvd _

open scoped Classical in
/-- Over a finite field `K` with `q = Nat.card K` elements, the real product
`∏_{P ∈ normalizedFactors c} (q ^ deg P - 1)` over the normalized irreducible factors of any
polynomial `c ∈ K[X]` is strictly positive. -/
theorem prod_map_pow_natDegree_sub_one_pos [Finite K] (c : K[X]) :
    0 < ((UniqueFactorizationMonoid.normalizedFactors c).map fun P ↦
      (Nat.card K : ℝ) ^ P.natDegree - 1).prod := by
  have hq : (1 : ℝ) < Nat.card K := Nat.one_lt_cast.mpr Finite.one_lt_card
  refine Multiset.prod_pos fun z hz ↦ ?_
  rcases Multiset.mem_map.mp hz with ⟨P, hP, rfl⟩
  exact sub_pos.mpr (one_lt_pow₀ hq
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP).natDegree_pos.ne')

end Polynomial

namespace TauCeti

open Polynomial

/-- For a finite field with `q` elements and `n ≠ 0`, the splitting field of `X ^ q ^ n - X`
has degree `n` over the base field. -/
theorem finrank_splittingField_X_pow_card_pow_sub_X {K : Type*} [Field K] [Finite K]
    {n : ℕ} (hn : n ≠ 0) :
    Module.finrank K (X ^ Nat.card K ^ n - X : K[X]).SplittingField = n := by
  have : NeZero n := ⟨hn⟩
  have : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let e := IsSplittingField.algEquiv (FiniteField.Extension K (ringChar K) n)
    (X ^ Nat.card K ^ n - X : K[X])
  exact e.symm.toLinearEquiv.finrank_eq.trans (FiniteField.finrank_extension K (ringChar K) n)

end TauCeti

namespace TauCeti.FiniteField

section SquarefreeDivisibility

open Polynomial

variable {k : Type*} [Field k] [Finite k]

/-- A squarefree polynomial `p : k[X]` divides `X ^ q ^ n - X` if and only if every irreducible
factor of `p` has degree dividing `n`. -/
theorem _root_.Squarefree.dvd_X_pow_card_pow_sub_X_iff {p : k[X]} (hp : Squarefree p) {n : ℕ} :
    p ∣ X ^ Nat.card k ^ n - X ↔ ∀ f : k[X], Irreducible f → f ∣ p → f.natDegree ∣ n := by
  refine ⟨fun hdvd f hf hfp ↦
    hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (hfp.trans hdvd), fun hdeg ↦ ?_⟩
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hp.ne_zero
  | h₂ u hu => exact hu.dvd
  | h₃ a q _ hq ih =>
    have hcop : IsCoprime q a :=
      hq.irreducible.coprime_iff_not_dvd.mpr fun hqa ↦
        hq.not_isUnit (hp q (mul_dvd_mul dvd_rfl hqa))
    exact hcop.mul_dvd (hq.irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
        (hdeg q hq.irreducible (dvd_mul_right q a)))
      (ih hp.of_mul_right fun f hf hfa ↦ hdeg f hf (dvd_mul_of_dvd_right hfa q))

/-- A squarefree polynomial `p : k[X]` with `p.coeff 0 ≠ 0` divides `X ^ (q ^ n - 1) - 1` if and
only if every irreducible factor of `p` has degree dividing `n`. -/
theorem _root_.Squarefree.dvd_X_pow_card_pow_sub_one_sub_one_iff {p : k[X]} (hp : Squarefree p)
    (hp0 : p.coeff 0 ≠ 0) {n : ℕ} :
    p ∣ X ^ (Nat.card k ^ n - 1) - 1 ↔ ∀ f : k[X], Irreducible f → f ∣ p → f.natDegree ∣ n := by
  have hmul : X * (X ^ (Nat.card k ^ n - 1) - 1) = (X ^ Nat.card k ^ n - X : k[X]) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (pow_pos Nat.card_pos n)]
  have hcop : IsCoprime p X :=
    (irreducible_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp hp0)).symm
  rw [← hp.dvd_X_pow_card_pow_sub_X_iff, ← hmul]
  exact ⟨fun h ↦ dvd_mul_of_dvd_right h X, hcop.dvd_of_dvd_mul_left⟩

end SquarefreeDivisibility

end TauCeti.FiniteField
