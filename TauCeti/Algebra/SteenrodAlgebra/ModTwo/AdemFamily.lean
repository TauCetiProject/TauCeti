/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Binomial

/-!
# Families satisfying the mod 2 Adem relations

A family `a i j` of elements of an abelian group, indexed by pairs of natural numbers, is an
*Adem family* if

`a i j = ∑_{c ≤ i / 2} (j - c - 1 choose i - 2 c) a (i + j - c) c` for `i < 2 j`.

These are the relations satisfied by the products `Sq^i Sq^j` of two Steenrod squares, and by the
elements `Sq^i Sq^j x` for `x` in a module over the mod 2 Steenrod algebra. This file proves three
facts about Adem families in an `𝔽₂`-vector space, which are used to construct such modules.

* In each degree `n` an Adem family satisfies, for every integer `r` and every natural number `s`,
  the identity
  `∑_{k + l = n} (r - l choose s - k) a k l = ∑_{k + l = n} (r - l choose s - 2 l) a k l`
  (`TauCeti.IsAdemFamily.sum_antidiagonal_choose_smul_eq`). The binomial coefficients have integral
  upper argument, and vanish for negative lower argument. The Adem relation for `i < 2 j` is the
  case `n = i + j`, `s = i`, `r = j - 1`.
* The coefficients of a polynomial in `x + y` and `x ^ 2 * y` form an Adem family
  (`TauCeti.isAdemFamily_coeff_coeff_of_mem_adjoin`).
* The families obtained from Adem families by the Cartan formula, with the squares
  `Sq^i x^q = (q choose i) x^(q + i)` of the powers of a class `x` of degree one in the other
  factor, are Adem families
  (`TauCeti.isAdemFamily_sum_antidiagonal_choose_mul_choose_smul`). Negative `q` are allowed.

## The proof

By linear functionals the first and the last statement reduce to families with values in `𝔽₂`. The
proof characterizes the Adem families `a` among these by a symmetry of the polynomials
`∑_{k + l = n} a k l x ^ k y ^ l`: their value depends only on `x + y` and `x ^ 2 * y`. This is
the form given to the Adem relations by Bullett and Macdonald. In their notation `x = s (s + t)`
and `y = t ^ 2`, so that `x + y` and `x ^ 2 * y` are the first Dickson invariant
`s ^ 2 + s t + t ^ 2` and the square of the second one, `s t (s + t)`. The first statement
compares the values of the polynomial at `(X, (1 + X)⁻¹)` and `(1, X ^ 2 (1 + X)⁻¹)`, and the
last one holds because the symmetry is inherited by products.

## References

* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology 21 (1982), 329–332.
-/

public section

namespace TauCeti

open Finset PowerSeries

/-- A family `a i j` is an *Adem family* if it satisfies the mod 2 Adem relations, with `a i j` in
the place of `Sq^i Sq^j`. -/
def IsAdemFamily {M : Type*} [AddCommMonoid M] (a : ℕ → ℕ → M) : Prop :=
  ∀ i j, i < 2 * j →
    a i j = ∑ c ∈ range (i / 2 + 1), (j - c - 1).choose (i - 2 * c) • a (i + j - c) c

/-- The defining relations of an Adem family. -/
theorem isAdemFamily_iff {M : Type*} [AddCommMonoid M] {a : ℕ → ℕ → M} :
    IsAdemFamily a ↔ ∀ i j, i < 2 * j →
      a i j = ∑ c ∈ range (i / 2 + 1), (j - c - 1).choose (i - 2 * c) • a (i + j - c) c :=
  Iff.rfl

namespace IsAdemFamily

/-- Additive maps preserve Adem families. -/
theorem map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {a : ℕ → ℕ → M}
    (ha : IsAdemFamily a) (f : M →+ N) : IsAdemFamily fun i j ↦ f (a i j) := fun i j hij ↦ by
  simp only [ha i j hij, map_sum, map_nsmul]

/-- The difference of two Adem families is an Adem family. -/
theorem sub {M : Type*} [AddCommGroup M] {a b : ℕ → ℕ → M} (ha : IsAdemFamily a)
    (hb : IsAdemFamily b) : IsAdemFamily fun i j ↦ a i j - b i j := fun i j hij ↦ by
  simp only [ha i j hij, hb i j hij, smul_sub, sum_sub_distrib]

end IsAdemFamily

/-- The value at `(x, y)` of the homogeneous part of degree `n` of `∑ a k l x ^ k y ^ l`. -/
private noncomputable def degreeEval (a : ℕ → ℕ → ZMod 2) (n : ℕ) (x y : (ZMod 2)⟦X⟧) :
    (ZMod 2)⟦X⟧ :=
  ∑ kl ∈ antidiagonal n, a kl.1 kl.2 • (x ^ kl.1 * y ^ kl.2)

/-- The homogeneous part of degree `n` of `∑ a k l x ^ k y ^ l` depends only on `x + y` and
`x ^ 2 * y`. It is enough to test this on power series over `𝔽₂`. -/
private def IsDicksonInvariant (a : ℕ → ℕ → ZMod 2) (n : ℕ) : Prop :=
  ∀ x y x' y' : (ZMod 2)⟦X⟧, x + y = x' + y' → x ^ 2 * y = x' ^ 2 * y' →
    degreeEval a n x y = degreeEval a n x' y'

/-- The coefficient of `x ^ k * y ^ l` in `(x + y) ^ p * (x ^ 2 * y) ^ q`. -/
private def dickson (p q k l : ℕ) : ZMod 2 :=
  if 2 * q ≤ k ∧ q ≤ l ∧ k + l = p + 3 * q then (p.choose (k - 2 * q) : ZMod 2) else 0

private theorem degreeEval_dickson (p q : ℕ) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (dickson p q) (p + 3 * q) x y = (x + y) ^ p * (x ^ 2 * y) ^ q := by
  rw [(Commute.all x y).add_pow', sum_mul, degreeEval]
  symm
  refine sum_of_injOn (fun kl ↦ (kl.1 + 2 * q, kl.2 + q)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simpa using h
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_antidiagonal] at h ⊢
    lia
  · rintro ⟨a, b⟩ _ h'
    rw [dickson, ite_eq_right, zero_smul]
    rintro ⟨h₁, h₂, h₃⟩
    exact h' ⟨(a - 2 * q, b - q), by simp; lia, by simp; lia⟩
  · rintro ⟨a, b⟩ h
    rw [mem_antidiagonal] at h
    rw [dickson, ite_eq_left (by lia)]
    simp only [Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]
    rw [smul_mul_assoc]
    ring_nf

private theorem degreeEval_eq_zero {a : ℕ → ℕ → ZMod 2} {n : ℕ}
    (h : ∀ k l, k + l = n → a k l = 0) (x y : (ZMod 2)⟦X⟧) : degreeEval a n x y = 0 :=
  sum_eq_zero fun kl hkl ↦ by rw [h _ _ (mem_antidiagonal.1 hkl), zero_smul]

private theorem isDicksonInvariant_dickson (p q n : ℕ) : IsDicksonInvariant (dickson p q) n := by
  intro x y x' y' h₁ h₂
  by_cases hn : n = p + 3 * q
  · rw [hn, degreeEval_dickson, degreeEval_dickson, h₁, h₂]
  · have h : ∀ k l, k + l = n → dickson p q k l = 0 := fun k l hkl ↦ ite_eq_right (by lia)
    rw [degreeEval_eq_zero h, degreeEval_eq_zero h]

/-- The binomial identity satisfied by an invariant family: compare the coefficients of `X ^ s` in
`(1 + X) ^ r` times the values at `(X, (1 + X)⁻¹)` and `(1, X ^ 2 * (1 + X)⁻¹)`. -/
private theorem IsDicksonInvariant.sum_antidiagonal_choose_smul_eq {a : ℕ → ℕ → ZMod 2} {n : ℕ}
    (ha : IsDicksonInvariant a n) (r : ℤ) (s : ℕ) :
    ∑ kl ∈ antidiagonal n,
        (if kl.1 ≤ s then Ring.choose (r - kl.2) (s - kl.1) else 0) • a kl.1 kl.2 =
      ∑ kl ∈ antidiagonal n,
        (if 2 * kl.2 ≤ s then Ring.choose (r - kl.2) (s - 2 * kl.2) else 0) • a kl.1 kl.2 := by
  set u : (ZMod 2)⟦X⟧ := binomialSeries (ZMod 2) (-1 : ℤ) with hu
  have hu1 : (1 + X) * u = 1 := by
    have h := binomialSeries_add (A := ZMod 2) (1 : ℤ) (-1)
    have h1 := binomialSeries_nat (A := ZMod 2) (R := ℤ) 1
    simp only [Nat.cast_one, pow_one] at h1
    rw [add_neg_cancel, binomialSeries_zero, h1] at h
    exact h.symm
  have hpow (l : ℕ) : binomialSeries (ZMod 2) r * u ^ l =
      binomialSeries (ZMod 2) (r - l : ℤ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, ← mul_assoc, ih, hu, ← binomialSeries_add]
      congr 1; push_cast; ring
  have key := congrArg (fun f ↦ coeff s (binomialSeries (ZMod 2) r * f))
    (ha X u 1 (X ^ 2 * u) (by linear_combination (1 - X) * hu1) (by ring))
  have hterm (l m : ℕ) (b : ZMod 2) : coeff s (binomialSeries (ZMod 2) r *
      (b • (X ^ m * u ^ l))) =
        (if m ≤ s then Ring.choose (r - l) (s - m) else 0) • b := by
    rw [mul_smul_comm, coeff_smul, mul_left_comm, hpow, mul_comm, coeff_mul_X_pow']
    split_ifs <;> simp [mul_comm]
  simp only [degreeEval, mul_sum, map_sum] at key
  convert key using 2 with kl _ kl _
  · rw [hterm]
  · rw [one_pow, one_mul, mul_pow, ← pow_mul, hterm]

/-- Invariant families are Adem families: this is the case `s = i`, `r = j - 1` of
`IsDicksonInvariant.sum_antidiagonal_choose_smul_eq`. -/
private theorem isAdemFamily_of_isDicksonInvariant {a : ℕ → ℕ → ZMod 2}
    (ha : ∀ n, IsDicksonInvariant a n) : IsAdemFamily a := by
  intro i j hij
  have key := (ha (i + j)).sum_antidiagonal_choose_smul_eq (j - 1) i
  rw [sum_eq_single (i, j)] at key
  · simp only [le_refl, ite_true, Nat.sub_self, Ring.choose_zero_right, one_smul] at key
    rw [key]
    symm
    refine sum_of_injOn (fun c ↦ (i + j - c, c)) ?_ ?_ ?_ ?_
    · rintro c - d - h
      exact congrArg Prod.snd h
    · intro c hc
      simp only [mem_coe, mem_range, mem_antidiagonal] at hc ⊢
      lia
    · rintro ⟨k, l⟩ h h'
      rw [mem_antidiagonal] at h
      rw [ite_eq_right, zero_smul]
      intro hl
      exact h' ⟨l, by simp only [mem_coe, mem_range]; lia, by simp only [Prod.mk.injEq]; lia⟩
    · intro c hc
      rw [mem_range] at hc
      rw [ite_eq_left (by lia), show (j - 1 - c : ℤ) = ((j - c - 1 : ℕ) : ℤ) by lia,
        Ring.choose_natCast, natCast_zsmul]
  · rintro ⟨k, l⟩ h hne
    rw [mem_antidiagonal] at h
    dsimp only at h ⊢
    split_ifs with hk
    · have hk' : i - k ≠ 0 := fun h0 ↦ hne (by simp only [Prod.mk.injEq]; lia)
      rw [show (j - 1 - l : ℤ) = -((i - k : ℕ) : ℤ) - 1 by lia, ← Int.cast_smul_eq_zsmul (ZMod 2),
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Ring.two_dvd_choose_neg_natCast_sub_one hk'),
        zero_smul]
    · exact zero_smul _ _
  · intro h
    exact (h (by simp)).elim

private theorem degreeEval_add (a b : ℕ → ℕ → ZMod 2) (n : ℕ) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (fun i j ↦ a i j + b i j) n x y = degreeEval a n x y + degreeEval b n x y := by
  simp only [degreeEval, add_smul, sum_add_distrib]

/-- The homomorphism `f(X, Y) ↦ f(x T, y T)`. The value at `(x, y)` of the homogeneous part of
degree `n` of `f` is the coefficient of `T ^ n`. -/
private noncomputable def evalMul (x y : (ZMod 2)⟦X⟧) :
    Polynomial (Polynomial (ZMod 2)) →ₐ[ZMod 2] Polynomial (ZMod 2)⟦X⟧ :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (Polynomial.C y * Polynomial.X))
    (Polynomial.C x * Polynomial.X) fun _ ↦ Commute.all _ _

private theorem degreeEval_coeff_coeff (x y : (ZMod 2)⟦X⟧) (n : ℕ)
    (g : Polynomial (Polynomial (ZMod 2))) :
    degreeEval (fun k l ↦ (g.coeff k).coeff l) n x y = (evalMul x y g).coeff n := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    simp only [Polynomial.coeff_add, degreeEval_add, map_add, h₁, h₂]
  | monomial k g =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, Polynomial.coeff_add, degreeEval_add, h₁, h₂]
    | monomial l a =>
      have h : evalMul x y (Polynomial.monomial k (Polynomial.monomial l a)) =
          Polynomial.C (a • (x ^ k * y ^ l)) * Polynomial.X ^ (k + l) := by
        simp only [evalMul, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial,
          RingHom.coe_coe, Polynomial.aeval_monomial, mul_pow, Algebra.smul_def, map_mul,
          map_pow, Polynomial.algebraMap_apply]
        ring
      rw [h, Polynomial.coeff_C_mul_X_pow, degreeEval]
      simp only [Polynomial.coeff_monomial]
      split_ifs with hn
      · rw [sum_eq_single (k, l)]
        · simp
        · rintro ⟨k', l'⟩ _ hne
          by_cases hk : k = k'
          · have hl : l ≠ l' := fun hl ↦ hne (by rw [hk, hl])
            simp [hk, Polynomial.coeff_monomial, hl]
          · simp [hk]
        · simp [hn]
      · refine sum_eq_zero fun kl hkl ↦ ?_
        rw [mem_antidiagonal] at hkl
        by_cases hk : k = kl.1
        · have hl : l ≠ kl.2 := by lia
          simp [hk, Polynomial.coeff_monomial, hl]
        · simp [hk]

/-- **Dickson invariants give Adem families**: the coefficients of a polynomial in `x + y` and
`x ^ 2 * y` form an Adem family, where `a k l` is the coefficient of `x ^ k * y ^ l`. Polynomials in
`x` and `y` are regarded as polynomials in `x` whose coefficients are polynomials in `y`. -/
theorem isAdemFamily_coeff_coeff_of_mem_adjoin {f : Polynomial (Polynomial (ZMod 2))}
    (hf : f ∈ Algebra.adjoin (ZMod 2)
      {Polynomial.X + Polynomial.C Polynomial.X, Polynomial.X ^ 2 * Polynomial.C Polynomial.X}) :
    IsAdemFamily fun k l ↦ (f.coeff k).coeff l := by
  refine isAdemFamily_of_isDicksonInvariant fun n x y x' y' h₁ h₂ ↦ ?_
  rw [degreeEval_coeff_coeff, degreeEval_coeff_coeff]
  refine congrArg (fun g ↦ g.coeff n)
    (AlgHom.adjoin_le_equalizer (evalMul x y) (evalMul x' y') ?_ hf)
  rintro _ (rfl | rfl)
  · simp [evalMul, ← add_mul, ← map_add, h₁]
  · have h := congrArg (fun z ↦ Polynomial.C z * Polynomial.X ^ 3) h₂
    simp only [map_mul, map_pow] at h
    simp only [evalMul, map_mul, map_pow, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.coe_coe, Polynomial.aeval_X]
    linear_combination h

private theorem isAdemFamily_dickson (p q : ℕ) : IsAdemFamily (dickson p q) :=
  isAdemFamily_of_isDicksonInvariant (isDicksonInvariant_dickson p q)

private theorem degreeEval_sub (a b : ℕ → ℕ → ZMod 2) (n : ℕ) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (fun i j ↦ a i j - b i j) n x y = degreeEval a n x y - degreeEval b n x y := by
  simp only [degreeEval, sub_smul, sum_sub_distrib]

/-- Adem families are invariant. The induction is on a bound `K` for the first indices `k` in degree
`n` with `a k (n - k) ≠ 0`. If `3 * K < 2 * n`, the Adem relation for `a K (n - K)` shows that it
vanishes. Otherwise a multiple of a family `dickson`, whose last nonzero entry is at `K`, is
subtracted from `a`. -/
private theorem isDicksonInvariant_of_isAdemFamily {n : ℕ} (K : ℕ) :
    ∀ {a : ℕ → ℕ → ZMod 2}, IsAdemFamily a → (∀ k l, k + l = n → K ≤ k → a k l = 0) →
      IsDicksonInvariant a n := by
  induction K with
  | zero =>
    intro a _ h x y x' y' _ _
    rw [degreeEval_eq_zero fun k l hkl ↦ h k l hkl (Nat.zero_le k),
      degreeEval_eq_zero fun k l hkl ↦ h k l hkl (Nat.zero_le k)]
  | succ K ih =>
    intro a ha h
    by_cases hKn : n < K
    · exact ih ha fun k l hkl hk ↦ by lia
    rw [not_lt] at hKn
    by_cases hK : 3 * K < 2 * n
    · refine ih ha fun k l hkl hk ↦ ?_
      rcases hk.eq_or_lt with rfl | hk
      · rw [ha K l (by lia)]
        refine sum_eq_zero fun c hc ↦ ?_
        rw [mem_range] at hc
        rw [h (K + l - c) c (by lia) (by lia), smul_zero]
      · exact h k l hkl hk
    · set d : ℕ → ℕ → ZMod 2 :=
        fun k l ↦ a K (n - K) * dickson (3 * K - 2 * n) (n - K) k l with hd
      have hd' : IsAdemFamily d :=
        (isAdemFamily_dickson _ _).map (AddMonoidHom.mulLeft (a K (n - K)))
      have hsub := ih (ha.sub hd') fun k l hkl hk ↦ by
        rcases hk.eq_or_lt with rfl | hk
        · obtain rfl : l = n - K := by lia
          rw [hd]
          dsimp only
          rw [dickson, ite_eq_left (by lia), show K - 2 * (n - K) = 3 * K - 2 * n by lia,
            Nat.choose_self, Nat.cast_one, mul_one, sub_self]
        · rw [h k l hkl hk, hd]
          dsimp only
          rw [dickson]
          split_ifs
          · rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, mul_zero, sub_zero]
          · rw [mul_zero, sub_zero]
      intro x y x' y' h₁ h₂
      have h₃ := hsub x y x' y' h₁ h₂
      have h₄ (x y : (ZMod 2)⟦X⟧) : degreeEval d n x y =
          a K (n - K) • degreeEval (dickson (3 * K - 2 * n) (n - K)) n x y := by
        simp only [hd, degreeEval, smul_sum, mul_smul]
      rw [degreeEval_sub, degreeEval_sub, h₄, h₄,
        isDicksonInvariant_dickson _ _ n x y x' y' h₁ h₂] at h₃
      exact sub_left_inj.1 h₃

private theorem isAdemFamily_iff_isDicksonInvariant {a : ℕ → ℕ → ZMod 2} :
    IsAdemFamily a ↔ ∀ n, IsDicksonInvariant a n :=
  ⟨fun ha n ↦ isDicksonInvariant_of_isAdemFamily (n + 1) ha fun k l hkl hk ↦ by lia,
    isAdemFamily_of_isDicksonInvariant⟩

/-- The coefficients of `x * ∑ a k l x ^ k y ^ l`. -/
private def shiftLeft (a : ℕ → ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | k + 1, l => a k l

/-- The coefficients of `y * ∑ a k l x ^ k y ^ l`. -/
private def shiftRight (a : ℕ → ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | _, 0 => 0
  | k, l + 1 => a k l

private theorem degreeEval_shiftLeft_succ (a : ℕ → ℕ → ZMod 2) (n : ℕ) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (shiftLeft a) (n + 1) x y = x * degreeEval a n x y := by
  simp only [degreeEval, Nat.sum_antidiagonal_succ, shiftLeft, zero_smul, zero_add, mul_sum,
    mul_smul_comm, pow_succ']
  simp only [mul_assoc]

private theorem degreeEval_shiftRight_succ (a : ℕ → ℕ → ZMod 2) (n : ℕ) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (shiftRight a) (n + 1) x y = y * degreeEval a n x y := by
  simp only [degreeEval, Nat.sum_antidiagonal_succ', shiftRight, zero_smul, zero_add, mul_sum,
    mul_smul_comm, pow_succ']
  simp only [mul_left_comm]

private theorem degreeEval_shiftLeft_zero (a : ℕ → ℕ → ZMod 2) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (shiftLeft a) 0 x y = 0 := by
  simp [degreeEval, shiftLeft]

private theorem degreeEval_shiftRight_zero (a : ℕ → ℕ → ZMod 2) (x y : (ZMod 2)⟦X⟧) :
    degreeEval (shiftRight a) 0 x y = 0 := by
  simp [degreeEval, shiftRight]

/-- The coefficient of `Sq^i Sq^j x^q` for a class `x` of degree one with `Sq^1 x = x^2`. -/
private def laurent (q : ℤ) (i j : ℕ) : ZMod 2 :=
  ((Ring.choose (q + j) i * Ring.choose q j : ℤ) : ZMod 2)

/-- The Cartan formula for `x^(q+1) = x^q * x`. -/
private theorem laurent_add_one (q : ℤ) (i j : ℕ) :
    laurent (q + 1) i j = laurent q i j + (shiftLeft (laurent q) i j + shiftRight (laurent q) i j) +
      shiftLeft (shiftLeft (shiftRight (laurent q))) i j := by
  have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  have h (t : ℤ) (k : ℕ) : ((Ring.choose (t + 1) (k + 1) : ℤ) : ZMod 2) =
      (Ring.choose t k : ℤ) + (Ring.choose t (k + 1) : ℤ) := by
    rw [Ring.choose_succ_succ, Int.cast_add]
  have e₁ (j : ℕ) : q + 1 + (j + 1 : ℕ) = q + j + 1 + 1 := by push_cast; ring
  have e₂ (j : ℕ) : q + (j + 1 : ℕ) = q + j + 1 := by push_cast; ring
  rcases j with - | j <;> rcases i with - | - | i <;>
    simp only [laurent, shiftLeft, shiftRight, Ring.choose_zero_right, Int.cast_mul, Int.cast_one,
      e₁, e₂, h, Nat.cast_zero, add_zero, zero_add, mul_one, one_mul]
  -- The case `j = 0`, `i = 0` is closed by `simp only`. Only the last two cases use `2 = 0`.
  · ring -- `j = 0`, `i = 1`
  · ring -- `j = 0`, `i ≥ 2`
  · ring -- `j ≥ 1`, `i = 0`
  · linear_combination ((Ring.choose q j : ℤ) : ZMod 2) * h2 -- `j ≥ 1`, `i = 1`
  · linear_combination ((Ring.choose q j : ℤ) : ZMod 2) *
      ((Ring.choose (q + j) (i + 1) : ℤ) : ZMod 2) * h2 -- `j ≥ 1`, `i ≥ 2`

/-- If the families `laurent q` are invariant in degrees less than `n`, the change of the value of
`laurent q` in degree `n` from `q` to `q + 1` is invariant. -/
private theorem degreeEval_laurent_add_one_sub {n : ℕ}
    (ih : ∀ m < n, ∀ q, IsDicksonInvariant (laurent q) m) (q : ℤ) {x y x' y' : (ZMod 2)⟦X⟧}
    (h₁ : x + y = x' + y') (h₂ : x ^ 2 * y = x' ^ 2 * y') :
    degreeEval (laurent (q + 1)) n x y - degreeEval (laurent q) n x y =
      degreeEval (laurent (q + 1)) n x' y' - degreeEval (laurent q) n x' y' := by
  have hstep (x y : (ZMod 2)⟦X⟧) : degreeEval (laurent (q + 1)) n x y -
      degreeEval (laurent q) n x y = degreeEval (shiftLeft (laurent q)) n x y +
        degreeEval (shiftRight (laurent q)) n x y +
          degreeEval (shiftLeft (shiftLeft (shiftRight (laurent q)))) n x y := by
    rw [funext₂ (laurent_add_one q), degreeEval_add, degreeEval_add, degreeEval_add]
    ring
  rw [hstep, hstep]
  congr 1
  · rcases n with - | n
    · simp only [degreeEval_shiftLeft_zero, degreeEval_shiftRight_zero]
    · rw [degreeEval_shiftLeft_succ, degreeEval_shiftRight_succ, degreeEval_shiftLeft_succ,
        degreeEval_shiftRight_succ, ← add_mul, ← add_mul, h₁,
        ih n (Nat.lt_succ_self n) q x y x' y' h₁ h₂]
  · rcases n with - | - | - | n <;>
      simp only [degreeEval_shiftLeft_succ, degreeEval_shiftRight_succ,
        degreeEval_shiftLeft_zero, degreeEval_shiftRight_zero, mul_zero, zero_add]
    rw [ih n (by lia) q x y x' y' h₁ h₂]
    linear_combination degreeEval (laurent q) n x' y' * h₂

private theorem isDicksonInvariant_laurent (n : ℕ) : ∀ q, IsDicksonInvariant (laurent q) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q
    induction q using Int.induction_on with
    | zero =>
      intro x y x' y' _ _
      have h (x y : (ZMod 2)⟦X⟧) : degreeEval (laurent 0) n x y = if n = 0 then 1 else 0 := by
        split_ifs with hn
        · simp [hn, degreeEval, laurent]
        · refine degreeEval_eq_zero (fun k l hkl ↦ ?_) x y
          rcases l with - | l
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by lia)
            simp [laurent]
          · simp [laurent]
      rw [h, h]
    | succ q hq =>
      intro x y x' y' h₁ h₂
      have := degreeEval_laurent_add_one_sub ih q h₁ h₂
      rwa [hq x y x' y' h₁ h₂, sub_left_inj] at this
    | pred q hq =>
      intro x y x' y' h₁ h₂
      have := degreeEval_laurent_add_one_sub ih (-q - 1) h₁ h₂
      rwa [sub_add_cancel, hq x y x' y' h₁ h₂, sub_right_inj] at this

/-- The polynomials of a family given by the Cartan formula are sums of products. -/
private theorem degreeEval_convolution (a b : ℕ → ℕ → ℕ → ZMod 2) (n : ℕ)
    (x y : (ZMod 2)⟦X⟧) :
    degreeEval (fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
        a (ii.1 + jj.1) ii.1 jj.1 * b (ii.1 + jj.1) ii.2 jj.2) n x y =
      ∑ ee ∈ antidiagonal n, degreeEval (a ee.1) ee.1 x y * degreeEval (b ee.1) ee.2 x y := by
  simp only [degreeEval, sum_smul, sum_mul_sum, sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨(p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2),
      ⟨(p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)⟩⟩)
    (fun p _ ↦ ⟨(p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2),
      ⟨(p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    lia
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    lia
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2.1, h.2.2]
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2.1, h.2.2]
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2.1, ← h.2.2, smul_mul_smul_comm, pow_add]
    congr 1
    ring

/-- Adem families in an `𝔽₂`-vector space are detected by linear functionals. -/
private theorem isAdemFamily_iff_dual {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {a : ℕ → ℕ → M} :
    IsAdemFamily a ↔ ∀ φ : M →ₗ[ZMod 2] ZMod 2, IsAdemFamily fun i j ↦ φ (a i j) := by
  refine ⟨fun ha φ ↦ ha.map φ.toAddMonoidHom, fun ha i j hij ↦ ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
  intro φ
  have h := ha φ i j hij
  dsimp only at h
  simp only [map_sub, map_sum, map_nsmul, h, sub_self]

/-- **The Adem relations with arbitrary parameters.** For an Adem family `a` in an `𝔽₂`-vector
space, a degree `n`, an integer `r` and a natural number `s`,
`∑_{k + l = n} (r - l choose s - k) a k l = ∑_{k + l = n} (r - l choose s - 2 l) a k l`,
where binomial coefficients with a negative lower argument are zero. -/
theorem IsAdemFamily.sum_antidiagonal_choose_smul_eq {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {a : ℕ → ℕ → M} (ha : IsAdemFamily a) (n s : ℕ) (r : ℤ) :
    ∑ kl ∈ antidiagonal n,
        (if kl.1 ≤ s then Ring.choose (r - kl.2) (s - kl.1) else 0) • a kl.1 kl.2 =
      ∑ kl ∈ antidiagonal n,
        (if 2 * kl.2 ≤ s then Ring.choose (r - kl.2) (s - 2 * kl.2) else 0) • a kl.1 kl.2 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
  intro φ
  have h := (isAdemFamily_iff_isDicksonInvariant.1
    (isAdemFamily_iff_dual.1 ha φ) n).sum_antidiagonal_choose_smul_eq r s
  simp only [map_sub, map_sum, map_zsmul, h, sub_self]

/-- **The Cartan formula preserves the Adem relations.** Let `b e` be an Adem family for every `e`,
in the place of `Sq^k Sq^l y_e`, and let `x` be a class of degree one, with
`Sq^i x^q = (q choose i) x^(q + i)` for every integer `q`. The coefficient of `x^m` in
`Sq^k Sq^l (∑_e x^(m - e) ⊗ y_e)`, computed by the Cartan formula, is an Adem family. -/
theorem isAdemFamily_sum_antidiagonal_choose_mul_choose_smul {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {b : ℕ → ℕ → ℕ → M} (hb : ∀ e, IsAdemFamily (b e)) (m : ℤ) :
    IsAdemFamily fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
      (Ring.choose (m - (ii.1 : ℕ)) ii.1 * Ring.choose (m - (ii.1 : ℕ) - (jj.1 : ℕ)) jj.1) •
        b (ii.1 + jj.1) ii.2 jj.2 := by
  rw [isAdemFamily_iff_dual]
  intro φ
  rw [isAdemFamily_iff_isDicksonInvariant]
  intro n x y x' y' h₁ h₂
  have h : (fun k l ↦ φ (∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
      (Ring.choose (m - (ii.1 : ℕ)) ii.1 * Ring.choose (m - (ii.1 : ℕ) - (jj.1 : ℕ)) jj.1) •
        b (ii.1 + jj.1) ii.2 jj.2)) = fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
        laurent (m - (ii.1 + jj.1 : ℕ)) ii.1 jj.1 * φ (b (ii.1 + jj.1) ii.2 jj.2) := by
    funext k l
    simp only [map_sum, map_zsmul]
    refine sum_congr rfl fun ii _ ↦ sum_congr rfl fun jj _ ↦ ?_
    rw [laurent, ← Int.cast_smul_eq_zsmul (ZMod 2), smul_eq_mul]
    congr 4 <;> push_cast <;> ring
  rw [h, degreeEval_convolution (fun e ↦ laurent (m - e)) (fun e k l ↦ φ (b e k l)),
    degreeEval_convolution (fun e ↦ laurent (m - e)) (fun e k l ↦ φ (b e k l))]
  refine sum_congr rfl fun ee _ ↦ ?_
  rw [isDicksonInvariant_laurent _ _ x y x' y' h₁ h₂,
    isAdemFamily_iff_isDicksonInvariant.1 (isAdemFamily_iff_dual.1 (hb ee.1) φ) _ x y x' y' h₁ h₂]

end TauCeti
