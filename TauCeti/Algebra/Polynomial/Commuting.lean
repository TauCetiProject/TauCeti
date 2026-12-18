/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.RingTheory.Polynomial.Chebyshev.Pell

/-!
# Polynomials commuting with `xⁿ`, with `Tₙ` and with a quadratic

Two polynomials `f` and `g` commute if `f ∘ g = g ∘ f`. This file determines the polynomials
that commute with `xⁿ` and with the Chebyshev polynomial `Tₙ`, `n ≥ 2`, shows that at most one
polynomial of each positive degree commutes with a given quadratic, and deduces that a sequence
`(pⱼ)_{j ≥ 1}` of pairwise commuting polynomials with `deg pⱼ = j` is conjugate, by one linear
polynomial `ℓ`, to `(xʲ)` or to `(Tⱼ)`. Conjugacy is written `ℓ ∘ pⱼ = xʲ ∘ ℓ`, which avoids the
inverse of `ℓ`.

The commutants of `xⁿ` and `Tₙ` are determined over every integral domain of characteristic
zero: a polynomial `g` of degree `k ≥ 1` commuting with `xⁿ` is `ε xᵏ` with `εⁿ⁻¹ = 1`, because
`x g' - k g` has degree below `k` and is forced to vanish by comparing degrees in
`(x g' - k g) ∘ xⁿ · g = g ∘ xⁿ · (x g' - k g)`. A polynomial commuting with `Tₙ` satisfies the
differential Pell equation of `Tₖ` by the same comparison, hence is `±Tₖ`
(`Polynomial.Chebyshev.eq_T_or_eq_neg_T_of_one_sub_X_sq_mul_derivative_sq_eq`), and `-Tₖ`
commutes with `Tₙ` exactly for odd `n`. Over a field with `2 ≠ 0` a quadratic is conjugate to
`x² + c` (over a domain we pass to its field of fractions); two commuting polynomials of degree
`k` differ by `r` with `r ∘ (x² + c) = r (p + q)`, which is impossible by degrees unless `r = 0`.
For chains, a cubic commuting with `x² + c` forces `c = 0` or `c = -2`, and `x² - 2` is conjugate
to `T₂ = 2x² - 1` by `x ↦ 2x`.

## Main results

* `Polynomial.comp_X_pow_eq_iff`: the commutant of `xⁿ`.
* `Polynomial.comp_chebyshev_T_eq_iff`: the commutant of `Tₙ`.
* `Polynomial.eq_of_comp_comm_of_natDegree_eq_two`: at most one polynomial of each positive degree
  commutes with a given quadratic, over an integral domain with `2 ≠ 0`.
* `Polynomial.exists_chain_eq`: chains of commuting polynomials are conjugate to `(xʲ)` or `(Tⱼ)`.
* `Polynomial.eq_C_mul_X_pow_of_comp_X_pow`: a solution `g` of `g(xⁿ) = g(x)ⁿ`, `n ≥ 2`, is a
  monomial.
* `Polynomial.exists_comp_eq_X_sq_add_C_comp`: over a field with `2 ≠ 0`, every quadratic is
  conjugate to some `x² + c` by an invertible linear polynomial.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Theorems 4.1–4.4, pp. 193–196,
  stated there over `ℝ`.

The proofs are adapted from B. Braams, `lean-POLY`, `POLY/Composition/Commuting.lean`
<https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

section Conj

variable {l m : R[X]}

/-- Conjugation by an invertible linear polynomial respects composition. -/
private theorem conj_comp_conj (hml : m.comp l = X) (f g : R[X]) :
    ((l.comp f).comp m).comp ((l.comp g).comp m) = (l.comp (f.comp g)).comp m := by
  simp only [comp_assoc]
  rw [← comp_assoc m l, hml, X_comp]

/-- The conjugate `ℓ ∘ f ∘ ℓ⁻¹` satisfies `(ℓ ∘ f ∘ ℓ⁻¹) ∘ ℓ = ℓ ∘ f`. -/
private theorem conj_comp_self (hml : m.comp l = X) (f : R[X]) :
    ((l.comp f).comp m).comp l = l.comp f := by
  rw [comp_assoc, hml, comp_X]

/-- Conjugation by an invertible linear polynomial is injective. -/
private theorem conj_injective (hml : m.comp l = X) {f g : R[X]}
    (h : (l.comp f).comp m = (l.comp g).comp m) : f = g := by
  have h' := congrArg (fun p ↦ m.comp (p.comp l)) h
  simpa only [conj_comp_self hml, ← comp_assoc, hml, X_comp] using h'

end Conj

/-- `Tⱼ` commutes with `T₂ = 2x² - 1`. -/
private theorem chebyshev_T_comp_comm (j : ℕ) :
    (Chebyshev.T R j).comp (C (2 : R) * X ^ 2 + C (-1 : R)) =
      (C (2 : R) * X ^ 2 + C (-1 : R)).comp (Chebyshev.T R j) := by
  have h2 : C (2 : R) * X ^ 2 + C (-1 : R) = Chebyshev.T R (2 : ℕ) := by
    rw [Nat.cast_ofNat, Chebyshev.T_two, map_neg, C_1, map_ofNat, sub_eq_add_neg]
  rw [h2, ← Chebyshev.T_mul, ← Chebyshev.T_mul, mul_comm]

/-- For `g` of degree `k ≥ 1`, the defect `(1 - x²) g'² - k² (1 - g²)` of the differential Pell
equation has degree below `2k`: the coefficients of `x^(2k)` cancel. -/
private theorem natDegree_one_sub_X_sq_mul_derivative_sq_sub_lt {k : ℕ} (hk : 1 ≤ k) {g : R[X]}
    (hg : g.natDegree = k) :
    ((1 - X ^ 2) * derivative g ^ 2 - (k : R[X]) ^ 2 * (1 - g ^ 2)).natDegree < 2 * k := by
  set ψ := (1 - X ^ 2) * derivative g ^ 2 - (k : R[X]) ^ 2 * (1 - g ^ 2) with hψ
  have hg' : (derivative g).natDegree ≤ k - 1 := (natDegree_derivative_le g).trans (by omega)
  have hk2 : (k : R[X]) ^ 2 = C ((k : R) ^ 2) := by simp
  have hle : ψ.natDegree ≤ 2 * k := by
    rw [hψ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 - X ^ 2 : R[X]).natDegree ≤ 2 := by compute_degree
      have h2 := natDegree_pow_le_of_le 2 hg'
      omega
    · rw [hk2]
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · rw [natDegree_one]; omega
      · exact (natDegree_pow_le_of_le 2 hg.le).trans (by omega)
  have hcoeff : ψ.coeff (2 * k) = 0 := by
    have e1 : (derivative g ^ 2).coeff (2 * k) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le 2 hg').trans_lt (by omega))
    have e2 : (derivative g ^ 2).coeff (2 * k - 2) = ((k : R) * g.coeff k) ^ 2 := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega, coeff_pow_of_natDegree_le hg', coeff_derivative,
        Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      ring
    have e3 : (g ^ 2).coeff (2 * k) = g.coeff k ^ 2 := by
      rw [coeff_pow_of_natDegree_le hg.le]
    rw [hψ, hk2, coeff_sub, coeff_C_mul, sub_mul, one_mul, coeff_sub, coeff_sub, coeff_one,
      ite_eq_right (by omega), e1, coeff_X_pow_mul', ite_eq_left (by omega), e2, e3]
    ring
  refine lt_of_le_of_ne hle fun he ↦ ?_
  have hψ0 : ψ = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, he, hcoeff])
  rw [hψ0, natDegree_zero] at he
  omega

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Conjugation by an invertible linear polynomial preserves the degree. -/
private theorem natDegree_conj {l m : R[X]} (hlm : l.comp m = X) (f : R[X]) :
    ((l.comp f).comp m).natDegree = f.natDegree := by
  have h := congrArg natDegree hlm
  rw [natDegree_comp, natDegree_X] at h
  rw [natDegree_comp, natDegree_comp, Nat.eq_one_of_mul_eq_one_right h,
    Nat.eq_one_of_mul_eq_one_left h, one_mul, mul_one]

/-- **Degree comparison.** If `ψ(T) B = ψ B(T)` with `deg T ≥ 2`, `B ≠ 0` and `ψ ≠ 0`, then
`deg ψ = deg B`: the two sides have degrees `deg ψ · deg T + deg B` and `deg ψ + deg B · deg T`. -/
private theorem natDegree_eq_of_comp_mul_eq {T B ψ : R[X]} (hT : 2 ≤ T.natDegree) (hB : B ≠ 0)
    (hψ : ψ ≠ 0) (h : ψ.comp T * B = ψ * B.comp T) : ψ.natDegree = B.natDegree := by
  have e := congrArg natDegree h
  have hc {p : R[X]} (hp : p ≠ 0) : p.comp T ≠ 0 := fun h0 ↦
    hp (comp_right_cancel (h0.trans zero_comp.symm) (by omega))
  rw [natDegree_mul (hc hψ) hB, natDegree_mul hψ (hc hB),
    natDegree_comp, natDegree_comp] at e
  rcases lt_trichotomy ψ.natDegree B.natDegree with hl | hl | hl
  · nlinarith
  · exact hl
  · nlinarith

/-- The leading coefficient of a polynomial commuting with `α x² + c`. -/
private theorem leadingCoeff_of_comp_comm {α c : R} (hα : α ≠ 0) {P : R[X]}
    (hP : 1 ≤ P.natDegree) (h : P.comp (C α * X ^ 2 + C c) = (C α * X ^ 2 + C c).comp P) :
    P.leadingCoeff = α ^ (P.natDegree - 1) := by
  have hq : (C α * X ^ 2 + C c).natDegree = 2 := by compute_degree!
  have hql : (C α * X ^ 2 + C c).leadingCoeff = α := by
    rw [leadingCoeff, hq]; simp
  have e := congrArg leadingCoeff h
  rw [leadingCoeff_comp (by omega), leadingCoeff_comp (by omega), hq, hql] at e
  have hP0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hP)
  obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  rw [hk, pow_succ] at e
  have : P.leadingCoeff * (α * (α ^ k - P.leadingCoeff)) = 0 := by linear_combination e
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hP0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hα
    · exact (sub_eq_zero.mp h1).symm

/-- Two polynomials of the same positive degree that commute with `α x² + c`, `α ≠ 0`, are equal,
when `2 ≠ 0`. -/
private theorem eq_of_comp_comm (h2 : (2 : R) ≠ 0) {α c : R} (hα : α ≠ 0) {P P' : R[X]}
    (hd : P.natDegree = P'.natDegree)
    (hP : 1 ≤ P.natDegree) (h : P.comp (C α * X ^ 2 + C c) = (C α * X ^ 2 + C c).comp P)
    (h' : P'.comp (C α * X ^ 2 + C c) = (C α * X ^ 2 + C c).comp P') : P = P' := by
  by_contra hne
  set d := P - P'
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hl : P.leadingCoeff = P'.leadingCoeff := by
    rw [leadingCoeff_of_comp_comm hα hP h, leadingCoeff_of_comp_comm hα (hd ▸ hP) h', hd]
  have hlt : d.natDegree < P.natDegree := by
    refine natDegree_lt_natDegree hd0 (degree_sub_lt_left ?_ hP0 hl)
    rw [degree_eq_natDegree hP0, degree_eq_natDegree (by rintro rfl; simp at hd; omega), hd]
  have hsum : (P + P').natDegree = P.natDegree := by
    have : P + P' = C 2 * P - d := by simp only [d, map_ofNat]; ring
    rw [this, natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_C_mul h2]),
      natDegree_C_mul h2]
  have hsum0 : P + P' ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hsum; omega
  -- `d ∘ (α x² + c) = α d (P + P')` has degree `2 deg d` on the left and `deg d + deg P` on the
  -- right.
  have key : d.comp (C α * X ^ 2 + C c) = C α * (d * (P + P')) := by
    simp only [d, sub_comp, h, h', add_comp, mul_comp, C_comp, X_pow_comp]
    ring
  have hq : (C α * X ^ 2 + C c).natDegree = 2 := by compute_degree!
  have e := congrArg natDegree key
  rw [natDegree_comp, natDegree_C_mul hα, natDegree_mul hd0 hsum0, hsum, hq] at e
  omega

variable [CharZero R]

/-- If `g(xⁿ) = g(x)ⁿ`, then `φ = x g' - k g` satisfies `φ(xⁿ) g = g(xⁿ) φ`. -/
private theorem euler_comp_X_pow_mul {n k : ℕ} (hn : n ≠ 0) {g : R[X]}
    (h : g.comp (X ^ n) = g ^ n) : (X * derivative g - C (k : R) * g).comp (X ^ n) * g =
      g.comp (X ^ n) * (X * derivative g - C (k : R) * g) := by
  have hd := congrArg derivative h
  rw [derivative_comp, derivative_X_pow, derivative_pow] at hd
  have hn' : (C (n : R)) ≠ 0 := by simpa using hn
  have key : X ^ (n - 1) * (derivative g).comp (X ^ n) = g ^ (n - 1) * derivative g := by
    apply mul_left_cancel₀ hn'
    linear_combination hd
  have hXn : (X : R[X]) ^ n = X * X ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hgn : g ^ n = g * g ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  simp only [sub_comp, mul_comp, X_comp, C_comp]
  rw [h]
  linear_combination X * g * key + ((derivative g).comp (X ^ n) * g) * hXn -
    (X * derivative g) * hgn

/-- A solution `g` of degree `k` of `g(xⁿ) = g(x)ⁿ`, `n ≥ 2`, is the monomial `g_k xᵏ`. -/
theorem eq_C_mul_X_pow_of_comp_X_pow {n k : ℕ} (hn : 2 ≤ n) {g : R[X]}
    (hg : g.natDegree = k) (h : g.comp (X ^ n) = g ^ n) : g = C (g.coeff k) * X ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, mul_one]
    exact eq_C_of_natDegree_eq_zero hg
  set φ := X * derivative g - C (k : R) * g with hφ
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
  -- `φ` has degree below `k` and satisfies `φ(xⁿ) g = g(xⁿ) φ`, so it vanishes.
  have hφ0 : φ = 0 := by
    by_contra hφ0
    have hle : φ.natDegree ≤ k := by
      rw [hφ]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hg.le))
      refine (natDegree_mul_le).trans ?_
      have := natDegree_derivative_le g
      rw [natDegree_X]
      omega
    have hk' : φ.coeff k = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [hφ, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
      push_cast
      ring
    have hlt : φ.natDegree < k := lt_of_le_of_ne hle fun he ↦ hφ0 (by
      rw [← leadingCoeff_eq_zero, leadingCoeff, he, hk'])
    have e := congrArg natDegree (euler_comp_X_pow_mul (k := k) (by omega) h)
    have hc {p : R[X]} (hp : p ≠ 0) : p.comp (X ^ n) ≠ 0 := fun h0 ↦
      hp (comp_right_cancel (h0.trans zero_comp.symm) (by simp; omega))
    rw [← hφ, natDegree_mul (hc hφ0) hg0, natDegree_mul (hc hg0) hφ0,
      natDegree_comp, natDegree_comp, natDegree_X_pow, hg] at e
    have : φ.natDegree * n + k ≠ k * n + φ.natDegree := by nlinarith
    exact this e
  ext i
  have hi := congrArg (fun p ↦ p.coeff i) hφ0
  rw [coeff_C_mul_X_pow]
  split_ifs with hik
  · rw [hik]
  rcases i with _ | j
  · simp only [hφ, coeff_sub, mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub, coeff_C_zero,
      coeff_zero, neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero] at hi
    exact hi.resolve_left (by omega)
  · simp only [hφ, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_zero] at hi
    have : ((j : R) + 1 - k) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hik
    exact (mul_eq_zero.mp (by linear_combination hi)).resolve_right this

/-- **The commutant of `xⁿ`.** Over an integral domain of characteristic zero, for `n ≥ 2`, a
polynomial `g` of degree `k ≥ 1` commutes with `xⁿ` exactly when `g = ε xᵏ` with `εⁿ⁻¹ = 1`. -/
theorem comp_X_pow_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : R[X]}
    (hg : g.natDegree = k) :
    g.comp (X ^ n) = (X ^ n).comp g ↔ ∃ ε : R, ε ^ (n - 1) = 1 ∧ g = C ε * X ^ k := by
  have hεn {ε : R} (hε : ε ^ (n - 1) = 1) : ε ^ n = ε := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, hε, one_mul]
  constructor
  · intro h
    rw [X_pow_comp] at h
    have hgk := eq_C_mul_X_pow_of_comp_X_pow hn hg h
    have ha : g.coeff k ≠ 0 := by
      rw [← hg, coeff_natDegree, Ne, leadingCoeff_eq_zero]
      rintro rfl
      simp at hg
      omega
    refine ⟨g.coeff k, ?_, hgk⟩
    rw [hgk] at h
    have e := congrArg (fun p ↦ p.coeff (n * k)) h
    simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_pow, ← C_pow,
      coeff_C_mul_X_pow, mul_comm k n, ↓reduceIte] at e
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ] at e
    exact (mul_eq_right₀ ha).mp e.symm
  · rintro ⟨ε, hε, rfl⟩
    simp only [pow_comp, X_comp, mul_comp, C_comp, mul_pow, ← C_pow, hεn hε, ← pow_mul,
      mul_comm k n]

/-- A polynomial `g` of degree `k` commuting with `Tₙ`, `n ≥ 2`, satisfies the differential
Pell equation `(1 - x²) g'² = k² (1 - g²)` of `Tₖ`. -/
private theorem one_sub_X_sq_mul_derivative_sq_eq_of_comp_chebyshev_T_eq {n k : ℕ} (hn : 2 ≤ n)
    {g : R[X]} (hg : g.natDegree = k)
    (h : g.comp (Chebyshev.T R n) = (Chebyshev.T R n).comp g) :
    (1 - X ^ 2) * derivative g ^ 2 = (k : R[X]) ^ 2 * (1 - g ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [derivative_of_natDegree_zero hg]
  set T := Chebyshev.T R n with hT
  have P1 := Chebyshev.one_sub_X_sq_mul_derivative_T_sq (R := R) n
  push_cast at P1
  rw [← hT] at P1
  have P2 := congrArg (fun p ↦ p.comp g) P1
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, natCast_comp] at P2
  have D := congrArg derivative h
  rw [derivative_comp, derivative_comp] at D
  set ψ := (1 - X ^ 2) * derivative g ^ 2 - (k : R[X]) ^ 2 * (1 - g ^ 2) with hψ
  set B := 1 - g ^ 2 with hB
  -- The defect `ψ` of the Pell equation satisfies `ψ(T) B = ψ B(T)`.
  have key : ψ.comp T * B = ψ * B.comp T := by
    have hn0 : ((n : R[X]) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
    apply mul_left_cancel₀ hn0
    simp only [hψ, hB, mul_comp, sub_comp, one_comp, pow_comp, X_comp, natCast_comp]
    linear_combination (-(derivative g).comp T ^ 2 * B) * P1 +
      ((1 - X ^ 2) * B * (derivative T * (derivative g).comp T +
        derivative g * (derivative T).comp g)) * D + ((1 - X ^ 2) * derivative g ^ 2) * P2 +
      ((1 - X ^ 2) * (n : R[X]) ^ 2 * derivative g ^ 2 * (g.comp T + T.comp g)) * h
  have hg2 : (g ^ 2).natDegree = 2 * k := by rw [natDegree_pow, hg, mul_comm]
  have hBdeg : B.natDegree = 2 * k := by
    rw [hB, natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, hg2]; omega), hg2]
  have hB0 : B ≠ 0 := by rintro hB0; rw [hB0, natDegree_zero] at hBdeg; omega
  rw [← sub_eq_zero, ← hψ]
  by_contra hψ0
  have hdeg := natDegree_eq_of_comp_mul_eq (by rw [hT, Chebyshev.natDegree_T]; simpa) hB0 hψ0 key
  have := natDegree_one_sub_X_sq_mul_derivative_sq_sub_lt hk hg
  rw [← hψ] at this
  omega

/-- **The commutant of `Tₙ`.** Over an integral domain of characteristic zero, for `n ≥ 2`, a
polynomial `g` of degree `k ≥ 1` commutes with the Chebyshev polynomial `Tₙ` exactly when
`g = Tₖ`, or `n` is odd and `g = -Tₖ`. -/
theorem comp_chebyshev_T_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : R[X]}
    (hg : g.natDegree = k) :
    g.comp (Chebyshev.T R n) = (Chebyshev.T R n).comp g ↔
      g = Chebyshev.T R k ∨ (Odd n ∧ g = -Chebyshev.T R k) := by
  have hTkn : (Chebyshev.T R n).comp (Chebyshev.T R k) = Chebyshev.T R (k * n) := by
    rw [mul_comm (k : ℤ), Chebyshev.T_mul]
  have hTnk : (Chebyshev.T R k).comp (Chebyshev.T R n) = Chebyshev.T R (k * n) := by
    rw [Chebyshev.T_mul]
  have hneg : (Chebyshev.T R n).comp (-Chebyshev.T R k) =
      (-1) ^ n * Chebyshev.T R (k * n) := by
    rw [show -Chebyshev.T R k = (-X).comp (Chebyshev.T R k) by rw [neg_comp, X_comp],
      ← comp_assoc, Chebyshev.T_comp_neg_X, mul_comp, hTkn, Int.cast_negOnePow_natCast, pow_comp,
      neg_comp, one_comp]
  constructor
  · intro h
    rcases Chebyshev.eq_T_or_eq_neg_T_of_one_sub_X_sq_mul_derivative_sq_eq hk hg
      (one_sub_X_sq_mul_derivative_sq_eq_of_comp_chebyshev_T_eq hn hg h) with h1 | h1
    · exact Or.inl h1
    · right
      refine ⟨Nat.not_even_iff_odd.mp fun he ↦ ?_, h1⟩
      rw [h1, hneg, neg_comp, hTnk, he.neg_one_pow, one_mul, neg_eq_self] at h
      have := Chebyshev.natDegree_T R ((k : ℤ) * n)
      rw [h, natDegree_zero, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      have : 0 < k * n := Nat.mul_pos (by omega) (by omega)
      omega
  · rintro (rfl | ⟨hn, rfl⟩)
    · rw [hTkn, hTnk]
    · rw [hneg, neg_comp, hTnk, hn.neg_one_pow, neg_one_mul]

/-- A cubic commutes with `x² + c` only if `c = 0` or `c = -2`. -/
private theorem eq_zero_or_eq_neg_two_of_comp_comm {c : R} {P : R[X]}
    (hP : P.natDegree = 3) (h : P.comp (X ^ 2 + C c) = (X ^ 2 + C c).comp P) :
    c = 0 ∨ c = -2 := by
  have h1 : P.comp (C 1 * X ^ 2 + C c) = (C 1 * X ^ 2 + C c).comp P := by
    rwa [C_1, one_mul]
  have hl := leadingCoeff_of_comp_comm one_ne_zero (by omega) h1
  rw [one_pow, leadingCoeff, hP] at hl
  set a := P.coeff 2
  set b := P.coeff 1
  set e := P.coeff 0
  have hPe : P = X ^ 3 + C a * X ^ 2 + C b * X + C e := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow P, hP]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl, C_1, pow_zero, pow_one, a, b, e]
    ring
  have key : P.comp (X ^ 2 + C c) - (X ^ 2 + C c).comp P = C (-2 * a) * X ^ 5 +
      C (3 * c + a - a ^ 2 - 2 * b) * X ^ 4 + C (-(2 * e + 2 * a * b)) * X ^ 3 +
      C (3 * c ^ 2 + 2 * a * c + b - b ^ 2 - 2 * a * e) * X ^ 2 + C (-2 * b * e) * X +
      C (c ^ 3 + a * c ^ 2 + b * c + e - e ^ 2 - c) := by
    rw [hPe]
    simp only [add_comp, mul_comp, C_comp, X_pow_comp, X_comp, map_add, map_sub, map_mul, map_neg,
      map_pow, map_ofNat]
    ring
  rw [h, sub_self] at key
  have c5 := congrArg (fun p : R[X] ↦ p.coeff 5) key
  have c4 := congrArg (fun p : R[X] ↦ p.coeff 4) key
  have c2 := congrArg (fun p : R[X] ↦ p.coeff 2) key
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c5 c4 c2
  norm_num at c5 c4 c2
  have hc : 6 * (c * (c + 2)) = 0 := by
    rw [c5] at c4 c2
    linear_combination (-8 : R) * c2 + (4 * b - 4 + 6 * c) * c4
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by norm_num)) with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (eq_neg_of_add_eq_zero_left h0)

end Domain

section Field

variable {K : Type*} [Field K]

/-- **Normal form of a quadratic.** Over a field with `2 ≠ 0`, every quadratic `p` is conjugate to
some `x² + c`: there are mutually inverse linear polynomials `ℓ` and `m` with
`ℓ ∘ p = (x² + c) ∘ ℓ`. -/
theorem exists_comp_eq_X_sq_add_C_comp (h2 : (2 : K) ≠ 0) {p : K[X]} (hp : p.natDegree = 2) :
    ∃ l m : K[X], ∃ c : K, l.natDegree = 1 ∧ l.comp m = X ∧ m.comp l = X ∧
      l.comp p = (X ^ 2 + C c).comp l := by
  set a := p.coeff 2
  set β := p.coeff 1 / 2
  set e := p.coeff 0
  have ha : a ≠ 0 := by
    simp only [a, ← hp, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hp
  have hpe : p = C a * X ^ 2 + C (2 * β) * X + C e := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p, hp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, a, β, e,
      mul_div_cancel₀ _ h2]
    ring
  refine ⟨C a * X + C β, C a⁻¹ * (X - C β), a * e + β - β ^ 2, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_add_C, natDegree_C_mul_X _ ha]
  · simp only [add_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1,
      one_mul, sub_add_cancel]
  · simp only [mul_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ ha, C_1, one_mul]
  · rw [hpe, add_comp (p := X ^ 2), C_comp]
    simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp, map_add, map_sub, map_mul, map_pow,
      map_ofNat]
    ring

/-- The chain lemma in the normalized case `p₂ = x² + c`. -/
private theorem exists_chain_eq_of_comp_eq [CharZero K] {P : ℕ → K[X]} {c : K}
    (hdeg : ∀ j, 1 ≤ j → (P j).natDegree = j)
    (hcomm : ∀ j, 1 ≤ j → (P j).comp (X ^ 2 + C c) = (X ^ 2 + C c).comp (P j)) :
    ∃ l : K[X], l.natDegree = 1 ∧
      ((∀ j, 1 ≤ j → l.comp (P j) = (X ^ j).comp l) ∨
        ∀ j, 1 ≤ j → l.comp (P j) = (Chebyshev.T K j).comp l) := by
  have hcomm1 : ∀ j, 1 ≤ j →
      (P j).comp (C 1 * X ^ 2 + C c) = (C 1 * X ^ 2 + C c).comp (P j) := by
    simpa only [C_1, one_mul] using hcomm
  rcases eq_zero_or_eq_neg_two_of_comp_comm (hdeg 3 (by norm_num)) (hcomm 3 (by norm_num))
    with rfl | rfl
  · refine ⟨X, natDegree_X, Or.inl fun j hj ↦ ?_⟩
    have hXj : (X ^ j : K[X]).comp (C (1 : K) * X ^ 2 + C (0 : K)) =
        (C (1 : K) * X ^ 2 + C (0 : K)).comp (X ^ j) := by
      simp only [C_1, C_0, one_mul, add_zero, X_pow_comp, ← pow_mul, mul_comm]
    rw [X_comp, comp_X, eq_of_comp_comm two_ne_zero one_ne_zero
      (by rw [hdeg j hj, natDegree_X_pow]) (by rw [hdeg j hj]; exact hj) (hcomm1 j hj) hXj]
  · -- `x ↦ 2x` conjugates `x² - 2` to `T₂ = 2x² - 1`.
    set L : K[X] := C 2⁻¹ * X
    set L' : K[X] := C 2 * X
    have hLL' : L.comp L' = X := by
      simp only [L, L', mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ (two_ne_zero (α := K)), C_1, one_mul]
    have hL'L : L'.comp L = X := by
      simp only [L, L', mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ (two_ne_zero (α := K)), C_1, one_mul]
    have hL : L.natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero two_ne_zero)
    have hq : (L.comp (X ^ 2 + C (-2))).comp L' = C (2 : K) * X ^ 2 + C (-1 : K) := by
      simp only [L, L', mul_comp, C_comp, X_comp, add_comp, X_pow_comp, mul_pow, ← C_pow, mul_add,
        ← mul_assoc, ← C_mul]
      norm_num
    refine ⟨L, hL, Or.inr fun j hj ↦ ?_⟩
    have hR : ((L.comp (P j)).comp L').comp (C (2 : K) * X ^ 2 + C (-1 : K)) =
        (C (2 : K) * X ^ 2 + C (-1 : K)).comp ((L.comp (P j)).comp L') := by
      rw [← hq, conj_comp_conj hL'L, conj_comp_conj hL'L, hcomm j hj]
    have hT := eq_of_comp_comm two_ne_zero two_ne_zero (by
      rw [natDegree_conj hLL', hdeg j hj, Chebyshev.natDegree_T, Int.natAbs_natCast])
      (by rw [natDegree_conj hLL', hdeg j hj]; exact hj) hR (chebyshev_T_comp_comm j)
    rw [← hT, conj_comp_self hL'L]

/-- **Chains of commuting polynomials.** If `(pⱼ)_{j ≥ 1}` are pairwise commuting polynomials over
a field of characteristic zero with `deg pⱼ = j`, then for some linear `ℓ` either `ℓ ∘ pⱼ = xʲ ∘ ℓ`
for all `j ≥ 1` or `ℓ ∘ pⱼ = Tⱼ ∘ ℓ` for all `j ≥ 1`. The value `p 0` plays no role. -/
theorem exists_chain_eq [CharZero K] {p : ℕ → K[X]} (hdeg : ∀ j, 1 ≤ j → (p j).natDegree = j)
    (hcomm : ∀ i j, 1 ≤ i → 1 ≤ j → (p i).comp (p j) = (p j).comp (p i)) :
    ∃ l : K[X], l.natDegree = 1 ∧ ((∀ j, 1 ≤ j → l.comp (p j) = (X ^ j).comp l) ∨
      ∀ j, 1 ≤ j → l.comp (p j) = (Chebyshev.T K j).comp l) := by
  obtain ⟨l₀, m, c, hl₀, hl₀m, hml₀, hq⟩ :=
    exists_comp_eq_X_sq_add_C_comp two_ne_zero (hdeg 2 (by norm_num))
  set P : ℕ → K[X] := fun j ↦ (l₀.comp (p j)).comp m
  have hP2 : P 2 = X ^ 2 + C c := by
    simp only [P]
    rw [hq, comp_assoc, hl₀m, comp_X]
  obtain ⟨l, hl, H⟩ := exists_chain_eq_of_comp_eq (P := P) (c := c)
    (fun j hj ↦ by simp only [P]; rw [natDegree_conj hl₀m, hdeg j hj])
    (fun j hj ↦ by
      rw [← hP2]
      simp only [P]
      rw [conj_comp_conj hml₀, conj_comp_conj hml₀, hcomm j 2 hj (by norm_num)])
  have key : ∀ j (Q : K[X]), l.comp (P j) = Q.comp l →
      (l.comp l₀).comp (p j) = Q.comp (l.comp l₀) := by
    intro j Q hQ
    rw [comp_assoc, ← conj_comp_self hml₀ (p j), ← comp_assoc, hQ, comp_assoc]
  refine ⟨l.comp l₀, by rw [natDegree_comp, hl, hl₀], ?_⟩
  rcases H with H | H
  · exact Or.inl fun j hj ↦ key j _ (H j hj)
  · exact Or.inr fun j hj ↦ key j _ (H j hj)

end Field

/-- **Quadratics.** Over an integral domain with `2 ≠ 0`, two polynomials of the same degree
`k ≥ 1` that commute with the same quadratic `s` are equal. -/
theorem eq_of_comp_comm_of_natDegree_eq_two {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {s p q : R[X]} (hs : s.natDegree = 2) (hpq : p.natDegree = q.natDegree)
    (hp : 1 ≤ p.natDegree) (hps : p.comp s = s.comp p) (hqs : q.comp s = s.comp q) : p = q := by
  -- Pass to the field of fractions, where `s` is conjugate to some `x² + c` by `ℓ`.
  set φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hdeg (f : R[X]) : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
  have h2' : (2 : FractionRing R) ≠ 0 := by
    rw [← map_ofNat φ 2]
    exact (map_ne_zero_iff φ hφ).mpr h2
  obtain ⟨l, m, c, -, hlm, hml, hsc⟩ :=
    exists_comp_eq_X_sq_add_C_comp h2' (show (s.map φ).natDegree = 2 by rw [hdeg, hs])
  have hs' : (l.comp (s.map φ)).comp m = C 1 * X ^ 2 + C c := by
    rw [hsc, comp_assoc, hlm, comp_X, C_1, one_mul]
  have hconj {f : R[X]} (hf : f.comp s = s.comp f) :
      ((l.comp (f.map φ)).comp m).comp (C 1 * X ^ 2 + C c) =
        (C 1 * X ^ 2 + C c).comp ((l.comp (f.map φ)).comp m) := by
    rw [← hs', conj_comp_conj hml, conj_comp_conj hml, ← map_comp, hf, map_comp]
  refine map_injective φ hφ (conj_injective hml
    (eq_of_comp_comm h2' one_ne_zero ?_ ?_ (hconj hps) (hconj hqs)))
  · rw [natDegree_conj hlm, natDegree_conj hlm, hdeg, hdeg, hpq]
  · rwa [natDegree_conj hlm, hdeg]

end Polynomial
