/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.FLT.MasonStothers
import TauCeti.Algebra.Polynomial.Comp.XPow
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Data.Nat.GCD

/-!
# Multiplicities in the fibres of a polynomial

The multiplicity of `x` as a root of `q - q(x)` is the ramification index of the map `x ↦ q(x)` at
`x`. These multiplicities are multiplicative under composition.

By the Mason–Stothers theorem, a polynomial `q` with `q' ≠ 0` over a domain has at most one value
`y` for which `q - y` is a constant times a `k`-th power with `k ≠ 1`. This holds in every
characteristic. As a consequence, over a field, if `p ∘ q` is a constant times an `n`-th power, with
`n = deg q` prime to `deg p` and `q' ≠ 0`, then `q` is itself the power `X ^ n` up to linear maps.
This is the step in the proof of Ritt's second theorem that treats a fibre with one point.

## Main results

* `Polynomial.exists_coprime_rootMultiplicity_of_comp_eq_C_mul_pow`: over an algebraically closed
  field, a composite power singles out a fibre with multiplicities divisible by the exponent.
* `Polynomial.eq_of_sub_C_eq_C_mul_pow`: over a domain, at most one fibre of `p` is a proper power,
  for `p' ≠ 0`.
* `Polynomial.natCast_ne_zero_and_exists_eq_comp_X_pow_comp_of_comp_eq_C_mul_pow`: over a field,
  if `p ∘ q` is a constant times a `deg q`-th power, with `q' ≠ 0` and `deg p` prime to `deg q`,
  then `q` is `X ^ deg q` up to linear maps, and `deg q` is nonzero in the field.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, proof of Lemma 20, pp. 45–49.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), files
  `POLY/Composition/RittWildBasic.lean` and `POLY/Composition/RittWildSingle.lean`, is a prior
  formalization. The argument that singles out one root of `p` is adapted from there. The proof
  there that at most one fibre is a proper power counts the roots of `q'` over an algebraically
  closed field; here the statement is reduced to the Mason–Stothers theorem.
-/

public section

namespace Polynomial

section Field

variable {F : Type*} [Field F]

/-- The case of a field of `Polynomial.eq_of_sub_C_eq_C_mul_pow`. -/
private theorem eq_of_sub_C_eq_C_mul_pow_of_field {p q₁ q₂ : F[X]} (hp : derivative p ≠ 0)
    {y₁ y₂ a₁ a₂ : F} {k₁ k₂ : ℕ} (hk₁ : k₁ ≠ 1) (hk₂ : k₂ ≠ 1) (h₁ : p - C y₁ = C a₁ * q₁ ^ k₁)
    (h₂ : p - C y₂ = C a₂ * q₂ ^ k₂) : y₁ = y₂ := by
  classical
  by_contra hne
  have hdeg : p.natDegree ≠ 0 := fun h ↦ hp (derivative_of_natDegree_zero h)
  -- a presentation `p - y = a q ^ k` with `k ≠ 1` bounds the degree of the radical by `deg p / 2`
  have key {y a : F} {q : F[X]} {k : ℕ} (hk : k ≠ 1) (h : p - C y = C a * q ^ k) :
      p - C y ≠ 0 ∧ 2 * (UniqueFactorizationMonoid.radical (p - C y)).natDegree ≤ p.natDegree := by
    have hd := congrArg natDegree h
    rw [natDegree_sub_C] at hd
    have ha : a ≠ 0 := by rintro rfl; simp [hdeg] at hd
    rw [natDegree_C_mul ha, natDegree_pow] at hd
    have hk0 : k ≠ 0 := by rintro rfl; simp [hdeg] at hd
    refine ⟨fun h0 ↦ hdeg (by simpa using congrArg natDegree h0), ?_⟩
    rw [h, UniqueFactorizationMonoid.radical_mul_of_isUnit_left (isUnit_C.mpr ha.isUnit),
      UniqueFactorizationMonoid.radical_pow _ hk0, hd]
    exact Nat.mul_le_mul (by omega) natDegree_radical_le
  obtain ⟨h₁0, h₁d⟩ := key hk₁ h₁
  obtain ⟨h₂0, h₂d⟩ := key hk₂ h₂
  have hy : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcop := isCoprime_sub_C_of_isUnit_sub p hy.isUnit
  -- apply the Mason–Stothers theorem to `(p - y₁) - (p - y₂) + (y₁ - y₂) = 0`
  rcases Polynomial.abc h₁0 (neg_ne_zero.mpr h₂0) (C_ne_zero.mpr hy)
    hcop.neg_right (by rw [C_sub]; ring) with ⟨h, -, -⟩ | ⟨h, -, -⟩
  · rw [UniqueFactorizationMonoid.radical_mul_of_isUnit_right (isUnit_C.mpr hy.isUnit),
      UniqueFactorizationMonoid.radical_mul hcop.neg_right.isRelPrime,
      UniqueFactorizationDomain.radical_neg, natDegree_sub_C] at h
    have := h.trans natDegree_mul_le
    omega
  · exact hp (by simpa using h)

/-- **At most one fibre is a proper power.** Let `p` be a polynomial over a domain with `p' ≠ 0`.
If `p - y₁` and `p - y₂` are constants times a `k₁`-th and a `k₂`-th power, with `k₁, k₂ ≠ 1`, then
`y₁ = y₂`. In characteristic `ℓ > 0` the condition `p' ≠ 0` is needed: `X ^ ℓ - y ^ ℓ` is the
`ℓ`-th power of `X - y` for every `y`. -/
theorem eq_of_sub_C_eq_C_mul_pow {R : Type*} [CommRing R] [NoZeroDivisors R]
    {p q₁ q₂ : R[X]}
    (hp : derivative p ≠ 0) {y₁ y₂ a₁ a₂ : R} {k₁ k₂ : ℕ} (hk₁ : k₁ ≠ 1) (hk₂ : k₂ ≠ 1)
    (h₁ : p - C y₁ = C a₁ * q₁ ^ k₁) (h₂ : p - C y₂ = C a₂ * q₂ ^ k₂) : y₁ = y₂ := by
  let := Nontrivial.of_polynomial_ne hp
  let := NoZeroDivisors.to_isDomain R
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R (FractionRing R)
  exact hφ <| eq_of_sub_C_eq_C_mul_pow_of_field (p := p.map φ) (q₁ := q₁.map φ) (q₂ := q₂.map φ)
    (a₁ := φ a₁) (a₂ := φ a₂) (by rwa [derivative_map, Polynomial.map_ne_zero_iff hφ]) hk₁ hk₂
    (by simpa using congrArg (Polynomial.map φ) h₁) (by simpa using congrArg (Polynomial.map φ) h₂)

/-- If `p ∘ q` is a scalar times an `n`th power, `deg p` is prime to `n` and `q' ≠ 0`, there is a
value `y₀` whose multiplicity in `p` is prime to `n`. All other multiplicities of `p` and all
multiplicities of `q - y₀` are divisible by `n`. For `n > 1`, this makes `y₀` a root of `p`. -/
theorem exists_coprime_rootMultiplicity_of_comp_eq_C_mul_pow [IsAlgClosed F]
    {p q w : F[X]} {a : F} {n : ℕ} (hpq : p.natDegree.Coprime n) (hq : derivative q ≠ 0)
    (h : p.comp q = C a * w ^ n) :
    ∃ y₀, n.Coprime (p.rootMultiplicity y₀) ∧ (∀ y ≠ y₀, n ∣ p.rootMultiplicity y) ∧
      ∀ x, n ∣ (q - C y₀).rootMultiplicity x := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    have hp : p.natDegree = 1 := by simpa using hpq
    apply hq
    apply derivative_of_natDegree_zero
    simpa [natDegree_comp, hp] using congrArg natDegree h
  -- over a root `y` of `p` of multiplicity `e`, `n` divides `e` times each multiplicity of `q - y`
  have hdvd (y x : F) : n ∣ p.rootMultiplicity y * (q - C y).rootMultiplicity x := by
    by_cases hx : q.eval x = y
    · rw [← hx, ← rootMultiplicity_comp, h]
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      rw [← count_roots, roots_C_mul _ ha, roots_pow, Multiset.count_nsmul]
      exact dvd_mul_right _ _
    · rw [rootMultiplicity_eq_zero (p := q - C y) (by simpa [sub_eq_zero] using hx), mul_zero]
      exact dvd_zero n
  -- so `q - y` is a constant times a proper power, unless `n` divides `e`
  have hpow (y : F) (hy : ¬n ∣ p.rootMultiplicity y) :
      ∃ (k : ℕ) (b : F) (r : F[X]), k ≠ 1 ∧ q - C y = C b * r ^ k := by
    obtain ⟨r, -, hr⟩ := (IsAlgClosed.splits (q - C y)
      ).exists_eq_C_leadingCoeff_mul_pow_of_dvd_rootMultiplicity
      fun x ↦ (Nat.dvd_mul_left_iff_div_gcd_dvd hn).mp (hdvd y x)
    exact ⟨_, _, r, fun h1 ↦ hy <| Nat.gcd_eq_left_iff_dvd.mp <|
      Nat.eq_of_dvd_of_div_eq_one (Nat.gcd_dvd_left _ _) h1, hr⟩
  -- this happens for at most one `y`
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ∀ y ≠ y₀, n ∣ p.rootMultiplicity y := by
    by_cases hex : ∃ y₀, ¬n ∣ p.rootMultiplicity y₀
    · obtain ⟨y₀, hy₀⟩ := hex
      refine ⟨y₀, fun y hne ↦ by_contra fun hy ↦ hne ?_⟩
      obtain ⟨k₀, b₀, r₀, hk₀, h₀⟩ := hpow y₀ hy₀
      obtain ⟨k, b, r, hk, hr⟩ := hpow y hy
      exact eq_of_sub_C_eq_C_mul_pow hq hk hk₀ hr h₀
    · exact ⟨0, fun y _ ↦ not_not.mp (not_exists.mp hex y)⟩
  -- the multiplicities of `p` add up to `deg p`, so that of `y₀` is prime to `n`
  have hcop : n.Coprime (p.rootMultiplicity y₀) := by
    refine Nat.eq_one_of_dvd_coprimes hpq ?_ (Nat.gcd_dvd_left _ _)
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← sum_rootMultiplicity_roots_toFinset_eq_card_roots]
    refine Finset.dvd_sum fun y _ ↦ ?_
    rcases eq_or_ne y y₀ with rfl | hy
    · exact Nat.gcd_dvd_right _ _
    · exact (Nat.gcd_dvd_left _ _).trans (hy₀ y hy)
  exact ⟨y₀, hcop, hy₀, fun x ↦ hcop.dvd_of_dvd_mul_left (hdvd y₀ x)⟩

/-- **A composite that is a power.** Let `p` and `q` be polynomials over a field with `q' ≠ 0` and
`deg p` prime to `n = deg q`. If `p ∘ q` is a constant times an `n`-th power, then `n` is nonzero in
the field and `q` is `X ^ n` up to linear maps. In characteristic `ℓ > 0` the condition `q' ≠ 0` is
needed for `n ≠ 0`, as `p = X` and `q = X ^ ℓ` show. -/
theorem natCast_ne_zero_and_exists_eq_comp_X_pow_comp_of_comp_eq_C_mul_pow {p q w : F[X]} {a : F}
    (hpq : p.natDegree.Coprime q.natDegree) (hq : derivative q ≠ 0)
    (h : p.comp q = C a * w ^ q.natDegree) :
    (q.natDegree : F) ≠ 0 ∧
      ∃ u v : F[X], u.natDegree = 1 ∧ v.natDegree = 1 ∧ q = u.comp ((X ^ q.natDegree).comp v) := by
  let φ := algebraMap F (AlgebraicClosure F)
  have hq' : derivative (q.map φ) ≠ 0 := by
    rwa [derivative_map, Polynomial.map_ne_zero_iff φ.injective]
  obtain ⟨y, -, -, hy⟩ := exists_coprime_rootMultiplicity_of_comp_eq_C_mul_pow
    (p := p.map φ) (w := w.map φ) (a := φ a) (n := (q.map φ).natDegree)
    (by simpa using hpq) hq' (by simpa [← map_comp] using congrArg (Polynomial.map φ) h)
  obtain ⟨_, -, hr⟩ := (IsAlgClosed.splits (q.map φ - C y)
    ).exists_eq_C_leadingCoeff_mul_pow_of_dvd_rootMultiplicity hy
  obtain ⟨u, v, hu, hv, huv⟩ := exists_eq_comp_X_pow_comp_of_sub_C_eq hr
  have hn := natCast_ne_zero_of_derivative_comp_X_pow_comp_ne_zero (huv ▸ hq')
  rw [natDegree_map] at hn huv
  have hnF : (q.natDegree : F) ≠ 0 := fun h0 ↦ hn (by simpa using congrArg φ h0)
  exact ⟨hnF, exists_eq_comp_X_pow_comp_of_map_eq hu hv hnF huv⟩

end Field

end Polynomial
