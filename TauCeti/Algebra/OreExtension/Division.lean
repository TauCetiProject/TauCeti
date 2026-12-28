/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OreLocalization.OreSet
public import TauCeti.Algebra.OreExtension.Degree

import Mathlib.Tactic.NoncommRing

/-!
# Division with remainder in Ore extensions

Let `R` be a ring, not necessarily commutative, and `R[X; σ, δ]` an Ore extension, with
`X * C a = C (σ a) * X + C (δ a)`. This file proves the division algorithm by an Ore polynomial
`g` whose leading coefficient `u` is a unit of `R`.

* **Right division.** Every `f` is `q * g + r` with `r = 0` or `deg r < deg g`, and `q`, `r` are
  unique. The coefficient of `c Xʲ * g` in degree `j + deg g` is `c σʲ(u)`, and `σʲ(u)` is a unit,
  so subtracting such a multiple of `g` lowers the degree of `f`. No condition on `σ` is needed.
* **Left division.** If `σ` is surjective, every `f` is `g * q + r` with `r = 0` or
  `deg r < deg g`. The coefficient of `g * c Xʲ` in degree `deg g + j` is `u σ^(deg g)(c)`, which
  takes every value when `σ` is surjective. If `σ` is injective, `q` and `r` are unique, since
  then `u σ^(deg g)(c) ≠ 0` for `c ≠ 0`.
* **Right division up to a constant.** If `R` is a left Ore domain (a domain whose nonzero
  elements form a left Ore set) and `σ` is injective, every `g ≠ 0` divides some `C c * f` with
  `c ≠ 0` on the right with remainder: the left Ore condition in `R` makes the leading
  coefficients of a left multiple of `f` and of `c Xʲ * g` agree, even though the leading
  coefficient of `g` need not be a unit.

Surjectivity cannot be dropped from left division: for `δ = 0`, if every Ore polynomial can be
divided on the left by `X`, then `σ` is surjective
(`TauCeti.OreExtension.surjective_of_forall_exists_eq_X_mul_add`). For instance, in the ring
`k{F}` of twisted polynomials over `k = 𝔽_p(t)`, with `F * a = aᵖ * F`, the polynomial `t * F` is
not of the form `F * q + r` with `r` constant, since `t` is not a `p`-th power in `k`.

The quotient multiplies the divisor from the left in right division and from the right in left
division, and the names follow Mathlib's `exists_eq_mul_left_of_dvd`: `mul_left` names
`f = q * g + r` and `mul_right` names `f = g * q + r`. The degree bound on the remainder is
expressed either as `∀ i, n ≤ i → coeff r i = 0` for a bound `n` with `deg g ≤ n` and
`IsUnit (coeff g n)`, which also covers the zero ring, or as `r = 0 ∨ r.natDegree < g.natDegree`;
`TauCeti.OreExtension.eq_zero_or_natDegree_lt_iff` converts between the two.

Through `TauCeti.OreExtension.skewPolynomialEquiv`, the case `δ = 0` is division in Mathlib's
`SkewPolynomial R`; for instance right division in the ring `k{F}` of twisted polynomials over a
field `k` of characteristic `p`, and left division there when `k` is perfect.

## Main statements

* `TauCeti.OreExtension.exists_eq_mul_left_add_of_isUnit_coeff` and
  `TauCeti.OreExtension.mul_left_add_eq_mul_left_add_iff_of_isUnit_coeff`: existence and
  uniqueness of right division.
* `TauCeti.OreExtension.exists_eq_mul_right_add_of_isUnit_coeff` and
  `TauCeti.OreExtension.mul_right_add_eq_mul_right_add_iff_of_isUnit_coeff`: existence of left
  division for surjective `σ`, and uniqueness for injective `σ`.
* `TauCeti.OreExtension.existsUnique_eq_mul_left_add_of_isUnit_leadingCoeff` and
  `TauCeti.OreExtension.existsUnique_eq_mul_right_add_of_isUnit_leadingCoeff`: the two division
  theorems with `r = 0 ∨ deg r < deg g`.
* `TauCeti.OreExtension.exists_C_mul_eq_mul_add`: right division up to a nonzero constant over
  a left Ore domain.

## References

* O. Ore, *Theory of non-commutative polynomials*, Ann. of Math. 34 (1933), 480–508, for division
  in skew polynomial rings over division rings.
* P. M. Cohn, *Free Rings and Their Relations*, second edition, Chapter 2.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, the paragraphs before and
  after Proposition 15.48, for right division in `k{F}` and left division when `k` is perfect.
-/

public noncomputable section

namespace TauCeti.OreExtension

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Leading-term reduction. If for each `m ≥ n` every coefficient in degree `m` is attained by
some `T s` of degree at most `m`, then every `f` is `T q + r` with `r` vanishing in degrees `n`
and above. -/
private theorem exists_eq_add_of_forall_exists_coeff_eq {n : ℕ}
    (T : OreExtension σ δ →+ OreExtension σ δ)
    (hT : ∀ m, n ≤ m → ∀ a : R, ∃ s, (T s).natDegree ≤ m ∧ coeff (T s) m = a)
    (f : OreExtension σ δ) :
    ∃ q r : OreExtension σ δ, f = T q + r ∧ ∀ i, n ≤ i → coeff r i = 0 := by
  -- Induction on a strict degree bound `m` for `f`: when `m > n`, subtracting a `T s` with the
  -- same coefficient in degree `m - 1` lowers the bound by one.
  suffices h : ∀ m (f : OreExtension σ δ), (∀ i, m ≤ i → coeff f i = 0) →
      ∃ q r : OreExtension σ δ, f = T q + r ∧ ∀ i, n ≤ i → coeff r i = 0 from
    h _ f fun i hi ↦ coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)
  intro m
  induction m with
  | zero => exact fun f hf ↦ ⟨0, f, by simp, fun i _ ↦ hf i (Nat.zero_le i)⟩
  | succ m ih =>
    intro f hf
    by_cases hm : m < n
    · exact ⟨0, f, by simp, fun i hi ↦ hf i (by omega)⟩
    obtain ⟨s, hs, hsm⟩ := hT m (not_lt.mp hm) (coeff f m)
    obtain ⟨q, r, hqr, hr⟩ := ih (f - T s) fun i hi ↦ by
      rw [coeff_sub]
      obtain rfl | hi := hi.eq_or_lt
      · rw [hsm, sub_self]
      · rw [hf i hi, coeff_eq_zero_of_natDegree_lt (hs.trans_lt hi), sub_zero]
    exact ⟨q + s, r, by rw [map_add, add_right_comm, ← hqr, sub_add_cancel], hr⟩

/-- Uniqueness in a division algorithm. If `T D` has a nonzero coefficient in some degree `≥ n`
whenever `D ≠ 0`, then `T q + r` determines `q` and `r` among the `r` vanishing in degrees `n`
and above. -/
private theorem add_eq_add_iff_of_forall_exists_coeff_ne_zero {n : ℕ}
    (T : OreExtension σ δ →+ OreExtension σ δ)
    (hT : ∀ D : OreExtension σ δ, D ≠ 0 → ∃ i, n ≤ i ∧ coeff (T D) i ≠ 0)
    {q q' r r' : OreExtension σ δ} (hr : ∀ i, n ≤ i → coeff r i = 0)
    (hr' : ∀ i, n ≤ i → coeff r' i = 0) :
    T q + r = T q' + r' ↔ q = q' ∧ r = r' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  obtain rfl : q = q' := by
    by_contra hne
    obtain ⟨i, hi, hTi⟩ := hT (q - q') (sub_ne_zero.mpr hne)
    rw [show T (q - q') = r' - r by rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm r', h],
      coeff_sub, hr' i hi, hr i hi, sub_zero] at hTi
    exact hTi rfl
  exact ⟨rfl, add_left_cancel h⟩

/-! ### Right division -/

section Right

variable {g : OreExtension σ δ} {n : ℕ}

/-- **Right division by an Ore polynomial with unit leading coefficient.** If `g` has degree at
most `n` and a unit coefficient in degree `n`, then every Ore polynomial is `q * g + r` with `r`
vanishing in degrees `n` and above. -/
theorem exists_eq_mul_left_add_of_isUnit_coeff (hg : g.natDegree ≤ n) (hgn : IsUnit (coeff g n))
    (f : OreExtension σ δ) :
    ∃ q r : OreExtension σ δ, f = q * g + r ∧ ∀ i, n ≤ i → coeff r i = 0 := by
  obtain ⟨u, hu⟩ := hgn
  refine exists_eq_add_of_forall_exists_coeff_eq (AddMonoidHom.mulRight g) (fun m hm a ↦ ?_) f
  -- The monomial `c X^(m - n)` with `c σ^(m - n)(u) = a`.
  refine ⟨monomial (m - n) (a * (σ ^ (m - n)) ↑u⁻¹), ?_, ?_⟩
  · refine (natDegree_mul_le _ _).trans ?_
    have := natDegree_monomial_le (σ := σ) (δ := δ) (m - n) (a * (σ ^ (m - n)) ↑u⁻¹)
    omega
  · have := coeff_mul_add_eq_of_natDegree_le (natDegree_monomial_le (σ := σ) (δ := δ) (m - n)
      (a * (σ ^ (m - n)) ↑u⁻¹)) hg
    simp only [coeff_monomial, ↓reduceIte] at this
    rw [Nat.sub_add_cancel hm, ← hu, ← AlgHom.coe_pow, mul_assoc, ← map_mul, Units.inv_mul,
      map_one, mul_one] at this
    exact this

/-- **Uniqueness of right division.** If `g` has degree at most `n` and a unit coefficient in
degree `n`, then `q * g + r` determines `q` and `r` among the `r` vanishing in degrees `n` and
above. -/
theorem mul_left_add_eq_mul_left_add_iff_of_isUnit_coeff (hg : g.natDegree ≤ n)
    (hgn : IsUnit (coeff g n)) {q q' r r' : OreExtension σ δ} (hr : ∀ i, n ≤ i → coeff r i = 0)
    (hr' : ∀ i, n ≤ i → coeff r' i = 0) :
    q * g + r = q' * g + r' ↔ q = q' ∧ r = r' := by
  refine add_eq_add_iff_of_forall_exists_coeff_ne_zero (AddMonoidHom.mulRight g)
    (fun D hD ↦ ⟨D.natDegree + n, by omega, ?_⟩) hr hr'
  rw [AddMonoidHom.coe_mulRight, coeff_mul_add_eq_of_natDegree_le le_rfl hg, ← AlgHom.coe_pow,
    ne_eq, IsUnit.mul_left_eq_zero (hgn.map _), ← leadingCoeff_def]
  exact leadingCoeff_eq_zero.not.mpr hD

/-- **Right division with remainder.** If the leading coefficient of `g` is a unit, then every
Ore polynomial `f` is uniquely `q * g + r` with `r = 0` or `deg r < deg g`. -/
theorem existsUnique_eq_mul_left_add_of_isUnit_leadingCoeff (hg : IsUnit g.leadingCoeff)
    (f : OreExtension σ δ) :
    ∃! qr : OreExtension σ δ × OreExtension σ δ,
      f = qr.1 * g + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < g.natDegree) := by
  rw [leadingCoeff_def] at hg
  simp_rw [eq_zero_or_natDegree_lt_iff]
  obtain ⟨q, r, hf, hr⟩ := exists_eq_mul_left_add_of_isUnit_coeff le_rfl hg f
  refine ⟨(q, r), ⟨hf, hr⟩, fun qr' ⟨hf', hr'⟩ ↦ ?_⟩
  obtain ⟨hq, hr⟩ := (mul_left_add_eq_mul_left_add_iff_of_isUnit_coeff le_rfl hg hr' hr).mp
    (hf'.symm.trans hf)
  exact Prod.ext hq hr

end Right

/-! ### Left division -/

section Left

variable {g : OreExtension σ δ} {n : ℕ}

/-- **Left division by an Ore polynomial with unit leading coefficient.** If `σ` is surjective and
`g` has degree at most `n` and a unit coefficient in degree `n`, then every Ore polynomial is
`g * q + r` with `r` vanishing in degrees `n` and above. -/
theorem exists_eq_mul_right_add_of_isUnit_coeff (hσ : Function.Surjective σ)
    (hg : g.natDegree ≤ n) (hgn : IsUnit (coeff g n)) (f : OreExtension σ δ) :
    ∃ q r : OreExtension σ δ, f = g * q + r ∧ ∀ i, n ≤ i → coeff r i = 0 := by
  obtain ⟨u, hu⟩ := hgn
  refine exists_eq_add_of_forall_exists_coeff_eq (AddMonoidHom.mulLeft g) (fun m hm a ↦ ?_) f
  -- The monomial `c X^(m - n)` with `u σⁿ(c) = a`.
  obtain ⟨c, hc⟩ := hσ.iterate n (↑u⁻¹ * a)
  refine ⟨monomial (m - n) c, ?_, ?_⟩
  · refine (natDegree_mul_le _ _).trans ?_
    have := natDegree_monomial_le (σ := σ) (δ := δ) (m - n) c
    omega
  · have := coeff_mul_add_eq_of_natDegree_le hg (natDegree_monomial_le (σ := σ) (δ := δ) (m - n) c)
    simp only [coeff_monomial, ↓reduceIte] at this
    rw [Nat.add_sub_cancel' hm, hc, ← hu, ← mul_assoc, Units.mul_inv, one_mul] at this
    exact this

/-- **Uniqueness of left division.** If `σ` is injective and `g` has degree at most `n` and a unit
coefficient in degree `n`, then `g * q + r` determines `q` and `r` among the `r` vanishing in
degrees `n` and above. -/
theorem mul_right_add_eq_mul_right_add_iff_of_isUnit_coeff (hσ : Function.Injective σ)
    (hg : g.natDegree ≤ n) (hgn : IsUnit (coeff g n)) {q q' r r' : OreExtension σ δ}
    (hr : ∀ i, n ≤ i → coeff r i = 0) (hr' : ∀ i, n ≤ i → coeff r' i = 0) :
    g * q + r = g * q' + r' ↔ q = q' ∧ r = r' := by
  refine add_eq_add_iff_of_forall_exists_coeff_ne_zero (AddMonoidHom.mulLeft g)
    (fun D hD ↦ ⟨n + D.natDegree, by omega, ?_⟩) hr hr'
  rw [AddMonoidHom.coe_mulLeft, coeff_mul_add_eq_of_natDegree_le hg le_rfl,
    ne_eq, IsUnit.mul_right_eq_zero hgn, ← leadingCoeff_def]
  exact fun h ↦ hD (leadingCoeff_eq_zero.mp
    ((hσ.iterate n).eq_iff.mp (h.trans (iterate_map_zero σ n).symm)))

/-- **Left division with remainder.** If `σ` is bijective and the leading coefficient of `g` is a
unit, then every Ore polynomial `f` is uniquely `g * q + r` with `r = 0` or `deg r < deg g`. -/
theorem existsUnique_eq_mul_right_add_of_isUnit_leadingCoeff (hσ : Function.Bijective σ)
    (hg : IsUnit g.leadingCoeff) (f : OreExtension σ δ) :
    ∃! qr : OreExtension σ δ × OreExtension σ δ,
      f = g * qr.1 + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < g.natDegree) := by
  rw [leadingCoeff_def] at hg
  simp_rw [eq_zero_or_natDegree_lt_iff]
  obtain ⟨q, r, hf, hr⟩ := exists_eq_mul_right_add_of_isUnit_coeff hσ.2 le_rfl hg f
  refine ⟨(q, r), ⟨hf, hr⟩, fun qr' ⟨hf', hr'⟩ ↦ ?_⟩
  obtain ⟨hq, hr⟩ := (mul_right_add_eq_mul_right_add_iff_of_isUnit_coeff hσ.1 le_rfl hg hr'
    hr).mp (hf'.symm.trans hf)
  exact Prod.ext hq hr

/-- **Left division needs a surjective twist.** In a skew polynomial ring `R[X; σ]`, if every
Ore polynomial is `X * q + r` with `r` constant, then `σ` is surjective: the coefficient of
`X * q + r` in degree `1` is `σ (coeff q 0)`. -/
theorem surjective_of_forall_exists_eq_X_mul_add
    (h : ∀ f : OreExtension σ 0,
      ∃ q r : OreExtension σ 0, f = X * q + r ∧ ∀ i, 1 ≤ i → coeff r i = 0) :
    Function.Surjective σ := by
  intro a
  obtain ⟨q, r, hf, hr⟩ := h (monomial 1 a)
  refine ⟨coeff q 0, ?_⟩
  simpa [hr 1 le_rfl] using (congrArg (coeff · 1) hf).symm

end Left

/-! ### Division up to a constant over a left Ore domain -/

section OreDomain

open OreLocalization
open scoped nonZeroDivisors

variable [NoZeroDivisors R] [OreSet R⁰]

/-- **Division with remainder up to a nonzero constant.** If `R` is a left Ore domain and `σ` is
injective, then for every `f` and `g ≠ 0` in `R[X; σ, δ]` there are a nonzero `c : R` and
`q`, `r` with `C c * f = q * g + r`, where `r = 0` or `r` has smaller degree than `g`. -/
theorem exists_C_mul_eq_mul_add (hσ : Function.Injective σ) {g : OreExtension σ δ} (hg : g ≠ 0)
    (f : OreExtension σ δ) :
    ∃ c : R, c ≠ 0 ∧ ∃ q r : OreExtension σ δ,
      C c * f = q * g + r ∧ (r = 0 ∨ r.natDegree < g.natDegree) := by
  have hlg : g.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hg
  have : Nontrivial R := ⟨⟨_, _, hlg⟩⟩
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  by_cases hf : f = 0 ∨ f.natDegree < g.natDegree
  · exact ⟨1, one_ne_zero, 0, f, by simp, hf⟩
  simp only [not_or, not_lt] at hf
  obtain ⟨hf0, hfg⟩ := hf
  -- Cancel the leading term: with `k = deg f - deg g`, the left Ore condition in `R` gives
  -- `c₀ * lc f = h₀ * σᵏ (lc g)` with `c₀ ≠ 0`, so `C c₀ * f` and `C h₀ * Xᵏ * g` have the same
  -- degree and leading coefficient.
  set k := f.natDegree - g.natDegree
  let s : R⁰ := ⟨(σ : R → R)^[k] g.leadingCoeff, mem_nonZeroDivisors_of_ne_zero fun h ↦
    hlg ((hσ.iterate k).eq_iff.mp (h.trans (iterate_map_zero σ k).symm))⟩
  set c₀ := (oreDenom f.leadingCoeff s : R)
  set h₀ := oreNum f.leadingCoeff s
  have hore : c₀ * f.leadingCoeff = h₀ * (σ : R → R)^[k] g.leadingCoeff := ore_eq _ _
  have hc₀ : c₀ ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hh₀ : h₀ ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hore
    exact mul_ne_zero hc₀ (leadingCoeff_eq_zero.not.mpr hf0) hore
  have hX : (X ^ k : OreExtension σ δ) ≠ 0 := by
    rw [ne_eq, ← leadingCoeff_eq_zero, leadingCoeff_X_pow]
    exact one_ne_zero
  have hdeg : (C h₀ * X ^ k * g).natDegree = (C c₀ * f).natDegree := by
    rw [mul_assoc, natDegree_C_mul hh₀, natDegree_mul hσ hX hg, natDegree_X_pow,
      natDegree_C_mul hc₀]
    omega
  have hlead : (C h₀ * X ^ k * g).leadingCoeff = (C c₀ * f).leadingCoeff := by
    rw [mul_assoc, leadingCoeff_C_mul, leadingCoeff_mul hσ]
    simp [hore]
  have hsub := sub_eq_zero_or_natDegree_sub_lt hdeg.symm hlead.symm
  rw [natDegree_C_mul hc₀] at hsub
  rcases hsub with h0 | hlt
  · exact ⟨c₀, hc₀, C h₀ * X ^ k, 0, by rw [add_zero]; exact sub_eq_zero.mp h0, Or.inl rfl⟩
  · obtain ⟨c₁, hc₁, q₁, r₁, h₁, hr₁⟩ := ih _ (hn ▸ hlt) _ rfl
    refine ⟨c₁ * c₀, mul_ne_zero hc₁ hc₀, q₁ + C c₁ * (C h₀ * X ^ k), r₁, ?_, hr₁⟩
    calc C (c₁ * c₀) * f
        = C c₁ * (C c₀ * f - C h₀ * X ^ k * g) + C c₁ * (C h₀ * X ^ k * g) := by
          rw [C_mul]; noncomm_ring
      _ = (q₁ + C c₁ * (C h₀ * X ^ k)) * g + r₁ := by rw [h₁]; noncomm_ring

end OreDomain

end TauCeti.OreExtension
