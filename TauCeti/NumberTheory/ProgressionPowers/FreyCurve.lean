/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.NumberTheory.ProgressionPowers.Basic
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# The Frey curve of a progression triple

Write `t_r = n + r d`. Three terms `tᵢ, tⱼ, tₕ` of a progression with `i + h = 2 j` satisfy
`tᵢ - 2 tⱼ + tₕ = 0`. Dividing by `g = gcd(tᵢ, 2 tⱼ, tₕ)` gives integers

  `a = tᵢ / g`,  `b = -2 tⱼ / g`,  `c = tₕ / g`

with `a + b + c = 0`, pairwise coprime when the three terms are not all zero. The Frey curve of
the triple is the Frey–Hellegouarch curve `Y² = X (X - a) (X + c)` over `ℚ`, that is
`TauCeti.freyCurve a c`. Its discriminant and `c₄` are

  `Δ = 16 (a b c)² = 64 tᵢ² tⱼ² tₕ² / g⁶`,  `c₄ = 16 (a² - b c)`,

so it is elliptic when the three terms are nonzero, in particular for a triple of terms of a
nontrivial primitive solution of `∏ (n + i d) = y^ℓ`. For such a solution the gcd `g` is prime to
every prime `p` at least the length, so `ℓ` divides the valuation of `Δ` at `p`.

Since `a` and `c` are coprime, at an odd prime the discriminant or `c₄` is a unit, so the equation
is minimal there, with good reduction away from `a b c` and multiplicative reduction at the primes
dividing `a b c`. This is the input to level lowering at the odd primes of the triple.

## Main definitions

* `TauCeti.ProgressionPowers.tripleGcd`: the normalizing gcd `g = gcd(tᵢ, 2 tⱼ, tₕ)`.
* `TauCeti.ProgressionPowers.tripleCoeffA`, `tripleCoeffB`, `tripleCoeffC`: the normalized
  coefficients `a`, `b`, `c`.
* `TauCeti.ProgressionPowers.progressionFreyCurve`: the Frey curve `Y² = X (X - a) (X + c)`.

## Main results

* `tripleCoeffA_add_tripleCoeffB_add_tripleCoeffC`: `a + b + c = 0` when `i + h = 2 j`.
* `isCoprime_tripleCoeffA_tripleCoeffB`, `isCoprime_tripleCoeffA_tripleCoeffC`,
  `isCoprime_tripleCoeffB_tripleCoeffC`: the normalized coefficients are pairwise coprime.
* `progressionFreyCurve_Δ`, `progressionFreyCurve_Δ_eq_div`, `progressionFreyCurve_c₄`: the
  discriminant and `c₄`.
* `PrimitiveSolution.isElliptic_progressionFreyCurve`: the Frey curve of a progression triple of a
  primitive solution is elliptic.
* `PrimitiveSolution.tripleGcd_pos`: the normalizing gcd of such a triple is positive.
* `padicValRat_progressionFreyCurve_Δ`: at an odd prime, when `a b c ≠ 0`,
  `v_p(Δ) = 2 (v_p(a) + v_p(b) + v_p(c))`.
* `dvd_padicValRat_progressionFreyCurve_Δ`: at a prime at least the length, `ℓ` divides the
  valuation of the discriminant.
* `hasGoodReduction_progressionFreyCurve_iff`: good reduction exactly at the primes not dividing
  `2 a b c`.
* `hasMultiplicativeReduction_progressionFreyCurve_iff`: at an odd prime, multiplicative reduction
  exactly when the prime divides `a b c`.
* `hasGoodReduction_or_hasMultiplicativeReduction_progressionFreyCurve`,
  `isMinimal_progressionFreyCurve`: the equation is minimal and semistable at every odd prime.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. (2) 191 (2020), 355–392, §3.1 and Lemma 3.2.
-/

public section

namespace TauCeti.ProgressionPowers

open WeierstrassCurve

variable (n d : ℤ) (i j h : ℕ)

/-- The gcd `g = gcd(tᵢ, 2 tⱼ, tₕ)` normalizing the progression triple `(i, j, h)`, where
`t_r = n + r d`. -/
def tripleGcd : ℕ :=
  (n.progressionTerm d i).gcd ((2 * n.progressionTerm d j).gcd (n.progressionTerm d h))

/-- The first normalized coefficient `a = tᵢ / g` of the progression triple `(i, j, h)`. -/
def tripleCoeffA : ℤ := n.progressionTerm d i / tripleGcd n d i j h

/-- The middle normalized coefficient `b = -2 tⱼ / g` of the progression triple `(i, j, h)`. -/
def tripleCoeffB : ℤ := -(2 * n.progressionTerm d j) / tripleGcd n d i j h

/-- The last normalized coefficient `c = tₕ / g` of the progression triple `(i, j, h)`. -/
def tripleCoeffC : ℤ := n.progressionTerm d h / tripleGcd n d i j h

/-- The Frey curve `Y² = X (X - a) (X + c)` over `ℚ` of the progression triple `(i, j, h)`,
where `a = tᵢ / g` and `c = tₕ / g` are the normalized outer terms. -/
def progressionFreyCurve : WeierstrassCurve ℚ :=
  freyCurve (tripleCoeffA n d i j h : ℚ) (tripleCoeffC n d i j h)

theorem tripleGcd_def : tripleGcd n d i j h =
    (n.progressionTerm d i).gcd ((2 * n.progressionTerm d j).gcd (n.progressionTerm d h)) :=
  (rfl)

theorem tripleCoeffA_def : tripleCoeffA n d i j h = n.progressionTerm d i / tripleGcd n d i j h :=
  (rfl)

theorem tripleCoeffB_def :
    tripleCoeffB n d i j h = -(2 * n.progressionTerm d j) / tripleGcd n d i j h :=
  (rfl)

theorem tripleCoeffC_def : tripleCoeffC n d i j h = n.progressionTerm d h / tripleGcd n d i j h :=
  (rfl)

theorem progressionFreyCurve_def : progressionFreyCurve n d i j h =
    freyCurve (tripleCoeffA n d i j h : ℚ) (tripleCoeffC n d i j h) :=
  (rfl)

/-- The Frey curve of a progression triple is the base change to `ℚ` of the integral Frey
curve of the normalized coefficients. -/
theorem progressionFreyCurve_eq_baseChange :
    progressionFreyCurve n d i j h =
      (freyCurve (tripleCoeffA n d i j h) (tripleCoeffC n d i j h)).baseChange ℚ := by
  simp [progressionFreyCurve_def, baseChange]

/-! ### Normalization of the triple -/

theorem tripleGcd_dvd_progressionTerm_left : (tripleGcd n d i j h : ℤ) ∣ n.progressionTerm d i :=
  Int.gcd_dvd_left ..

theorem tripleGcd_dvd_two_mul_progressionTerm :
    (tripleGcd n d i j h : ℤ) ∣ 2 * n.progressionTerm d j :=
  (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..)

theorem tripleGcd_dvd_progressionTerm_right :
    (tripleGcd n d i j h : ℤ) ∣ n.progressionTerm d h :=
  (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)

@[simp]
theorem tripleGcd_mul_tripleCoeffA :
    tripleGcd n d i j h * tripleCoeffA n d i j h = n.progressionTerm d i :=
  Int.mul_ediv_cancel' (tripleGcd_dvd_progressionTerm_left ..)

@[simp]
theorem tripleGcd_mul_tripleCoeffB :
    tripleGcd n d i j h * tripleCoeffB n d i j h = -(2 * n.progressionTerm d j) :=
  Int.mul_ediv_cancel' (dvd_neg.mpr (tripleGcd_dvd_two_mul_progressionTerm ..))

@[simp]
theorem tripleGcd_mul_tripleCoeffC :
    tripleGcd n d i j h * tripleCoeffC n d i j h = n.progressionTerm d h :=
  Int.mul_ediv_cancel' (tripleGcd_dvd_progressionTerm_right ..)

/-- The normalizing gcd vanishes exactly when the three terms vanish. -/
@[simp]
theorem tripleGcd_eq_zero_iff : tripleGcd n d i j h = 0 ↔
    n.progressionTerm d i = 0 ∧ n.progressionTerm d j = 0 ∧ n.progressionTerm d h = 0 := by
  simp [tripleGcd_def, Int.gcd_eq_zero_iff]

@[simp]
theorem tripleCoeffA_eq_zero_iff : tripleCoeffA n d i j h = 0 ↔ n.progressionTerm d i = 0 := by
  refine ⟨fun ha ↦ ?_, fun ht ↦ by simp [tripleCoeffA_def, ht]⟩
  rw [← tripleGcd_mul_tripleCoeffA, ha, mul_zero]

@[simp]
theorem tripleCoeffB_eq_zero_iff : tripleCoeffB n d i j h = 0 ↔ n.progressionTerm d j = 0 := by
  refine ⟨fun hb ↦ ?_, fun ht ↦ by simp [tripleCoeffB_def, ht]⟩
  have := tripleGcd_mul_tripleCoeffB n d i j h
  rw [hb, mul_zero] at this
  omega

@[simp]
theorem tripleCoeffC_eq_zero_iff : tripleCoeffC n d i j h = 0 ↔ n.progressionTerm d h = 0 := by
  refine ⟨fun hc ↦ ?_, fun ht ↦ by simp [tripleCoeffC_def, ht]⟩
  rw [← tripleGcd_mul_tripleCoeffC, hc, mul_zero]

variable {n d i j h}

/-- **The normalized coefficients of a progression triple sum to zero.** -/
theorem tripleCoeffA_add_tripleCoeffB_add_tripleCoeffC (hs : i + h = 2 * j) :
    tripleCoeffA n d i j h + tripleCoeffB n d i j h + tripleCoeffC n d i j h = 0 := by
  rcases eq_or_ne (tripleGcd n d i j h) 0 with hg | hg
  · simp [tripleCoeffA_def, tripleCoeffB_def, tripleCoeffC_def, hg]
  · have key := n.progressionTerm_add_progressionTerm_of_add_eq_two_mul d hs
    refine mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg) ?_
    rw [mul_zero, mul_add, mul_add, tripleGcd_mul_tripleCoeffA, tripleGcd_mul_tripleCoeffB,
      tripleGcd_mul_tripleCoeffC]
    linear_combination key

/-- The middle normalized coefficient is minus the sum of the outer ones. -/
theorem tripleCoeffB_eq_neg_add (hs : i + h = 2 * j) :
    tripleCoeffB n d i j h = -(tripleCoeffA n d i j h + tripleCoeffC n d i j h) := by
  linear_combination tripleCoeffA_add_tripleCoeffB_add_tripleCoeffC (n := n) (d := d) hs

/-- A common divisor of `tᵢ`, `2 tⱼ` and `tₕ` divides the normalizing gcd. -/
theorem dvd_tripleGcd {e : ℤ} (hi : e ∣ n.progressionTerm d i)
    (hj : e ∣ 2 * n.progressionTerm d j) (hh : e ∣ n.progressionTerm d h) :
    e ∣ tripleGcd n d i j h :=
  Int.dvd_coe_gcd hi (Int.dvd_coe_gcd hj hh)

/-- A common divisor of the three normalized coefficients is a unit. -/
private theorem isUnit_of_dvd_tripleCoeff (hg : tripleGcd n d i j h ≠ 0) {e : ℤ}
    (ha : e ∣ tripleCoeffA n d i j h) (hb : e ∣ tripleCoeffB n d i j h)
    (hc : e ∣ tripleCoeffC n d i j h) : IsUnit e := by
  set g : ℤ := (tripleGcd n d i j h : ℤ)
  have hg' : g ≠ 0 := Int.natCast_ne_zero.mpr hg
  have h1 : g * e ∣ n.progressionTerm d i := by
    rw [← tripleGcd_mul_tripleCoeffA]
    exact mul_dvd_mul_left g ha
  have h2 : g * e ∣ 2 * n.progressionTerm d j := by
    rw [← dvd_neg, ← tripleGcd_mul_tripleCoeffB]
    exact mul_dvd_mul_left g hb
  have h3 : g * e ∣ n.progressionTerm d h := by
    rw [← tripleGcd_mul_tripleCoeffC]
    exact mul_dvd_mul_left g hc
  have hdvd : g * e ∣ g * 1 := by
    rw [mul_one]
    exact dvd_tripleGcd h1 h2 h3
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg').mp hdvd)

/-- The first two normalized coefficients are coprime unless the three terms vanish. -/
theorem isCoprime_tripleCoeffA_tripleCoeffB (hs : i + h = 2 * j)
    (hg : tripleGcd n d i j h ≠ 0) :
    IsCoprime (tripleCoeffA n d i j h) (tripleCoeffB n d i j h) := by
  refine IsRelPrime.isCoprime fun e ha hb ↦ isUnit_of_dvd_tripleCoeff hg ha hb ?_
  rw [eq_neg_of_add_eq_zero_right (tripleCoeffA_add_tripleCoeffB_add_tripleCoeffC hs)]
  exact (dvd_add ha hb).neg_right

/-- The outer normalized coefficients are coprime unless the three terms vanish. -/
theorem isCoprime_tripleCoeffA_tripleCoeffC (hs : i + h = 2 * j)
    (hg : tripleGcd n d i j h ≠ 0) :
    IsCoprime (tripleCoeffA n d i j h) (tripleCoeffC n d i j h) := by
  refine IsRelPrime.isCoprime fun e ha hc ↦ isUnit_of_dvd_tripleCoeff hg ha ?_ hc
  rw [tripleCoeffB_eq_neg_add hs]
  exact (dvd_add ha hc).neg_right

/-- The last two normalized coefficients are coprime unless the three terms vanish. -/
theorem isCoprime_tripleCoeffB_tripleCoeffC (hs : i + h = 2 * j)
    (hg : tripleGcd n d i j h ≠ 0) :
    IsCoprime (tripleCoeffB n d i j h) (tripleCoeffC n d i j h) := by
  refine IsRelPrime.isCoprime fun e hb hc ↦ isUnit_of_dvd_tripleCoeff hg ?_ hb hc
  rwa [tripleCoeffB_eq_neg_add hs, dvd_neg, dvd_add_left hc] at hb

/-! ### Invariants of the Frey curve -/

/-- **The discriminant of the Frey curve of a progression triple is `16 (a b c)²`.** -/
theorem progressionFreyCurve_Δ (hs : i + h = 2 * j) :
    (progressionFreyCurve n d i j h).Δ =
      16 * ((tripleCoeffA n d i j h * tripleCoeffB n d i j h * tripleCoeffC n d i j h : ℤ) :
        ℚ) ^ 2 := by
  rw [progressionFreyCurve_def, freyCurve_Δ, tripleCoeffB_eq_neg_add hs]
  push_cast
  ring

/-- The discriminant of the Frey curve of a progression triple in terms of the progression:
`Δ = 64 tᵢ² tⱼ² tₕ² / g⁶`. -/
theorem progressionFreyCurve_Δ_eq_div (hs : i + h = 2 * j) :
    (progressionFreyCurve n d i j h).Δ =
      64 * (n.progressionTerm d i : ℚ) ^ 2 * (n.progressionTerm d j : ℚ) ^ 2 *
        (n.progressionTerm d h : ℚ) ^ 2 / (tripleGcd n d i j h : ℚ) ^ 6 := by
  rw [progressionFreyCurve_Δ hs]
  rcases eq_or_ne (tripleGcd n d i j h) 0 with hg | hg
  · obtain ⟨hi, hj, hh⟩ := (tripleGcd_eq_zero_iff ..).mp hg
    simp [hi, hj, hh, hg]
  · have hg' : (tripleGcd n d i j h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg
    have ha := congrArg (Int.cast : ℤ → ℚ) (tripleGcd_mul_tripleCoeffA n d i j h)
    have hb := congrArg (Int.cast : ℤ → ℚ) (tripleGcd_mul_tripleCoeffB n d i j h)
    have hc := congrArg (Int.cast : ℤ → ℚ) (tripleGcd_mul_tripleCoeffC n d i j h)
    push_cast at ha hb hc
    have hj : (n.progressionTerm d j : ℚ) =
        -((tripleGcd n d i j h : ℚ) * tripleCoeffB n d i j h) / 2 := by
      linear_combination hb / 2
    rw [eq_div_iff (pow_ne_zero 6 hg'), ← ha, ← hc, hj]
    push_cast
    ring

/-- The `c₄` of the Frey curve of a progression triple is `16 (a² - b c)`. -/
theorem progressionFreyCurve_c₄ (hs : i + h = 2 * j) :
    (progressionFreyCurve n d i j h).c₄ =
      16 * ((tripleCoeffA n d i j h ^ 2 - tripleCoeffB n d i j h * tripleCoeffC n d i j h : ℤ) :
        ℚ) := by
  rw [progressionFreyCurve_def, freyCurve_c₄, tripleCoeffB_eq_neg_add hs]
  push_cast
  ring

/-- **The Frey curve of a progression triple of nonzero terms is elliptic.** -/
theorem isElliptic_progressionFreyCurve (hs : i + h = 2 * j) (hi : n.progressionTerm d i ≠ 0)
    (hj : n.progressionTerm d j ≠ 0) (hh : n.progressionTerm d h ≠ 0) :
    (progressionFreyCurve n d i j h).IsElliptic := by
  rw [progressionFreyCurve_def, isElliptic_freyCurve_iff_ne_zero two_ne_zero]
  have hb := (tripleCoeffB_eq_zero_iff n d i j h).not.mpr hj
  rw [tripleCoeffB_eq_neg_add hs, neg_eq_zero] at hb
  norm_cast
  exact ⟨(tripleCoeffA_eq_zero_iff ..).not.mpr hi, (tripleCoeffC_eq_zero_iff ..).not.mpr hh, hb⟩

variable {k ℓ : ℕ} {y : ℤ}

/-- **The Frey curve of a progression triple of a primitive solution is elliptic.** -/
theorem PrimitiveSolution.isElliptic_progressionFreyCurve (hS : PrimitiveSolution n d k y ℓ)
    (hm : (i, j, h) ∈ progressionTriples k) : (progressionFreyCurve n d i j h).IsElliptic := by
  rw [mem_progressionTriples] at hm
  exact ProgressionPowers.isElliptic_progressionFreyCurve hm.2.2.2.2
    (hS.progressionTerm_ne_zero hm.1) (hS.progressionTerm_ne_zero hm.2.1)
    (hS.progressionTerm_ne_zero hm.2.2.1)

/-- The normalizing gcd of a progression triple of a primitive solution is positive. -/
theorem PrimitiveSolution.tripleGcd_pos (hS : PrimitiveSolution n d k y ℓ)
    (hm : (i, j, h) ∈ progressionTriples k) : 0 < tripleGcd n d i j h :=
  Nat.pos_of_ne_zero fun hg ↦ hS.progressionTerm_ne_zero ((mem_progressionTriples ..).mp hm).1
    ((tripleGcd_eq_zero_iff ..).mp hg).1

/-! ### Valuations of the discriminant at large primes -/

/-- At an odd prime, when `a b c ≠ 0`, the valuation of the discriminant of the Frey curve of a
progression triple is twice the sum of the valuations of the normalized coefficients. -/
theorem padicValRat_progressionFreyCurve_Δ (hs : i + h = 2 * j) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2)
    (habc : tripleCoeffA n d i j h * tripleCoeffB n d i j h * tripleCoeffC n d i j h ≠ 0) :
    padicValRat p (progressionFreyCurve n d i j h).Δ =
      2 * (padicValInt p (tripleCoeffA n d i j h) + padicValInt p (tripleCoeffB n d i j h) +
        padicValInt p (tripleCoeffC n d i j h)) := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := (mul_ne_zero_iff.mp habc).imp_left mul_ne_zero_iff.mp
  have h16 : padicValRat p 16 = 0 := by
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num]
    exact_mod_cast padicValRat.prime_pow_eq_zero Nat.prime_two hp2 _
  rw [progressionFreyCurve_Δ hs]
  simp [padicValRat.mul, padicValRat.pow, h16, ha, hb, hc]

/-- In a primitive progression, a prime at least the length does not divide the normalizing gcd
of a progression triple. -/
theorem not_dvd_tripleGcd (hgcd : n.gcd d = 1) (hm : (i, j, h) ∈ progressionTriples k)
    {p : ℕ} (hk : k ≤ p) : ¬ (p : ℤ) ∣ tripleGcd n d i j h := by
  intro hp
  rw [mem_progressionTriples] at hm
  have := Int.eq_of_dvd_progressionTerm_of_length_le hgcd hk hm.1 hm.2.2.1
    (hp.trans (tripleGcd_dvd_progressionTerm_left ..))
    (hp.trans (tripleGcd_dvd_progressionTerm_right ..))
  omega

/-- **At a prime at least the length, the exponent of a primitive progression power divides the
valuation of the discriminant of the Frey curve of each progression triple.** -/
theorem dvd_padicValRat_progressionFreyCurve_Δ (hgcd : n.gcd d = 1)
    (hprod : ∏ r ∈ Finset.range k, n.progressionTerm d r = y ^ ℓ)
    (hm : (i, j, h) ∈ progressionTriples k) {p : ℕ} (hp : p.Prime) (hk : k ≤ p) :
    (ℓ : ℤ) ∣ padicValRat p (progressionFreyCurve n d i j h).Δ := by
  have := Fact.mk hp
  have hm' := (mem_progressionTriples ..).mp hm
  have hp2 : p ≠ 2 := by omega
  have hg := not_dvd_tripleGcd hgcd hm hk
  have hval (r : ℕ) (hr : r < k) : (ℓ : ℤ) ∣ padicValInt p (n.progressionTerm d r) :=
    Int.natCast_dvd_natCast.mpr (dvd_padicValInt_progressionTerm hgcd hprod hp hk hr)
  have ha : (ℓ : ℤ) ∣ padicValInt p (tripleCoeffA n d i j h) := by
    rw [← padicValInt.mul_of_not_dvd_left hg, tripleGcd_mul_tripleCoeffA]
    exact hval i hm'.1
  have hc : (ℓ : ℤ) ∣ padicValInt p (tripleCoeffC n d i j h) := by
    rw [← padicValInt.mul_of_not_dvd_left hg, tripleGcd_mul_tripleCoeffC]
    exact hval h hm'.2.2.1
  have h2 : ¬ (p : ℤ) ∣ -2 := by
    simpa [Int.natCast_dvd_ofNat] using hp.not_dvd_two_pow hp2 1
  have hb : (ℓ : ℤ) ∣ padicValInt p (tripleCoeffB n d i j h) := by
    rw [← padicValInt.mul_of_not_dvd_left hg, tripleGcd_mul_tripleCoeffB, neg_mul_eq_neg_mul,
      padicValInt.mul_of_not_dvd_left h2]
    exact hval j hm'.2.1
  rcases eq_or_ne (tripleCoeffA n d i j h * tripleCoeffB n d i j h * tripleCoeffC n d i j h) 0
    with h0 | h0
  · simp [progressionFreyCurve_Δ hm'.2.2.2.2, h0]
  rw [padicValRat_progressionFreyCurve_Δ hm'.2.2.2.2 hp2 h0]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add ha hb) hc) _

/-! ### Reduction at odd primes -/

section Reduction

open IsDedekindDomain

variable {v : HeightOneSpectrum ℤ}

/-- A prime ideal of `ℤ` contains the discriminant of the integral Frey curve of a progression
triple exactly when it contains `2 a b c`. -/
private theorem freyCurve_tripleCoeff_Δ_mem_iff (hs : i + h = 2 * j) {P : Ideal ℤ} [P.IsPrime] :
    (freyCurve (tripleCoeffA n d i j h) (tripleCoeffC n d i j h)).Δ ∈ P ↔
      2 * (tripleCoeffA n d i j h * tripleCoeffB n d i j h * tripleCoeffC n d i j h) ∈ P := by
  rw [freyCurve_Δ_eq_mul_sq, tripleCoeffB_eq_neg_add hs, show (16 : ℤ) = 2 ^ 4 by norm_num]
  have hP : P.IsPrime := ‹_›
  simp only [hP.mul_mem_iff_mem_or_mem, hP.pow_mem_iff_mem 2 two_pos,
    hP.pow_mem_iff_mem 4 (by norm_num), mul_neg, neg_mul, neg_mem_iff]
  tauto

/-- **The Frey curve of a progression triple has good reduction at a prime exactly when the prime
divides none of `2`, `a`, `b`, `c`.** -/
theorem hasGoodReduction_progressionFreyCurve_iff (hs : i + h = 2 * j) :
    (progressionFreyCurve n d i j h).HasGoodReduction (Localization.AtPrime v.asIdeal) ↔
      2 * (tripleCoeffA n d i j h * tripleCoeffB n d i j h * tripleCoeffC n d i j h) ∉
        v.asIdeal := by
  rw [progressionFreyCurve_eq_baseChange, hasGoodReduction_baseChange_iff_Δ_notMem,
    freyCurve_tripleCoeff_Δ_mem_iff hs]

/-- **At an odd prime, the Frey curve of a progression triple has multiplicative reduction exactly
when the prime divides `a b c`**, unless the three terms vanish. The coefficients `a` and `c` are
coprime, so `c₄` is a unit wherever the discriminant is not. -/
theorem hasMultiplicativeReduction_progressionFreyCurve_iff (hs : i + h = 2 * j)
    (hg : tripleGcd n d i j h ≠ 0) (hv : (2 : ℤ) ∉ v.asIdeal) :
    (progressionFreyCurve n d i j h).HasMultiplicativeReduction (Localization.AtPrime v.asIdeal) ↔
      tripleCoeffA n d i j h * tripleCoeffB n d i j h * tripleCoeffC n d i j h ∈ v.asIdeal := by
  have hΔ := freyCurve_tripleCoeff_Δ_mem_iff hs (n := n) (d := d) (P := v.asIdeal)
  rw [v.isPrime.mul_mem_iff_mem_or_mem, or_iff_right hv] at hΔ
  rw [progressionFreyCurve_eq_baseChange,
    hasMultiplicativeReduction_baseChange_iff_Δ_mem_and_c₄_notMem, hΔ, and_iff_left_iff_imp]
  exact fun habc ↦ (freyCurve_Δ_notMem_or_c₄_notMem (isCoprime_tripleCoeffA_tripleCoeffC hs hg)
    hv).resolve_left (not_not.mpr (hΔ.mpr habc))

/-- **The Frey curve of a progression triple is semistable at every odd prime**: its reduction there
is good or multiplicative, unless the three terms vanish. -/
theorem hasGoodReduction_or_hasMultiplicativeReduction_progressionFreyCurve (hs : i + h = 2 * j)
    (hg : tripleGcd n d i j h ≠ 0) (hv : (2 : ℤ) ∉ v.asIdeal) :
    (progressionFreyCurve n d i j h).HasGoodReduction (Localization.AtPrime v.asIdeal) ∨
      (progressionFreyCurve n d i j h).HasMultiplicativeReduction
        (Localization.AtPrime v.asIdeal) := by
  rw [progressionFreyCurve_eq_baseChange]
  exact hasGoodReduction_or_hasMultiplicativeReduction_baseChange_of_Δ_notMem_or_c₄_notMem _
    (freyCurve_Δ_notMem_or_c₄_notMem (isCoprime_tripleCoeffA_tripleCoeffC hs hg) hv)

/-- **The Frey curve of a progression triple is minimal at every odd prime**, unless the three
terms vanish. -/
theorem isMinimal_progressionFreyCurve (hs : i + h = 2 * j) (hg : tripleGcd n d i j h ≠ 0)
    (hv : (2 : ℤ) ∉ v.asIdeal) :
    IsMinimal (Localization.AtPrime v.asIdeal) (progressionFreyCurve n d i j h) :=
  (hasGoodReduction_or_hasMultiplicativeReduction_progressionFreyCurve hs hg hv).elim
    (·.toIsMinimal) (·.toIsMinimal)

end Reduction

end TauCeti.ProgressionPowers
