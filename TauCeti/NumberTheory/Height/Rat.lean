/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.MvPolynomial
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Heights of integer tuples and integer polynomials over `ℚ`

Mathlib's `Rat.mulHeight_eq_max_abs_of_gcd_eq_one` computes the height over `ℚ` of a tuple of
coprime integers as the largest absolute value of its entries. Every finite place contributes
at most `1` to the height of an integer tuple, so for an arbitrary nonzero integer tuple the
largest absolute value is still an upper bound for the height:

`H(x) ≤ maxᵢ |xᵢ|`, with equality if `gcd(x) = 1`.

The same holds for finitely supported integer vectors, and hence for the coefficient heights of
integer polynomials viewed over `ℚ`: for every `P ∈ ℤ[X₁, …, Xₙ]`,
`h(P) ≤ log maxμ |Pμ|`, with equality if the coefficients of `P` are coprime.

This is how an integer auxiliary polynomial with coefficients bounded by `B`, such as the one of
`TauCeti.exists_roth_auxiliary_polynomial`, gets the height bound `h(P) ≤ log B` required by
height estimates such as Roth's lemma.

In the other direction, a finite family of rationals of height at most `H` can be put over a
common denominator with explicit bounds: the denominator and the resulting integer numerators are
at most `H ^ N`, where `N` is the size of the family. This turns height bounds on rational
coordinates, structure constants or matrix entries into integrality statements with bounded
integers.

## Main results

* `Rat.exists_eq_mul_mulHeight_eq_iSup_abs`: a nonzero integer tuple `x` is `g y` for an integer
  `g ≠ 0` and an integer tuple `y` with `H(x) = maxᵢ |yᵢ|`.
* `Rat.mulHeight_le_max_abs`: `H(x) ≤ maxᵢ |xᵢ|` for a nonzero integer tuple `x`.
* `Rat.mulHeight_le_norm`: the same bound with the sup norm, `H(x) ≤ ‖x‖`.
* `Rat.exists_eq_mul_abs_le_mulHeight`: conversely, an integer tuple `x` is `g y` for an integer
  `g ≠ 0` and an integer tuple `y` with `|yᵢ| ≤ H(x)`.
* `Rat.den_le_mulHeight₁`, `Rat.log_den_le_logHeight₁`: the denominator of a rational number is
  at most its height.
* `Rat.abs_num_le_mulHeight₁`: likewise for the absolute value of the numerator.
* `Rat.mulHeight₁_intCast`: the height of an integer `n` is `max(|n|, 1)`.
* `Rat.mulHeight₁_le_max_one_abs_mul_den`: conversely, `H(q) ≤ max(1, |q|) den(q)`.
* `Rat.mulHeight₁_intCast_div_le`: `H(x / y) ≤ max(|x|, |y|)` for integers `x` and `y ≠ 0`, with
  equality for coprime `x` and `y` (`Rat.mulHeight₁_intCast_div_of_isCoprime`).
* `MvPolynomial.IsHomogeneous.max_abs_le_abs_eval_rpow_mul_mulHeight₁`: conversely, if `F` is an
  integer binary form of degree `n ≠ 0` with `F(x, y) ≠ 0`, then
  `max(|x|, |y|) ≤ |F(x, y)| ^ (1 / n) H(x / y)`.
* `Rat.prod_den_le_pow_card`, `Rat.exists_prod_den_mul_eq_intCast`: **from heights to integral
  forms.** If `N` rationals `xᵢ` have height at most `H`, then `D = ∏ᵢ den(xᵢ) ≤ H ^ N`, and every
  `D xᵢ` is an integer of absolute value at most `H ^ N`. The same holds for the least common
  multiple of the denominators (`Rat.lcm_den_le_pow_card`, `Rat.exists_lcm_den_mul_eq_intCast`),
  and for any common denominator at most `D`
  (`Rat.exists_natCast_mul_eq_intCast_of_le_prod_den`).
* `Rat.abs_padicValRat_mul_log_le_logHeight₁`, `Rat.abs_padicValRat_le_logHeight₁_div_log_two`:
  the `p`-adic valuation of a rational number is bounded by its logarithmic height,
  `|v_p(q)| log p ≤ h(q)`, and hence `|v_p(q)| ≤ h(q) / log 2`.
* `Finsupp.mulHeight_mapRange_intCast_le`, `Finsupp.mulHeight_mapRange_intCast_eq`: the bound,
  and the equality for coprime entries, for finitely supported integer vectors.
* `Finsupp.mulHeight_mapRange_intCast_le_of_abs_le`: `H(x) ≤ B` if all entries of the nonzero
  integer vector `x` are bounded by `B` in absolute value.
* `MvPolynomial.logHeight_map_intCast_le`, `MvPolynomial.logHeight_map_intCast_eq`: for an
  integer polynomial, `h(P) ≤ log maxμ |Pμ|`, with equality for coprime coefficients.
* `MvPolynomial.logHeight_map_intCast_le_log`: `h(P) ≤ log B` if all coefficients of the nonzero
  integer polynomial `P` are bounded by `B` in absolute value.
* `Polynomial.logHeight_map_intCast_le`, `Polynomial.logHeight_map_intCast_eq`,
  `Polynomial.logHeight_map_intCast_le_log`: the same for univariate polynomials, where coprime
  coefficients means that `P` is primitive.

## References

* L. Pottmeyer, [*Diophantine Approximation*](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf)
  (2022), §3.5.2.
-/

public section

open Height

namespace Rat

variable {ι : Type*} [Finite ι]

/-- A nonzero tuple of integers `x` is `g y` for a nonzero integer `g` and a tuple of integers `y`
such that the height of `x`, viewed over `ℚ`, is the largest `|y i|`. One takes `g = gcd(x)`. -/
theorem exists_eq_mul_mulHeight_eq_iSup_abs {x : ι → ℤ} (hx : x ≠ 0) :
    ∃ (g : ℤ) (y : ι → ℤ), g ≠ 0 ∧ (∀ i, x i = g * y i) ∧
      mulHeight (((↑) : ℤ → ℚ) ∘ x) = ↑(⨆ i, |y i|) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  -- Write `x = g • y` with `g = gcd(x) ≠ 0` and `gcd(y) = 1`.
  obtain ⟨y, hxy, hy⟩ := Finset.univ.extract_gcd x Finset.univ_nonempty
  have hg : Finset.univ.gcd x ≠ 0 := fun h ↦
    hi₀ (Finset.gcd_eq_zero_iff.mp h i₀ (Finset.mem_univ _))
  have hcast : ((↑) : ℤ → ℚ) ∘ x = ((Finset.univ.gcd x : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y) := by
    ext i
    simp [hxy i (Finset.mem_univ i)]
  refine ⟨_, y, hg, fun i ↦ hxy i (Finset.mem_univ i), ?_⟩
  rw [hcast, mulHeight_smul_eq_mulHeight _ (Int.cast_ne_zero.mpr hg),
    mulHeight_eq_max_abs_of_gcd_eq_one hy]

/-- The height of a nonzero tuple of integers, viewed as rational numbers, is at most the largest
absolute value of its entries. Equality holds for coprime entries, by
`Rat.mulHeight_eq_max_abs_of_gcd_eq_one`. -/
theorem mulHeight_le_max_abs {x : ι → ℤ} (hx : x ≠ 0) :
    mulHeight (((↑) : ℤ → ℚ) ∘ x) ≤ ⨆ i, |x i| := by
  obtain ⟨g, y, hg, hxy, hH⟩ := exists_eq_mul_mulHeight_eq_iSup_abs hx
  rw [hH]
  -- `|x i| = |g| |y i| ≥ |y i|`, since `g ≠ 0`.
  refine Int.cast_le.mpr (ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_)
  rw [hxy i, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hg)

omit [Finite ι] in
/-- The height of a nonzero tuple of integers, viewed as rational numbers, is at most its sup
norm. -/
theorem mulHeight_le_norm [Fintype ι] {x : ι → ℤ} (hx : x ≠ 0) :
    mulHeight (((↑) : ℤ → ℚ) ∘ x) ≤ ‖x‖ := by
  have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.mp hx; ⟨i⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |x i|)
  refine (mulHeight_le_max_abs hx).trans ?_
  rw [← hi, Int.cast_abs, ← Int.norm_eq_abs]
  exact norm_le_pi_norm x i

/-- **Primitive part of an integer tuple.** A tuple of integers `x` is `g y` for a nonzero integer
`g` and a tuple of integers `y` whose entries are at most the height of `x`, viewed over `ℚ`, in
absolute value. For `x ≠ 0` one may take `g = gcd(x)`, for which `H(x)` is the largest `|y i|`. -/
theorem exists_eq_mul_abs_le_mulHeight (x : ι → ℤ) :
    ∃ (g : ℤ) (y : ι → ℤ), g ≠ 0 ∧ (∀ i, x i = g * y i) ∧
      ∀ i, |(y i : ℝ)| ≤ mulHeight (((↑) : ℤ → ℚ) ∘ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, 0, one_ne_zero, fun i ↦ by simp, fun i ↦ by simp⟩
  obtain ⟨g, y, hg, hxy, hH⟩ := exists_eq_mul_mulHeight_eq_iSup_abs hx
  refine ⟨g, y, hg, hxy, fun i ↦ ?_⟩
  rw [hH, ← Int.cast_abs]
  exact Int.cast_le.mpr (le_ciSup (f := fun i ↦ |y i|) (Finite.bddAbove_range _) i)

/-- The logarithmic height of a tuple of integers, viewed as rational numbers, is at most the
logarithm of the largest absolute value of its entries. -/
theorem logHeight_le_max_abs (x : ι → ℤ) :
    logHeight (((↑) : ℤ → ℚ) ∘ x) ≤ Real.log ↑(⨆ i, |x i|) := by
  rcases eq_or_ne x 0 with rfl | hx
  · cases isEmpty_or_nonempty ι <;> simp [iSup_of_empty', Int.csSup_empty]
  rw [logHeight_eq_log_mulHeight]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_le_max_abs hx)

/-- The denominator of a rational number is at most its multiplicative height. -/
theorem den_le_mulHeight₁ (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ q := by
  rw [mulHeight₁_eq_max]
  exact_mod_cast le_max_right _ _

/-- The absolute value of the numerator of a rational number is at most its multiplicative
height. -/
theorem abs_num_le_mulHeight₁ (q : ℚ) : |(q.num : ℝ)| ≤ mulHeight₁ q := by
  simp [mulHeight₁_eq_max, Nat.cast_natAbs]

/-- The multiplicative height of an integer `n` is `max(|n|, 1)`. -/
@[simp]
theorem mulHeight₁_intCast (n : ℤ) : mulHeight₁ (n : ℚ) = max |(n : ℝ)| 1 := by
  simp [mulHeight₁_eq_max, Nat.cast_natAbs]

/-- The multiplicative height of a rational number `q` is at most `max 1 |q|` times its
denominator. -/
theorem mulHeight₁_le_max_one_abs_mul_den (q : ℚ) :
    mulHeight₁ q ≤ max 1 |(q : ℝ)| * q.den := by
  have hnum : (q.num : ℝ) = q * q.den := by
    rw [Rat.cast_def]
    field_simp
  rw [mulHeight₁_eq_max]
  push_cast
  refine max_le ?_ (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  rw [Nat.cast_natAbs, Int.cast_abs, hnum, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The multiplicative height of a quotient `x / y` of integers with `y ≠ 0` is at most
`max(|x|, |y|)`. -/
theorem mulHeight₁_intCast_div_le (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    mulHeight₁ ((x : ℚ) / y) ≤ max |(x : ℝ)| |(y : ℝ)| := by
  have hv : ![(x : ℚ), y] = ((↑) : ℤ → ℚ) ∘ ![x, y] := by
    ext i
    fin_cases i <;> simp
  rw [mulHeight₁_div_eq_mulHeight, hv]
  refine (mulHeight_le_max_abs (by simp [hy])).trans ?_
  rw [← Int.cast_abs, ← Int.cast_abs, ← Int.cast_max, Int.cast_le]
  exact ciSup_le fun i ↦ by fin_cases i <;> simp

/-- The multiplicative height of a quotient `x / y` of coprime integers is `max(|x|, |y|)`. This
includes `y = 0`, where `x = ±1` and `x / y = 0` has height `1`. -/
theorem mulHeight₁_intCast_div_of_isCoprime {x y : ℤ} (h : IsCoprime x y) :
    mulHeight₁ ((x : ℚ) / y) = max |(x : ℝ)| |(y : ℝ)| := by
  have hv : ![(x : ℚ), y] = ((↑) : ℤ → ℚ) ∘ ![x, y] := by
    ext i
    fin_cases i <;> simp
  -- `Finset.gcd` normalizes its entries, and `normalize y` is a unit multiple of `y`.
  have hg : Finset.univ.gcd ![x, y] = 1 := by
    have h' : IsCoprime x (_root_.normalize y) := by
      rw [normalize_apply]
      exact (isCoprime_mul_unit_right_right (Units.isUnit _) x y).mpr h
    simp only [Fin.univ_succ, Finset.univ_unique]
    simp [← Int.coe_gcd, Int.isCoprime_iff_gcd_eq_one.mp h']
  rw [mulHeight₁_div_eq_mulHeight, hv, mulHeight_eq_max_abs_of_gcd_eq_one hg, ← Int.cast_abs,
    ← Int.cast_abs, ← Int.cast_max, Int.cast_inj]
  exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
    (max_le (le_ciSup (f := fun i ↦ |![x, y] i|) (Finite.bddAbove_range _) 0)
      (le_ciSup (f := fun i ↦ |![x, y] i|) (Finite.bddAbove_range _) 1))

/-- The logarithm of the denominator of a rational number is at most its logarithmic height. -/
theorem log_den_le_logHeight₁ (q : ℚ) : Real.log q.den ≤ logHeight₁ q := by
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by positivity) (den_le_mulHeight₁ q)

/-- The `p`-adic valuation of a rational number is bounded by its logarithmic height:
`|v_p(q)| log p ≤ h(q)`. -/
theorem abs_padicValRat_mul_log_le_logHeight₁ (p : ℕ) (q : ℚ) :
    |(padicValRat p q : ℝ)| * Real.log p ≤ logHeight₁ q := by
  set u := padicValNat p q.num.natAbs
  set v := padicValNat p q.den
  have hnum : u * Real.log p ≤ logHeight₁ q := by
    refine (TauCeti.padicValNat_mul_log_le_log p _).trans ?_
    rcases eq_or_ne q.num.natAbs 0 with h | h
    · simp [h, zero_le_logHeight₁]
    rw [logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_max]
    exact Real.log_le_log (by positivity) (by exact_mod_cast le_max_left _ _)
  have hden : v * Real.log p ≤ logHeight₁ q :=
    (TauCeti.padicValNat_mul_log_le_log p _).trans (log_den_le_logHeight₁ q)
  have hp := Real.log_natCast_nonneg p
  rw [padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  simp only [← Nat.padicValNat_def]
  calc |(u : ℝ) - v| * Real.log p ≤ max (u : ℝ) v * Real.log p := by
        gcongr
        exact abs_sub_le_of_nonneg_of_le (by positivity) (le_max_left _ _) (by positivity)
          (le_max_right _ _)
    _ ≤ logHeight₁ q := by
        rw [max_mul_of_nonneg _ _ hp]
        exact max_le hnum hden

/-- The `p`-adic valuation of a rational number is bounded by its logarithmic height:
`|v_p(q)| ≤ h(q) / log 2`. -/
theorem abs_padicValRat_le_logHeight₁_div_log_two (p : ℕ) (q : ℚ) :
    |(padicValRat p q : ℝ)| ≤ logHeight₁ q / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases lt_or_ge p 2 with hp | hp
  · -- For `p ≤ 1` the valuation vanishes identically.
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp [padicValRat_def, padicValInt, multiplicity_zero_left,
      div_nonneg (zero_le_logHeight₁ q) hlog2.le]
  rw [le_div_iff₀ hlog2]
  refine le_trans ?_ (abs_padicValRat_mul_log_le_logHeight₁ p q)
  gcongr
  exact_mod_cast hp

/-! ### From heights to integral forms

A family `x` of rationals is in *integral form* with denominator `D` when every `D * x i` is an
integer. The results below convert a height bound into an integral form: if `N` rationals have
height at most `H`, then the product `D` of their denominators, and any common denominator
at most `D` such as the least common multiple of the denominators, is at most `H ^ N`, and
every `D * x i` is an integer of absolute value at most `H ^ N`. Conversely, if `D * q = z` for
integers `D ≠ 0` and `z`, then `Rat.mulHeight₁_intCast_div_le` bounds the height of `q = z / D`
by `max(|z|, |D|)`. -/

section IntegralForm

omit [Finite ι]

variable {x : ι → ℚ} {H : ℝ}

/-- If the rationals `x i`, `i ∈ s`, have height at most `H`, the product of their denominators
is at most `H ^ #s`. -/
theorem prod_den_le_pow_card {s : Finset ι} (hx : ∀ i ∈ s, mulHeight₁ (x i) ≤ H) :
    ((∏ i ∈ s, (x i).den : ℕ) : ℝ) ≤ H ^ s.card := by
  push_cast
  calc ∏ i ∈ s, ((x i).den : ℝ) ≤ ∏ _i ∈ s, H := by
        gcongr with i hi
        exact (den_le_mulHeight₁ (x i)).trans (hx i hi)
    _ = H ^ s.card := Finset.prod_const H

/-- The least common multiple of the denominators of the rationals `x i`, `i ∈ s`, is at most the
product of these denominators. -/
theorem lcm_den_le_prod_den (s : Finset ι) :
    (s.lcm fun i ↦ (x i).den) ≤ ∏ i ∈ s, (x i).den :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (x i).den_pos) (Finset.lcm_dvd_prod _ _)

/-- If the rationals `x i`, `i ∈ s`, have height at most `H`, the least common multiple of their
denominators is at most `H ^ #s`. -/
theorem lcm_den_le_pow_card {s : Finset ι} (hx : ∀ i ∈ s, mulHeight₁ (x i) ≤ H) :
    ((s.lcm fun i ↦ (x i).den : ℕ) : ℝ) ≤ H ^ s.card :=
  (Nat.cast_le.mpr (lcm_den_le_prod_den s)).trans (prod_den_le_pow_card hx)

variable [Fintype ι]

/-- If `N` rationals have height at most `H`, then each of them times the product of all their
denominators has absolute value at most `H ^ N`. -/
theorem abs_prod_den_mul_le_pow_card (hx : ∀ i, mulHeight₁ (x i) ≤ H) (i : ι) :
    |((∏ j, (x j).den : ℕ) : ℝ) * x i| ≤ H ^ Fintype.card ι := by
  classical
  have hnum : ((x i).den : ℝ) * x i = (x i).num := by exact_mod_cast den_mul_eq_num (x i)
  have hH : 0 ≤ H := zero_le_one.trans ((one_le_mulHeight₁ (x i)).trans (hx i))
  calc |((∏ j, (x j).den : ℕ) : ℝ) * x i|
      = |((x i).num : ℝ)| * ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℝ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nat.cast_mul, mul_right_comm, hnum,
          abs_mul, Nat.abs_cast]
    _ ≤ H * H ^ (Finset.univ.erase i).card :=
        mul_le_mul ((abs_num_le_mulHeight₁ (x i)).trans (hx i))
          (prod_den_le_pow_card fun j _ ↦ hx j) (by positivity) hH
    _ = H ^ Fintype.card ι := by
        rw [← pow_succ', Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]

/-- **Height to integral form.** Let `x` be a family of `N` rationals of height at most `H`, and
let `D` be a common denominator of the `x i` that is at most the product of their denominators,
such as that product or the least common multiple of the denominators. Then every `D * x i` is
an integer of absolute value at most `H ^ N`. -/
theorem exists_natCast_mul_eq_intCast_of_le_prod_den (hx : ∀ i, mulHeight₁ (x i) ≤ H) {D : ℕ}
    (hdvd : ∀ i, (x i).den ∣ D) (hD : D ≤ ∏ i, (x i).den) (i : ι) :
    ∃ z : ℤ, (D : ℚ) * x i = z ∧ |(z : ℝ)| ≤ H ^ Fintype.card ι := by
  obtain ⟨c, hc⟩ := hdvd i
  have h : (D : ℚ) * x i = ((x i).num * c : ℤ) := by
    rw [hc, Nat.cast_mul, mul_right_comm, den_mul_eq_num]
    push_cast
    ring
  refine ⟨_, h, ?_⟩
  have hz : (((x i).num * c : ℤ) : ℝ) = (D : ℝ) * x i := by exact_mod_cast h.symm
  rw [hz]
  refine le_trans ?_ (abs_prod_den_mul_le_pow_card hx i)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
  gcongr

/-- **Height to integral form.** If `N` rationals have height at most `H` and `D` is the product
of their denominators, every `D * x i` is an integer of absolute value at most `H ^ N`. -/
theorem exists_prod_den_mul_eq_intCast (hx : ∀ i, mulHeight₁ (x i) ≤ H) (i : ι) :
    ∃ z : ℤ, ((∏ j, (x j).den : ℕ) : ℚ) * x i = z ∧ |(z : ℝ)| ≤ H ^ Fintype.card ι :=
  exists_natCast_mul_eq_intCast_of_le_prod_den hx
    (fun j ↦ Finset.dvd_prod_of_mem (fun k ↦ (x k).den) (Finset.mem_univ j)) le_rfl i

/-- **Height to integral form.** If `N` rationals have height at most `H` and `D` is the least
common multiple of their denominators, every `D * x i` is an integer of absolute value at most
`H ^ N`. -/
theorem exists_lcm_den_mul_eq_intCast (hx : ∀ i, mulHeight₁ (x i) ≤ H) (i : ι) :
    ∃ z : ℤ, ((Finset.univ.lcm fun j ↦ (x j).den : ℕ) : ℚ) * x i = z ∧
      |(z : ℝ)| ≤ H ^ Fintype.card ι :=
  exists_natCast_mul_eq_intCast_of_le_prod_den hx
    (fun j ↦ Finset.dvd_lcm (f := fun k ↦ (x k).den) (Finset.mem_univ j))
    (lcm_den_le_prod_den Finset.univ) i

end IntegralForm

end Rat

namespace Finsupp

variable {α : Type*}

/-- The height over `ℚ` of an integer vector is the height of its restriction to its support. -/
private theorem mulHeight_mapRange_intCast_eq_support (x : α →₀ ℤ) :
    (x.mapRange ((↑) : ℤ → ℚ) Int.cast_zero).mulHeight =
      Height.mulHeight (((↑) : ℤ → ℚ) ∘ fun a : x.support ↦ x a) := by
  rw [mulHeight_eq_of_support_subset _ x.support support_mapRange]
  exact congrArg Height.mulHeight (funext fun a ↦ mapRange_apply ..)

/-- The height over `ℚ` of a nonzero finitely supported integer vector is at most the largest
absolute value of its entries. -/
theorem mulHeight_mapRange_intCast_le {x : α →₀ ℤ} (hx : x ≠ 0) :
    (x.mapRange ((↑) : ℤ → ℚ) Int.cast_zero).mulHeight ≤ x.support.sup fun a ↦ (x a).natAbs := by
  obtain ⟨a₀, ha₀⟩ := support_nonempty_iff.mpr hx
  have : Nonempty x.support := ⟨⟨a₀, ha₀⟩⟩
  have hx' : (fun a : x.support ↦ x a) ≠ 0 := fun h ↦ mem_support_iff.mp ha₀ (congrFun h ⟨a₀, ha₀⟩)
  rw [mulHeight_mapRange_intCast_eq_support]
  refine (Rat.mulHeight_le_max_abs hx').trans ?_
  rw [← Int.cast_natCast, Int.cast_le]
  refine ciSup_le fun a ↦ ?_
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact Finset.le_sup (f := fun a ↦ (x a).natAbs) a.prop

/-- If the entries of a nonzero finitely supported integer vector are bounded by `B` in absolute
value, then its height over `ℚ` is at most `B`. -/
theorem mulHeight_mapRange_intCast_le_of_abs_le {x : α →₀ ℤ} (hx : x ≠ 0) {B : ℝ}
    (hB : ∀ a, |(x a : ℝ)| ≤ B) : (x.mapRange ((↑) : ℤ → ℚ) Int.cast_zero).mulHeight ≤ B := by
  obtain ⟨a, -, hsup⟩ :=
    Finset.exists_mem_eq_sup _ (support_nonempty_iff.mpr hx) fun a ↦ (x a).natAbs
  refine (mulHeight_mapRange_intCast_le hx).trans ?_
  rw [hsup, Nat.cast_natAbs, Int.cast_abs]
  exact hB a

/-- The height over `ℚ` of a finitely supported integer vector with coprime entries is the largest
absolute value of its entries. -/
theorem mulHeight_mapRange_intCast_eq {x : α →₀ ℤ} (hx : x.support.gcd x = 1) :
    (x.mapRange ((↑) : ℤ → ℚ) Int.cast_zero).mulHeight = x.support.sup fun a ↦ (x a).natAbs := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨a, ha, hsup⟩ :=
    Finset.exists_mem_eq_sup _ (support_nonempty_iff.mpr hx0) fun a ↦ (x a).natAbs
  have : Nonempty x.support := ⟨⟨a, ha⟩⟩
  have hgcd : (Finset.univ : Finset x.support).gcd (fun a ↦ x a) = 1 := by
    classical
    rwa [Finset.univ_eq_attach, ← Function.comp_def x Subtype.val, ← Finset.gcd_image,
      Finset.attach_image_val]
  refine (mulHeight_mapRange_intCast_le hx0).antisymm ?_
  rw [mulHeight_mapRange_intCast_eq_support, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd, hsup,
    ← Int.cast_natCast, Int.cast_le, Int.natCast_natAbs]
  exact le_ciSup (f := fun b : x.support ↦ |x b|) (Finite.bddAbove_range _) ⟨a, ha⟩

end Finsupp

namespace MvPolynomial

variable {σ : Type*} {P : MvPolynomial σ ℤ}

private theorem mulHeight_map_intCast_eq_finsupp (P : MvPolynomial σ ℤ) :
    (P.map (Int.castRingHom ℚ)).mulHeight =
      ((AddMonoidAlgebra.coeff P).mapRange ((↑) : ℤ → ℚ) Int.cast_zero).mulHeight := by
  rw [mulHeight_eq_finsupp]
  refine congrArg Finsupp.mulHeight (Finsupp.ext fun m ↦ ?_)
  simp [coeff_map]

/-- The height over `ℚ` of a nonzero integer polynomial is at most the largest absolute value of
its coefficients. -/
theorem mulHeight_map_intCast_le (hP : P ≠ 0) :
    (P.map (Int.castRingHom ℚ)).mulHeight ≤ P.support.sup fun m ↦ (P.coeff m).natAbs := by
  rw [mulHeight_map_intCast_eq_finsupp]
  exact Finsupp.mulHeight_mapRange_intCast_le (by simpa using hP)

/-- The height over `ℚ` of an integer polynomial with coprime coefficients is the largest absolute
value of its coefficients. -/
theorem mulHeight_map_intCast_eq (hP : P.support.gcd P.coeff = 1) :
    (P.map (Int.castRingHom ℚ)).mulHeight = P.support.sup fun m ↦ (P.coeff m).natAbs := by
  rw [mulHeight_map_intCast_eq_finsupp]
  exact Finsupp.mulHeight_mapRange_intCast_eq hP

/-- **Pottmeyer, §3.5.2.** The logarithmic height over `ℚ` of an integer polynomial is at most
the logarithm of the largest absolute value of its coefficients. -/
theorem logHeight_map_intCast_le (P : MvPolynomial σ ℤ) :
    (P.map (Int.castRingHom ℚ)).logHeight ≤
      Real.log ((P.support.sup fun m ↦ (P.coeff m).natAbs : ℕ) : ℝ) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rw [logHeight_eq_log_mulHeight]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_map_intCast_le hP)

/-- The logarithmic height over `ℚ` of an integer polynomial with coprime coefficients is the
logarithm of the largest absolute value of its coefficients. -/
theorem logHeight_map_intCast_eq (hP : P.support.gcd P.coeff = 1) :
    (P.map (Int.castRingHom ℚ)).logHeight =
      Real.log ((P.support.sup fun m ↦ (P.coeff m).natAbs : ℕ) : ℝ) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_map_intCast_eq hP]

/-- If the coefficients of a nonzero integer polynomial `P` are bounded by `B` in absolute value,
then the logarithmic height of `P` over `ℚ` is at most `log B`. -/
theorem logHeight_map_intCast_le_log (hP : P ≠ 0) {B : ℝ}
    (hB : ∀ m, |(P.coeff m : ℝ)| ≤ B) :
    (P.map (Int.castRingHom ℚ)).logHeight ≤ Real.log B := by
  rw [logHeight_eq_log_mulHeight]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [mulHeight_map_intCast_eq_finsupp]
  exact Finsupp.mulHeight_mapRange_intCast_le_of_abs_le (by simpa using hP) hB

end MvPolynomial

namespace Polynomial

variable {P : ℤ[X]}

private theorem mulHeight_map_intCast_eq_finsupp (P : ℤ[X]) :
    (P.map (Int.castRingHom ℚ)).mulHeight =
      (P.coeff.mapRange ((↑) : ℤ → ℚ) Int.cast_zero).mulHeight := by
  rw [mulHeight_eq_finsupp]
  refine congrArg Finsupp.mulHeight (Finsupp.ext fun n ↦ ?_)
  simp [coeff_map]

/-- The height over `ℚ` of a nonzero integer polynomial is at most the largest absolute value of
its coefficients. -/
theorem mulHeight_map_intCast_le (hP : P ≠ 0) :
    (P.map (Int.castRingHom ℚ)).mulHeight ≤ P.support.sup fun n ↦ (P.coeff n).natAbs := by
  rw [mulHeight_map_intCast_eq_finsupp]
  exact Finsupp.mulHeight_mapRange_intCast_le (by simpa using hP)

/-- The height over `ℚ` of a primitive integer polynomial is the largest absolute value of its
coefficients. -/
theorem mulHeight_map_intCast_eq (hP : P.IsPrimitive) :
    (P.map (Int.castRingHom ℚ)).mulHeight = P.support.sup fun n ↦ (P.coeff n).natAbs := by
  rw [mulHeight_map_intCast_eq_finsupp]
  exact Finsupp.mulHeight_mapRange_intCast_eq (isPrimitive_iff_content_eq_one.mp hP)

/-- The logarithmic height over `ℚ` of an integer polynomial is at most the logarithm of the
largest absolute value of its coefficients. -/
theorem logHeight_map_intCast_le (P : ℤ[X]) :
    (P.map (Int.castRingHom ℚ)).logHeight ≤
      Real.log ((P.support.sup fun n ↦ (P.coeff n).natAbs : ℕ) : ℝ) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rw [logHeight_eq_log_mulHeight]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_map_intCast_le hP)

/-- The logarithmic height over `ℚ` of a primitive integer polynomial is the logarithm of the
largest absolute value of its coefficients. -/
theorem logHeight_map_intCast_eq (hP : P.IsPrimitive) :
    (P.map (Int.castRingHom ℚ)).logHeight =
      Real.log ((P.support.sup fun n ↦ (P.coeff n).natAbs : ℕ) : ℝ) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_map_intCast_eq hP]

/-- If the coefficients of a nonzero integer polynomial `P` are bounded by `B` in absolute value,
then the logarithmic height of `P` over `ℚ` is at most `log B`. -/
theorem logHeight_map_intCast_le_log (hP : P ≠ 0) {B : ℝ}
    (hB : ∀ n, |(P.coeff n : ℝ)| ≤ B) :
    (P.map (Int.castRingHom ℚ)).logHeight ≤ Real.log B := by
  rw [logHeight_eq_log_mulHeight]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [mulHeight_map_intCast_eq_finsupp]
  exact Finsupp.mulHeight_mapRange_intCast_le_of_abs_le (by simpa using hP)
    hB

end Polynomial

namespace MvPolynomial.IsHomogeneous

/-- **The size of an integer point from the height of its ratio.** Let `F` be a binary form of
degree `n ≠ 0` with integer coefficients and let `x, y` be integers with `F(x, y) ≠ 0`. Then
`max(|x|, |y|) ≤ |F(x, y)| ^ (1 / n) H(x / y)`. In particular a height bound for the ratios
`x / y` of the solutions of a Thue equation `F(x, y) = m` bounds the solutions themselves. -/
theorem max_abs_le_abs_eval_rpow_mul_mulHeight₁ {F : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hF : F.IsHomogeneous n) (hn : n ≠ 0) {x y : ℤ} (h : eval ![x, y] F ≠ 0) :
    max |(x : ℝ)| |(y : ℝ)| ≤
      |(eval ![x, y] F : ℝ)| ^ (1 / (n : ℝ)) * mulHeight₁ ((x : ℚ) / y) := by
  classical
  -- Write `![x, y] = d • w` with `d = gcd(x, y)` and `gcd(w) = 1`.
  obtain ⟨w, hvw, hw⟩ := Finset.univ.extract_gcd ![x, y] Finset.univ_nonempty
  set d := Finset.univ.gcd ![x, y]
  have hdw : ![x, y] = d • w := _root_.funext fun i ↦ by simp [← hvw i (Finset.mem_univ i)]
  have heval : eval ![x, y] F = d ^ n * eval w F := by rw [hdw, hF.eval_smul]
  have hd : d ≠ 0 := by
    rintro hd
    rw [heval, hd, zero_pow hn, zero_mul] at h
    exact h rfl
  -- `|d| ≤ |F(x, y)| ^ (1 / n)`, since `dⁿ` divides `F(x, y) ≠ 0`.
  have hdF : |(d : ℝ)| ≤ |(eval ![x, y] F : ℝ)| ^ (1 / (n : ℝ)) := by
    have hdn : |(d : ℝ)| ^ n ≤ |(eval ![x, y] F : ℝ)| := by
      rw [heval, Int.cast_mul, abs_mul, Int.cast_pow, abs_pow]
      refine le_mul_of_one_le_right (by positivity) ?_
      exact_mod_cast Int.one_le_abs (right_ne_zero_of_mul (heval ▸ h))
    rw [one_div, ← Real.pow_rpow_inv_natCast (abs_nonneg (d : ℝ)) hn]
    exact Real.rpow_le_rpow (by positivity) hdn (by positivity)
  -- `H(x / y) = max(|w 0|, |w 1|)`, since `x / y = w 0 / w 1` with `w` coprime.
  have hH : mulHeight₁ ((x : ℚ) / y) = ((⨆ i, |w i| : ℤ) : ℝ) := by
    have hcast : ![(x : ℚ), y] = (d : ℚ) • (((↑) : ℤ → ℚ) ∘ w) := by
      ext i
      rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← Int.cast_mul,
        ← hvw i (Finset.mem_univ i)]
      fin_cases i <;> simp
    rw [mulHeight₁_div_eq_mulHeight, hcast, mulHeight_smul_eq_mulHeight _ (Int.cast_ne_zero.mpr hd),
      Rat.mulHeight_eq_max_abs_of_gcd_eq_one hw]
  have hcoord (i : Fin 2) : |((![x, y] i : ℤ) : ℝ)| ≤ |(d : ℝ)| * mulHeight₁ ((x : ℚ) / y) := by
    rw [hdw, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, hH]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Int.cast_abs]
    exact_mod_cast le_ciSup (Finite.bddAbove_range fun i ↦ |w i|) i
  refine (max_le (by simpa using hcoord 0) (by simpa using hcoord 1)).trans ?_
  exact mul_le_mul_of_nonneg_right hdF (mulHeight₁_nonneg _)

end MvPolynomial.IsHomogeneous
