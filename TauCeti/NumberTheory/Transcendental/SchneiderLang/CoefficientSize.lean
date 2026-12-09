/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.Transcendental.SchneiderLang.Auxiliary
import TauCeti.Analysis.SpecialFunctions.Exponential.MulPow
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.NumberTheory.Height.House
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Arithmetic of the Taylor coefficients of the Schneider–Lang auxiliary family

Let `x i` be the generators of the frequencies of the Schneider–Lang auxiliary family and let
`y j` be points of `ℂⁿ`. Suppose that the coordinates of the `x i`, the first `d₀` coordinates of
the `y j` and the numbers `exp (x i · y j)` are the images, under an embedding `ι₀ : K →+* ℂ` of a
number field, of elements whose multiples by a natural number `δ` are algebraic integers of house
at most `G`. For an auxiliary function `F` with integer coefficients of absolute value at most
`exp N`, a point `s · y = ∑ j, s j • y j` with `s j ≤ S₁` and an order `σ` of total degree `M`,
the number `σ! · mvTaylorCoeff F (s · y) σ` is then the image of some `θ ∈ K` for which
`δ ^ a (M) * θ` is an algebraic integer of house at most `H (M)`. Liouville's inequality bounds a
nonzero coefficient from below: `1 ≤ Λ (M) * ‖mvTaylorCoeff F (s · y) σ‖`.

## Main definitions

* `TauCeti.SchneiderLang.auxiliaryDenomExponent`: the exponent `a (M) = d₀ T + M + d₁ n T S₁`.
* `TauCeti.SchneiderLang.auxiliaryHouseBound`: the bound `H (M)` for the house.
* `TauCeti.SchneiderLang.auxiliaryLiouvilleBound`: the factor
  `Λ (M) = M ^ M δ ^ a (M) H (M) ^ (D - 1)` of Liouville's inequality, where `D = [K : ℚ]`.

## Main results

* `TauCeti.SchneiderLang.exists_map_eq_prod_factorial_mul_mvTaylorCoeff_auxiliaryFunction`: `σ!`
  times the Taylor coefficients at `s · y` are algebraic, of size `(a (M), H (M))`.
* `TauCeti.SchneiderLang.one_le_auxiliaryLiouvilleBound_mul_norm_mvTaylorCoeff`: Liouville's
  inequality for these coefficients.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326,
  Springer, 2000, §4.6, step 2, with Lemma 4.9 and inequality (4.14).
* M. Karatarakis, `mkaratarakis/mathlib4`, branch `baker`, commit `1d51891b5b`,
  `Mathlib/NumberTheory/Transcendental/Baker/Criterion.lean` (Apache 2.0), for the value `thetaK`
  of the coefficients in the number field and its size.
-/

public section

open Finset NumberField
open scoped Nat

namespace TauCeti.SchneiderLang

variable {n d₀ d₁ T S₁ : ℕ}

/-! ### The exponent of the denominator and the bound for the house -/

/-- The exponent `a (M) = d₀ T + M + d₁ n T S₁` of the common denominator that clears the
denominators of `σ!` times the Taylor coefficients of total degree `M`, at the points `s · y` with
`s j ≤ S₁`, of an auxiliary function with cutoff `T`. -/
def auxiliaryDenomExponent (n d₀ d₁ T S₁ M : ℕ) : ℕ :=
  d₀ * T + M + d₁ * n * T * S₁

theorem auxiliaryDenomExponent_def (n d₀ d₁ T S₁ M : ℕ) :
    auxiliaryDenomExponent n d₀ d₁ T S₁ M = d₀ * T + M + d₁ * n * T * S₁ := (rfl)

@[simp]
theorem auxiliaryDenomExponent_zero (n d₀ d₁ T S₁ : ℕ) :
    auxiliaryDenomExponent n d₀ d₁ T S₁ 0 = d₀ * T + d₁ * n * T * S₁ := (rfl)

/-- One more derivative costs one more power of the denominator. -/
theorem auxiliaryDenomExponent_succ (n d₀ d₁ T S₁ M : ℕ) :
    auxiliaryDenomExponent n d₀ d₁ T S₁ (M + 1) = auxiliaryDenomExponent n d₀ d₁ T S₁ M + 1 := by
  simp only [auxiliaryDenomExponent_def]
  ring

theorem auxiliaryDenomExponent_mono (n d₀ d₁ T S₁ : ℕ) :
    Monotone (auxiliaryDenomExponent n d₀ d₁ T S₁) := fun M M' hM ↦ by
  simp only [auxiliaryDenomExponent_def]
  gcongr

/-- The bound `H (M)` for the house of `δ ^ a (M)` times `σ!` times the Taylor coefficients of
total degree `M`, at the points `s · y` with `s j ≤ S₁`, of an auxiliary function with cutoff `T`
and integer coefficients of absolute value at most `exp N`; the data have denominator `δ` and
houses at most `G`. -/
noncomputable def auxiliaryHouseBound (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (M : ℕ) : ℝ :=
  ((T : ℝ) + 1) ^ (d₀ + d₁) * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M * Real.exp N *
    ((δ : ℝ) ^ 2 * M + n * S₁ * G + 1) ^ (d₀ * T) * (d₁ * T * G + 1) ^ M *
      G ^ (d₁ * n * T * S₁)

theorem auxiliaryHouseBound_def (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (M : ℕ) :
    auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M =
      ((T : ℝ) + 1) ^ (d₀ + d₁) * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M * Real.exp N *
        ((δ : ℝ) ^ 2 * M + n * S₁ * G + 1) ^ (d₀ * T) * (d₁ * T * G + 1) ^ M *
          G ^ (d₁ * n * T * S₁) := (rfl)

/-- For nonnegative `G` the bound `H (M)` is nonnegative. -/
theorem auxiliaryHouseBound_nonneg (n d₀ d₁ T S₁ δ : ℕ) {G : ℝ} (hG : 0 ≤ G) (N : ℝ) (M : ℕ) :
    0 ≤ auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M := by
  rw [auxiliaryHouseBound_def]
  positivity

/-- For a positive denominator and nonnegative `G` the bound `H (M)` is nondecreasing in `M`. -/
theorem auxiliaryHouseBound_mono (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G : ℝ} (hG : 0 ≤ G)
    (N : ℝ) : Monotone (auxiliaryHouseBound n d₀ d₁ T S₁ δ G N) := fun M M' hM ↦ by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have ha := auxiliaryDenomExponent_mono n d₀ d₁ T S₁ hM
  have hW : (1 : ℝ) ≤ d₁ * T * G + 1 := le_add_of_nonneg_left (by positivity)
  simp only [auxiliaryHouseBound_def]
  gcongr

/-- For a positive denominator, `G ≥ 1` and `N ≥ 0` the bound `H (M)` is at least `1`. -/
theorem one_le_auxiliaryHouseBound (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G N : ℝ}
    (hG : 1 ≤ G) (hN : 0 ≤ N) (M : ℕ) : 1 ≤ auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M := by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have : 0 ≤ G := zero_le_one.trans hG
  have h₁ : (1 : ℝ) ≤ ((T : ℝ) + 1) ^ (d₀ + d₁) :=
    one_le_pow₀ (le_add_of_nonneg_left T.cast_nonneg)
  have h₂ : (1 : ℝ) ≤ ((δ : ℝ) ^ 2 * M + n * S₁ * G + 1) ^ (d₀ * T) :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have h₃ : (1 : ℝ) ≤ (d₁ * T * G + 1) ^ M := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  rw [auxiliaryHouseBound_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hδ')) (Real.one_le_exp hN)) h₂) h₃)
    (one_le_pow₀ hG)

/-- The factor `Λ (M) = M ^ M δ ^ a (M) H (M) ^ (D - 1)` of Liouville's inequality for the Taylor
coefficients of total degree `M` over a number field of degree `D`. The power `M ^ M` bounds
`σ!`, and `0 ^ 0 = 1`. -/
noncomputable def auxiliaryLiouvilleBound (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (D M : ℕ) : ℝ :=
  (M : ℝ) ^ M * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M *
    auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M ^ (D - 1)

theorem auxiliaryLiouvilleBound_def (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (D M : ℕ) :
    auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N D M =
      (M : ℝ) ^ M * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M *
        auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M ^ (D - 1) := (rfl)

/-- For a positive denominator and nonnegative `G` the factor `Λ (M)` is nondecreasing in `M`. -/
theorem auxiliaryLiouvilleBound_mono (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G : ℝ}
    (hG : 0 ≤ G) (N : ℝ) (D : ℕ) :
    Monotone (auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N D) := fun M M' hM ↦ by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have ha := auxiliaryDenomExponent_mono n d₀ d₁ T S₁ hM
  have hH := auxiliaryHouseBound_mono n d₀ d₁ T S₁ hδ hG N hM
  have hH₀ := auxiliaryHouseBound_nonneg n d₀ d₁ T S₁ δ hG N M
  have hpow : (M : ℝ) ^ M ≤ (M' : ℝ) ^ M' := mod_cast Nat.pow_self_mono hM
  simp only [auxiliaryLiouvilleBound_def]
  exact mul_le_mul (mul_le_mul hpow (pow_le_pow_right₀ hδ' ha) (by positivity) (by positivity))
    (pow_le_pow_left₀ hH₀ hH _) (pow_nonneg hH₀ _) (by positivity)

/-- For a positive denominator, `G ≥ 1` and `N ≥ 0` the factor `Λ (M)` is at least `1`. -/
theorem one_le_auxiliaryLiouvilleBound (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G N : ℝ}
    (hG : 1 ≤ G) (hN : 0 ≤ N) (D M : ℕ) :
    1 ≤ auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N D M := by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have hpow : (1 : ℝ) ≤ (M : ℝ) ^ M := mod_cast Nat.pow_self_pos
  rw [auxiliaryLiouvilleBound_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow (one_le_pow₀ hδ'))
    (one_le_pow₀ (one_le_auxiliaryHouseBound n d₀ d₁ T S₁ hδ hG hN M))

/-! ### The Taylor coefficients at `s · y`, computed in a field -/

/-- At the point `s · y` the exponential of an auxiliary frequency is a product of powers of the
numbers `exp (x i · y j)`. -/
private theorem cexp_sum_auxiliaryFrequency_mul (x : Fin d₁ → Fin n → ℂ) (y : Fin n → Fin n → ℂ)
    (t : Fin d₁ → Fin (T + 1)) (s : Fin n → ℕ) :
    Complex.exp (∑ v, auxiliaryFrequency x t v * (∑ j, s j • y j) v) =
      ∏ i, ∏ j, Complex.exp (∑ v, x i v * y j v) ^ ((t i : ℕ) * s j) := by
  simp only [← Complex.exp_natCast_mul, ← Complex.exp_sum]
  congr 1
  simp only [auxiliaryFrequency_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Nat.cast_mul, sum_mul, mul_sum]
  refine (sum_comm.trans (sum_congr rfl fun j _ ↦ sum_comm)).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun v _ ↦ by ring

variable {K : Type*} [Field K]

/-- The number `σ! · mvTaylorCoeff F (s · y) σ` computed in a field `K`, for the auxiliary function
`F` with integer coefficients `p`: the `X i v` stand for the coordinates of the generators of the
frequencies, the `E i j` for the numbers `exp (x i · y j)`, and `P v` for the coordinates of the
point `s · y`. -/
private noncomputable def coeffValue (h : d₀ ≤ n) (X E : Fin d₁ → Fin n → K) (P : Fin n → K)
    (p : AuxiliaryIndex d₀ d₁ T → ℤ) (s σ : Fin n → ℕ) : K :=
  ∑ a, (p a : K) * ((∏ i, ∏ j, E i j ^ ((a.2 i : ℕ) * s j)) *
    ∏ v, ∑ k ∈ range (σ v + 1),
      (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
        P v ^ (auxiliaryExponent h a.1 v - k) * (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k))

/-- Under a ring homomorphism to `ℂ` that sends the data to the coordinates of the `x i`, to the
numbers `exp (x i · y j)` and to the first `d₀` coordinates of `s · y`, the value `coeffValue` is
sent to `σ!` times the Taylor coefficient of order `σ` at `s · y`. -/
private theorem map_coeffValue (ι₀ : K →+* ℂ) (h : d₀ ≤ n) {x : Fin d₁ → Fin n → ℂ}
    {y : Fin n → Fin n → ℂ} {X E : Fin d₁ → Fin n → K} {P : Fin n → K} {s : Fin n → ℕ}
    (hX : ∀ i v, ι₀ (X i v) = x i v)
    (hE : ∀ i j, ι₀ (E i j) = Complex.exp (∑ v, x i v * y j v))
    (hP : ∀ v : Fin n, (v : ℕ) < d₀ → ι₀ (P v) = (∑ j, s j • y j) v)
    (p : AuxiliaryIndex d₀ d₁ T → ℤ) (σ : Fin n → ℕ) :
    ι₀ (coeffValue h X E P p s σ) = (∏ v, ((σ v)! : ℂ)) *
      mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ := by
  rw [mvTaylorCoeff_auxiliaryFunction, mul_sum, coeffValue, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have hV (v : Fin n) : ∑ k ∈ range (σ v + 1),
      (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : ℂ) *
        ι₀ (P v) ^ (auxiliaryExponent h a.1 v - k) *
          (∑ i, ((a.2 i : ℕ) : ℂ) * x i v) ^ (σ v - k) =
      ((σ v)! : ℂ) * ∑ k ∈ range (σ v + 1), ((auxiliaryExponent h a.1 v).choose k : ℂ) *
        (∑ j, s j • y j) v ^ (auxiliaryExponent h a.1 v - k) *
          (auxiliaryFrequency x a.2 v ^ (σ v - k) / (σ v - k)!) := by
    rw [factorial_mul_sum_range_choose_mul_pow_mul_div_factorial, auxiliaryFrequency_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    obtain hv | hv := lt_or_ge (v : ℕ) d₀
    · rw [hP v hv]
    · rw [auxiliaryExponent_eq_zero_of_le h _ hv, Nat.zero_sub, pow_zero, pow_zero]
  simp only [map_mul, map_intCast, map_prod, map_pow, hE, map_sum, map_natCast, hX, hV,
    prod_mul_distrib, cexp_sum_auxiliaryFrequency_mul]
  ring

/-! ### The size of the Taylor coefficients at `s · y` -/

section Size

variable [NumberField K] {δ : ℕ} {G : ℝ}

/-- The product over the coordinates of the factors of a Taylor coefficient of order `σ` at a point
with coordinates `P v` of denominator `δ` and house at most `B`: some power `δ ^ e` with
`e ≤ d₀ T + |σ|` clears its denominator, and the house of the product is at most
`(δ² |σ| + B + 1) ^ (d₀ T) (d₁ T G + 1) ^ |σ|`. -/
private theorem exists_isIntegral_house_prod_coordFactor_le (h : d₀ ≤ n)
    {X : Fin d₁ → Fin n → K} {P : Fin n → K} {B : ℝ}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (hP : ∀ v, IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ B)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (a : AuxiliaryIndex d₀ d₁ T) (σ : Fin n → ℕ) :
    ∃ e ≤ d₀ * T + ∑ v, σ v,
      IsIntegral ℤ ((δ : K) ^ e * ∏ v, ∑ k ∈ range (σ v + 1),
        (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
          P v ^ (auxiliaryExponent h a.1 v - k) * (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)) ∧
        NumberField.house ((δ : K) ^ e * ∏ v, ∑ k ∈ range (σ v + 1),
          (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
            P v ^ (auxiliaryExponent h a.1 v - k) *
              (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)) ≤
          ((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B + 1) ^ (d₀ * T) *
            (d₁ * T * G + 1) ^ ∑ v, σ v := by
  have hW : (1 : ℝ) ≤ d₁ * T * G + 1 := le_add_of_nonneg_left (by positivity)
  -- the frequency coordinates `∑ i, t i * X i v`, with `t i ≤ T`
  have hw (v : Fin n) : IsIntegral ℤ ((δ : K) * ∑ i, ((a.2 i : ℕ) : K) * X i v) ∧
      NumberField.house ((δ : K) * ∑ i, ((a.2 i : ℕ) : K) * X i v) ≤ d₁ * T * G + 1 := by
    obtain ⟨h₁, h₂⟩ := NumberField.mul_sum_natCast_mul_isIntegral_house_le (s := univ)
      (x := fun i ↦ X i v) (H := fun _ ↦ G) (fun i _ ↦ hX i v) fun i ↦ (a.2 i : ℕ)
    refine ⟨h₁, h₂.trans ?_⟩
    calc ∑ i, ((a.2 i : ℕ) : ℝ) * G ≤ ∑ _i : Fin d₁, (T : ℝ) * G :=
          sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (mod_cast Nat.lt_succ_iff.1 (a.2 i).isLt) hG
      _ ≤ d₁ * T * G + 1 := by simp [mul_assoc]
  have hC (v : Fin n) :
      (δ : ℝ) ^ 2 * (σ v : ℕ) + B ≤ (δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B + 1 := by
    have hσ : ((σ v : ℕ) : ℝ) ≤ (∑ v, σ v : ℕ) :=
      mod_cast single_le_sum (fun w _ ↦ Nat.zero_le (σ w)) (mem_univ v)
    have := mul_le_mul_of_nonneg_left hσ (sq_nonneg (δ : ℝ))
    linarith
  have hfac (v : Fin n) :=
    NumberField.natCast_pow_mul_sum_choose_mul_descFactorial_isIntegral_house_le (hP v) (hw v) hW
      (auxiliaryExponent h a.1 v) (σ v)
  refine ⟨∑ v, (auxiliaryExponent h a.1 v + σ v), ?_,
    IsIntegral.pow_sum_mul_prod fun v _ ↦ (hfac v).1,
    (NumberField.house_pow_sum_mul_prod_le fun v _ ↦ (hfac v).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hC v) _)
        (by positivity))).trans ?_⟩
  · rw [sum_add_distrib]
    exact Nat.add_le_add_right (sum_auxiliaryExponent_le h a.1) _
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    have h₁ : (1 : ℝ) ≤ (δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B + 1 :=
      le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (sum_auxiliaryExponent_le h a.1))
      (by positivity)

/-- One term of `coeffValue`: `δ ^ a (M)` clears its denominator, and the house of the product is
at most `H (M)` divided by the number of terms. -/
private theorem isIntegral_house_coeffValue_term_le (h : d₀ ≤ n) (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    {X E : Fin d₁ → Fin n → K} {P : Fin n → K}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (hE : ∀ i j, IsIntegral ℤ ((δ : K) * E i j) ∧ NumberField.house ((δ : K) * E i j) ≤ G)
    (hP : ∀ v, IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ n * S₁ * G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) (σ : Fin n → ℕ) (a : AuxiliaryIndex d₀ d₁ T) :
    IsIntegral ℤ ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        ((p a : K) * ((∏ i, ∏ j, E i j ^ ((a.2 i : ℕ) * s j)) * ∏ v, ∑ k ∈ range (σ v + 1),
          (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
            P v ^ (auxiliaryExponent h a.1 v - k) *
              (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)))) ∧
      NumberField.house ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        ((p a : K) * ((∏ i, ∏ j, E i j ^ ((a.2 i : ℕ) * s j)) * ∏ v, ∑ k ∈ range (σ v + 1),
          (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
            P v ^ (auxiliaryExponent h a.1 v - k) *
              (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)))) ≤
        (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * Real.exp N *
          ((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + n * S₁ * G + 1) ^ (d₀ * T) *
            (d₁ * T * G + 1) ^ (∑ v, σ v) * G ^ (d₁ * n * T * S₁) := by
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  -- the product of the powers `E i j ^ (t i * s j)`, as a product over `Fin d₁ × Fin n`
  have hEp := NumberField.pow_sum_mul_prod_pow_isIntegral_house_le
    (s := (univ : Finset (Fin d₁ × Fin n))) (x := fun q ↦ E q.1 q.2) (H := fun _ ↦ G)
    (fun q _ ↦ hE q.1 q.2) fun q ↦ (a.2 q.1 : ℕ) * s q.2
  simp only [Fintype.prod_prod_type, Fintype.sum_prod_type, prod_pow_eq_pow_sum] at hEp
  obtain ⟨hE₁, hE₂⟩ := hEp
  have he₁ : ∑ i, ∑ j, (a.2 i : ℕ) * s j ≤ d₁ * n * T * S₁ :=
    calc ∑ i, ∑ j, (a.2 i : ℕ) * s j ≤ ∑ _i : Fin d₁, ∑ _j : Fin n, T * S₁ :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            Nat.mul_le_mul (Nat.lt_succ_iff.1 (a.2 i).isLt) (hs j)
      _ = d₁ * n * T * S₁ := by simp [mul_assoc]
  replace hE₂ := hE₂.trans (pow_le_pow_right₀ hG he₁)
  obtain ⟨e₂, he₂, hV₁, hV₂⟩ := exists_isIntegral_house_prod_coordFactor_le h hX hP hG₀
    (by positivity) a σ
  have he : ∑ i, ∑ j, (a.2 i : ℕ) * s j + e₂ ≤
      auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) := by
    rw [auxiliaryDenomExponent_def]
    omega
  have hpa : NumberField.house (p a : K) ≤ Real.exp N := by
    rw [NumberField.house_intCast]
    exact mod_cast hp a
  have hpow : (δ : ℝ) ^ (auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) -
      (∑ i, ∑ j, (a.2 i : ℕ) * s j + e₂)) ≤
      (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) :=
    pow_le_pow_right₀ hδ' (Nat.sub_le _ _)
  rw [mul_left_comm]
  refine ⟨(isIntegral_intCast _).mul
      ((hE₁.pow_add_mul_mul hV₁).pow_mul_of_le (isIntegral_natCast _) he),
    (NumberField.house_mul_le_of_le hpa (NumberField.house_natCast_pow_mul_le_of_le he le_rfl
      (NumberField.house_pow_add_mul_mul_le hE₂ hV₂))).trans ?_⟩
  calc Real.exp N * ((δ : ℝ) ^ (auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) -
        (∑ i, ∑ j, (a.2 i : ℕ) * s j + e₂)) *
        (G ^ (d₁ * n * T * S₁) * (((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + n * S₁ * G + 1) ^ (d₀ * T) *
          (d₁ * T * G + 1) ^ ∑ v, σ v)))
      ≤ Real.exp N * ((δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        (G ^ (d₁ * n * T * S₁) * (((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + n * S₁ * G + 1) ^ (d₀ * T) *
          (d₁ * T * G + 1) ^ ∑ v, σ v))) := by
        gcongr
    _ = _ := by ring

/-- **The size of `coeffValue`.** If the data have denominator `δ` and houses at most `G`, then
`δ ^ a (M)` clears the denominator of `coeffValue`, and the house of the product is at most
`H (M)`, where `M` is the total degree of `σ`. -/
private theorem isIntegral_house_coeffValue_le (h : d₀ ≤ n) (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    {X E : Fin d₁ → Fin n → K} {P : Fin n → K}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (hE : ∀ i j, IsIntegral ℤ ((δ : K) * E i j) ∧ NumberField.house ((δ : K) * E i j) ≤ G)
    (hP : ∀ v, IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ n * S₁ * G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) (σ : Fin n → ℕ) :
    IsIntegral ℤ ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        coeffValue h X E P p s σ) ∧
      NumberField.house ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        coeffValue h X E P p s σ) ≤ auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) := by
  have hterm := isIntegral_house_coeffValue_term_le h hδ hG hX hE hP hp hs σ
  rw [coeffValue]
  refine ⟨IsIntegral.pow_mul_sum fun a _ ↦ (hterm a).1,
    (NumberField.house_pow_mul_sum_le fun a _ ↦ (hterm a).2).trans_eq ?_⟩
  rw [sum_const, card_univ, card_auxiliaryIndex, nsmul_eq_mul, auxiliaryHouseBound_def]
  push_cast
  ring

/-- **The Taylor coefficients at `s · y` are algebraic, of explicit size.** Let the coordinates
of the `x i`, the first `d₀` coordinates of the `y j` and the numbers `exp (x i · y j)` be the
images under `ι₀ : K →+* ℂ` of elements of a number field `K` whose multiples by `δ ≥ 1` are
algebraic integers of house at most `G ≥ 1`. For integers `p a` of absolute value at most
`exp N`, for `s j ≤ S₁` and for `σ` of total degree `M`, the number
`σ! · mvTaylorCoeff F (s · y) σ` is `ι₀ θ` for some `θ ∈ K` such that `δ ^ a (M) * θ` is an
algebraic integer of house at most `H (M)`. -/
theorem exists_map_eq_prod_factorial_mul_mvTaylorCoeff_auxiliaryFunction (ι₀ : K →+* ℂ) (h : d₀ ≤ n)
    {x : Fin d₁ → Fin n → ℂ} {y : Fin n → Fin n → ℂ} (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    (hx : ∀ i v, ∃ X : K, ι₀ X = x i v ∧
      IsIntegral ℤ ((δ : K) * X) ∧ NumberField.house ((δ : K) * X) ≤ G)
    (hy : ∀ j (v : Fin n), (v : ℕ) < d₀ → ∃ Y : K, ι₀ Y = y j v ∧
      IsIntegral ℤ ((δ : K) * Y) ∧ NumberField.house ((δ : K) * Y) ≤ G)
    (he : ∀ i j, ∃ E : K, ι₀ E = Complex.exp (∑ v, x i v * y j v) ∧
      IsIntegral ℤ ((δ : K) * E) ∧ NumberField.house ((δ : K) * E) ≤ G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) (σ : Fin n → ℕ) :
    ∃ θ : K, ι₀ θ = (∏ v, ((σ v)! : ℂ)) *
        mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ ∧
      IsIntegral ℤ ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * θ) ∧
      NumberField.house ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * θ) ≤
        auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) := by
  choose X hX hXs using hx
  choose Y hY hYs using hy
  choose E hE hEs using he
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  let P : Fin n → K := fun v ↦ if hv : (v : ℕ) < d₀ then ∑ j, (s j : K) * Y j v hv else 0
  have hP (v : Fin n) (hv : (v : ℕ) < d₀) : ι₀ (P v) = (∑ j, s j • y j) v := by
    simp [P, hv, hY]
  have hPs (v : Fin n) :
      IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ n * S₁ * G := by
    by_cases hv : (v : ℕ) < d₀
    · obtain ⟨h₁, h₂⟩ := NumberField.mul_sum_natCast_mul_isIntegral_house_le (s := univ)
        (x := fun j ↦ Y j v hv) (H := fun _ ↦ G) (fun j _ ↦ hYs j v hv) s
      simp only [P, hv, ↓reduceDIte]
      refine ⟨h₁, h₂.trans ?_⟩
      calc ∑ j, (s j : ℝ) * G ≤ ∑ _j : Fin n, (S₁ : ℝ) * G :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (mod_cast hs j) hG₀
        _ = n * S₁ * G := by simp [mul_assoc]
    · have h0 : NumberField.house (0 : K) = 0 := by
        simpa only [Nat.cast_zero] using NumberField.house_natCast (K := K) 0
      simp only [P, hv, ↓reduceDIte, mul_zero, h0]
      exact ⟨isIntegral_zero, by positivity⟩
  exact ⟨coeffValue h X E P p s σ, map_coeffValue ι₀ h hX hE hP p σ,
    isIntegral_house_coeffValue_le h hδ hG hXs hEs hPs hp hs σ⟩

/-- **Liouville's inequality for the Taylor coefficients at `s · y`.** With the data of
`exists_map_eq_prod_factorial_mul_mvTaylorCoeff_auxiliaryFunction`, a nonzero Taylor coefficient
`c` of total degree `M` at `s · y` satisfies `1 ≤ Λ (M) * ‖c‖`, where
`Λ (M) = M ^ M δ ^ a (M) H (M) ^ ([K : ℚ] - 1)`. -/
theorem one_le_auxiliaryLiouvilleBound_mul_norm_mvTaylorCoeff (ι₀ : K →+* ℂ) (h : d₀ ≤ n)
    {x : Fin d₁ → Fin n → ℂ} {y : Fin n → Fin n → ℂ} (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    (hx : ∀ i v, ∃ X : K, ι₀ X = x i v ∧
      IsIntegral ℤ ((δ : K) * X) ∧ NumberField.house ((δ : K) * X) ≤ G)
    (hy : ∀ j (v : Fin n), (v : ℕ) < d₀ → ∃ Y : K, ι₀ Y = y j v ∧
      IsIntegral ℤ ((δ : K) * Y) ∧ NumberField.house ((δ : K) * Y) ≤ G)
    (he : ∀ i j, ∃ E : K, ι₀ E = Complex.exp (∑ v, x i v * y j v) ∧
      IsIntegral ℤ ((δ : K) * E) ∧ NumberField.house ((δ : K) * E) ≤ G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) {σ : Fin n → ℕ}
    (hne : mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ ≠ 0) :
    1 ≤ auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N (Module.finrank ℚ K) (∑ v, σ v) *
      ‖mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ‖ := by
  obtain ⟨θ, hθ, hint, hhouse⟩ :=
    exists_map_eq_prod_factorial_mul_mvTaylorCoeff_auxiliaryFunction ι₀ h hδ hG hx hy he hp hs σ
  have hfac : (∏ v, ((σ v)! : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun v _ ↦ mod_cast (Nat.factorial_pos _).ne'
  have hθ₀ : θ ≠ 0 := fun h0 ↦ mul_ne_zero hfac hne (by rw [← hθ, h0, map_zero])
  have hδ₀ : (δ : K) ≠ 0 := mod_cast (Nat.one_le_iff_ne_zero.1 hδ)
  have hL := one_le_pow_mul_norm_embedding_mul_pow hδ₀ hθ₀ hint hhouse ι₀
  have hfac_le : ‖∏ v, ((σ v)! : ℂ)‖ ≤ ((∑ v, σ v : ℕ) : ℝ) ^ ∑ v, σ v := by
    rw [← Nat.cast_prod, Complex.norm_natCast]
    exact mod_cast Nat.prod_factorial_le_sum_pow_sum univ σ
  rw [hθ, norm_mul, map_natCast, Complex.norm_natCast] at hL
  refine hL.trans ?_
  rw [auxiliaryLiouvilleBound_def]
  have hH₀ := auxiliaryHouseBound_nonneg n d₀ d₁ T S₁ δ (zero_le_one.trans hG) N (∑ v, σ v)
  calc (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * (‖∏ v, ((σ v)! : ℂ)‖ *
        ‖mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ‖) *
          auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) ^ (Module.finrank ℚ K - 1)
      ≤ (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        (((∑ v, σ v : ℕ) : ℝ) ^ (∑ v, σ v) *
          ‖mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ‖) *
            auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) ^ (Module.finrank ℚ K - 1) := by
        gcongr
    _ = _ := by ring

end Size

end TauCeti.SchneiderLang
