/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# The Poonen–Rains distribution

For an integer `p > 1` (in the arithmetic application a prime), the Poonen–Rains distribution is
the law on `ℕ` with mass
`a_d = c_p ∏_{j=1}^{d} p / (p^j - 1)` at `d`, where `c_p = ∏_{i ≥ 0} (1 + p^{-i})⁻¹`.
Poonen and Rains obtain it as the limit, as `n → ∞`, of the law of `dim (Z ∩ W)` for a fixed and
a uniformly random maximal isotropic subspace `W`, `Z` of a weakly metabolic quadratic space of
dimension `2n` over `𝔽_p`, and conjecture that it is the law of the dimension of the `p`-Selmer
group of an elliptic curve over `ℚ`.

Writing `t = p⁻¹`, the weight is `a_d = c_p t^{d(d-1)/2} / (t; t)_d`, so Euler's expansion
`∏_{i ≥ 0} (1 + z tⁱ) = ∑_d t^{d(d-1)/2} z^d / (t; t)_d` computes its generating function:
`∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})` for every real or complex `z`. Evaluating at `z = 1`
shows that the weights sum to one, at `z = -1` that the even and odd dimensions each have mass
one half, and at `z = p^m` that the `m`-th cardinality moment is `∏_{i=1}^{m} (p^i + 1)`.

## Main definitions

* `TauCeti.poonenRainsConstant p`: the normalizing constant `c_p = ∏_{i ≥ 0} (1 + p^{-i})⁻¹`.
* `TauCeti.poonenRainsWeight p d`: the weight `a_d = c_p ∏_{j=1}^{d} p / (p^j - 1)`.
* `TauCeti.poonenRainsPMF p hp`: the weights packaged as a probability mass function on `ℕ`.

## Main results

* `TauCeti.poonenRainsConstant_eq_half_mul_tprod`: the alternate product
  `c_p = (1/2) ∏_{i ≥ 0} (1 - p^{-(2i+1)})`.
* `TauCeti.poonenRainsWeight_succ`, `TauCeti.poonenRainsWeight_pos`: the recurrence
  `a_{d+1} = a_d p / (p^{d+1} - 1)` and positivity of every weight, so that
  `TauCeti.poonenRainsPMF` has full support (`TauCeti.support_poonenRainsPMF`).
* `TauCeti.hasSum_poonenRainsWeight_mul_pow`: the generating function
  `∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})`, over `ℝ` and `ℂ`.
* `TauCeti.hasSum_poonenRainsWeight`: the weights sum to one.
* `TauCeti.hasSum_poonenRainsWeight_two_mul`, `TauCeti.hasSum_poonenRainsWeight_two_mul_add_one`:
  the even and the odd dimensions each have total mass one half.
* `TauCeti.hasSum_poonenRainsWeight_mul_pow_mul`: the moments
  `∑_d a_d p^{m d} = ∏_{i=1}^{m} (p^i + 1)`.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), 245–269: Proposition 2.6(f), Definition 2.9 and
  Proposition 2.22.
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-! ### The weights -/

/-- The normalizing constant `c_p = ∏_{i ≥ 0} (1 + p^{-i})⁻¹` of the Poonen–Rains distribution.
Its `i = 0` factor is `1/2`. -/
def poonenRainsConstant (p : ℕ) : ℝ :=
  ∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ i)⁻¹

/-- The Poonen–Rains weight `a_d = c_p ∏_{j=1}^{d} p / (p^j - 1)` of the dimension `d`. -/
def poonenRainsWeight (p d : ℕ) : ℝ :=
  poonenRainsConstant p * ∏ j ∈ range d, (p : ℝ) / ((p : ℝ) ^ (j + 1) - 1)

theorem poonenRainsConstant_def (p : ℕ) :
    poonenRainsConstant p = ∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ i)⁻¹ :=
  (rfl)

theorem poonenRainsWeight_def (p d : ℕ) :
    poonenRainsWeight p d =
      poonenRainsConstant p * ∏ j ∈ range d, (p : ℝ) / ((p : ℝ) ^ (j + 1) - 1) :=
  (rfl)

@[simp]
theorem poonenRainsWeight_zero (p : ℕ) : poonenRainsWeight p 0 = poonenRainsConstant p := by
  simp [poonenRainsWeight_def]

/-- The recurrence `a_{d+1} = a_d p / (p^{d+1} - 1)` of the Poonen–Rains weights. -/
theorem poonenRainsWeight_succ (p d : ℕ) :
    poonenRainsWeight p (d + 1) = poonenRainsWeight p d * ((p : ℝ) / ((p : ℝ) ^ (d + 1) - 1)) := by
  rw [poonenRainsWeight_def, poonenRainsWeight_def, prod_range_succ, mul_assoc]

/-! ### The product `∏_{i ≥ 0} (1 + z p^{-i})` -/

section Product

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}

private theorem norm_natCast_inv_lt_one (hp : 1 < p) : ‖((p : 𝕜))⁻¹‖ < 1 := by
  rw [norm_inv, RCLike.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)

private theorem multipliable_one_add_mul_inv_pow (hp : 1 < p) (z : 𝕜) :
    Multipliable fun i : ℕ ↦ 1 + z * (p : 𝕜)⁻¹ ^ i :=
  (multipliable_one_sub_mul_pow (norm_natCast_inv_lt_one hp) (-z)).congr fun i ↦ by ring

/-- Splitting off the first `m` factors: `∏_{i ≥ 0} (1 + p^m p^{-i})` is
`∏_{i=1}^{m} (p^i + 1)` times `∏_{i ≥ 0} (1 + p^{-i})`. -/
private theorem tprod_one_add_pow_mul_inv_pow (hp : 1 < p) (m : ℕ) :
    ∏' i : ℕ, (1 + (p : 𝕜) ^ m * (p : 𝕜)⁻¹ ^ i) =
      (∏ i ∈ range m, ((p : 𝕜) ^ (i + 1) + 1)) * ∏' i : ℕ, (1 + (p : 𝕜)⁻¹ ^ i) := by
  have hp0 : (p : 𝕜) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  have hshift : ∀ i, 1 + (p : 𝕜) ^ m * (p : 𝕜)⁻¹ ^ (i + m) = 1 + (p : 𝕜)⁻¹ ^ i := fun i ↦ by
    rw [pow_add, inv_pow (p : 𝕜) m, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero m hp0), mul_one]
  have hmult : Multipliable fun i ↦ 1 + (p : 𝕜) ^ m * (p : 𝕜)⁻¹ ^ (i + m) :=
    (multipliable_one_add_mul_inv_pow hp (1 : 𝕜)).congr fun i ↦ by rw [hshift, one_mul]
  rw [← hmult.prod_mul_tprod_nat_mul' (f := fun i ↦ 1 + (p : 𝕜) ^ m * (p : 𝕜)⁻¹ ^ i),
    tprod_congr hshift]
  congr 1
  rw [← prod_range_reflect]
  refine prod_congr rfl fun i hi ↦ ?_
  have hpow : (p : 𝕜) ^ m = (p : 𝕜) ^ (m - 1 - i) * (p : 𝕜) ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    have := mem_range.mp hi
    omega
  rw [hpow, mul_right_comm, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul, add_comm]

end Product

/-! ### The constant `c_p` -/

section Constant

variable {p : ℕ}

private theorem multipliable_one_add_inv_pow (hp : 1 < p) :
    Multipliable fun i : ℕ ↦ 1 + (p : ℝ)⁻¹ ^ i := by
  simpa using multipliable_one_add_mul_inv_pow (𝕜 := ℝ) hp 1

/-- `∏_{i ≥ 0} (1 + p^{-i}) = 2 ∏_{i ≥ 1} (1 + p^{-i})`. -/
private theorem tprod_one_add_inv_pow_eq_two_mul (hp : 1 < p) :
    ∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ i) = 2 * ∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ (i + 1)) := by
  rw [tprod_eq_zero_mul' (f := fun i : ℕ ↦ 1 + (p : ℝ)⁻¹ ^ i)
    (multipliable_one_add_pow (norm_natCast_inv_lt_one hp))]
  norm_num

private theorem tprod_one_add_inv_pow_pos (hp : 1 < p) :
    0 < ∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ i) := by
  rw [tprod_one_add_inv_pow_eq_two_mul hp]
  exact mul_pos two_pos <| (tprod_nonneg fun i ↦ by positivity).lt_of_ne'
    (tprod_one_add_pow_ne_zero (norm_natCast_inv_lt_one hp))

/-- For `p > 1`, `c_p` is the inverse of the convergent product `∏_{i ≥ 0} (1 + p^{-i})`. -/
theorem poonenRainsConstant_eq_inv_tprod (hp : 1 < p) :
    poonenRainsConstant p = (∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ i))⁻¹ :=
  (multipliable_one_add_inv_pow hp).tprod_inv₀ (tprod_one_add_inv_pow_pos hp).ne'

/-- For `p > 1` the Poonen–Rains constant is positive. -/
theorem poonenRainsConstant_pos (hp : 1 < p) : 0 < poonenRainsConstant p := by
  rw [poonenRainsConstant_eq_inv_tprod hp]
  exact inv_pos.mpr (tprod_one_add_inv_pow_pos hp)

/-- The alternate product `c_p = (1/2) ∏_{i ≥ 0} (1 - p^{-(2i+1)})`, from Euler's identity
`∏_{i ≥ 1} (1 + tⁱ) ∏_{i ≥ 0} (1 - t^{2i+1}) = 1`. -/
theorem poonenRainsConstant_eq_half_mul_tprod (hp : 1 < p) :
    poonenRainsConstant p = 1 / 2 * ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (2 * i + 1)) := by
  have h := tprod_one_add_pow_mul_tprod_one_sub_pow_odd (norm_natCast_inv_lt_one (𝕜 := ℝ) hp)
  rw [poonenRainsConstant_eq_inv_tprod hp, tprod_one_add_inv_pow_eq_two_mul hp,
    eq_inv_of_mul_eq_one_right h]
  ring

end Constant

/-! ### The generating function -/

section GeneratingFunction

variable {p : ℕ}

/-- For `p > 1` every Poonen–Rains weight is positive: no dimension is excluded. -/
theorem poonenRainsWeight_pos (hp : 1 < p) (d : ℕ) : 0 < poonenRainsWeight p d := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  refine mul_pos (poonenRainsConstant_pos hp) (prod_pos fun j _ ↦ div_pos (by positivity) ?_)
  exact sub_pos.mpr (one_lt_pow₀ hp' j.succ_ne_zero)

theorem poonenRainsWeight_nonneg (hp : 1 < p) (d : ℕ) : 0 ≤ poonenRainsWeight p d :=
  (poonenRainsWeight_pos hp d).le

/-- With `t = x⁻¹`, `x / (x^{j+1} - 1) = tʲ / (1 - t tʲ)`; when `x^{j+1} = 1` both sides are
`0`. -/
private theorem div_pow_succ_sub_one_eq {𝕜 : Type*} [Field 𝕜] {x : 𝕜} (hx : x ≠ 0) (j : ℕ) :
    x / (x ^ (j + 1) - 1) = x⁻¹ ^ j / (1 - x⁻¹ * x⁻¹ ^ j) := by
  rw [← pow_succ', inv_pow x (j + 1)]
  rcases eq_or_ne (x ^ (j + 1)) 1 with h | h
  · simp [h]
  · have h1 : x ^ (j + 1) - 1 ≠ 0 := sub_ne_zero.mpr h
    have h2 : 1 - (x ^ (j + 1))⁻¹ ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
      exact h
    rw [div_eq_div_iff h1 h2, inv_pow]
    field_simp
    ring

/-- With `t = x⁻¹`, `∏_{j=1}^{d} x / (x^j - 1) = t^{d(d-1)/2} / (t; t)_d`. -/
private theorem prod_div_pow_sub_one_eq {𝕜 : Type*} [Field 𝕜] {x : 𝕜} (hx : x ≠ 0) (d : ℕ) :
    ∏ j ∈ range d, x / (x ^ (j + 1) - 1) = x⁻¹ ^ d.choose 2 / qPochhammer x⁻¹ x⁻¹ d := by
  rw [prod_congr rfl fun j _ ↦ div_pow_succ_sub_one_eq hx j, prod_div_distrib, prod_pow_eq_pow_sum,
    sum_range_id, Nat.choose_two_right, qPochhammer_def]

/-- The **generating function** of the Poonen–Rains distribution: for `p > 1` and every `z` in `ℝ`
or `ℂ`, `∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})`, which is
`∏_{i ≥ 0} (1 + z p^{-i}) / (1 + p^{-i})`. -/
theorem hasSum_poonenRainsWeight_mul_pow {𝕜 : Type*} [RCLike 𝕜] (hp : 1 < p) (z : 𝕜) :
    HasSum (fun d ↦ (poonenRainsWeight p d : 𝕜) * z ^ d)
      (poonenRainsConstant p * ∏' i : ℕ, (1 + z * (p : 𝕜)⁻¹ ^ i)) := by
  have hp0 : (p : 𝕜) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  have h := (hasSum_tprod_one_sub_mul_pow (norm_natCast_inv_lt_one (𝕜 := 𝕜) hp) (-z)).mul_left
    (poonenRainsConstant p : 𝕜)
  simp only [neg_mul, sub_neg_eq_add] at h
  refine h.congr_fun fun d ↦ ?_
  rw [poonenRainsWeight_def]
  push_cast
  rw [prod_div_pow_sub_one_eq hp0, neg_pow z]
  have h1 : ((-1 : 𝕜) ^ d) * (-1) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination
    (-((poonenRainsConstant p : 𝕜) * ((p : 𝕜)⁻¹ ^ d.choose 2 / qPochhammer (p : 𝕜)⁻¹ (p : 𝕜)⁻¹ d) *
      z ^ d)) * h1

/-- The real generating function `∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})`. -/
theorem hasSum_poonenRainsWeight_mul_pow_real (hp : 1 < p) (z : ℝ) :
    HasSum (fun d ↦ poonenRainsWeight p d * z ^ d)
      (poonenRainsConstant p * ∏' i : ℕ, (1 + z * (p : ℝ)⁻¹ ^ i)) := by
  simpa using hasSum_poonenRainsWeight_mul_pow (𝕜 := ℝ) hp z

/-- The Poonen–Rains weights sum to one. -/
theorem hasSum_poonenRainsWeight (hp : 1 < p) : HasSum (poonenRainsWeight p) 1 := by
  have h := hasSum_poonenRainsWeight_mul_pow_real hp 1
  simp only [one_pow, mul_one, one_mul] at h
  rwa [poonenRainsConstant_eq_inv_tprod hp, inv_mul_cancel₀ (tprod_one_add_inv_pow_pos hp).ne']
    at h

theorem summable_poonenRainsWeight (hp : 1 < p) : Summable (poonenRainsWeight p) :=
  (hasSum_poonenRainsWeight hp).summable

theorem tsum_poonenRainsWeight (hp : 1 < p) : ∑' d, poonenRainsWeight p d = 1 :=
  (hasSum_poonenRainsWeight hp).tsum_eq

/-- The alternating sum `∑_d (-1)^d a_d` vanishes: the generating function has the factor
`1 + z` at `i = 0`. -/
theorem hasSum_neg_one_pow_mul_poonenRainsWeight (hp : 1 < p) :
    HasSum (fun d ↦ (-1) ^ d * poonenRainsWeight p d) 0 := by
  have h := hasSum_poonenRainsWeight_mul_pow_real hp (-1)
  have hmult : Multipliable fun i : ℕ ↦ 1 + -1 * (p : ℝ)⁻¹ ^ (i + 1) := by
    simpa [sub_eq_add_neg, mul_comm] using
      multipliable_one_sub_pow_mul (norm_natCast_inv_lt_one (𝕜 := ℝ) hp) 1
  rw [tprod_eq_zero_mul' hmult] at h
  simpa [mul_comm] using h

/-- The even dimensions have total Poonen–Rains mass one half. -/
theorem hasSum_poonenRainsWeight_two_mul (hp : 1 < p) :
    HasSum (fun n ↦ poonenRainsWeight p (2 * n)) (1 / 2) := by
  have h := ((hasSum_poonenRainsWeight hp).add
    (hasSum_neg_one_pow_mul_poonenRainsWeight hp)).div_const 2
  rw [← (mul_right_injective₀ two_ne_zero).hasSum_iff fun d hd ↦ ?_] at h
  · convert h using 1
    · ext n
      simp [pow_mul]
    · norm_num
  · have hd : Odd d := Nat.not_even_iff_odd.mp fun ⟨n, hn⟩ ↦ hd ⟨n, by dsimp only; omega⟩
    simp [hd.neg_one_pow]

/-- The odd dimensions have total Poonen–Rains mass one half. -/
theorem hasSum_poonenRainsWeight_two_mul_add_one (hp : 1 < p) :
    HasSum (fun n ↦ poonenRainsWeight p (2 * n + 1)) (1 / 2) := by
  have h := ((hasSum_poonenRainsWeight hp).sub
    (hasSum_neg_one_pow_mul_poonenRainsWeight hp)).div_const 2
  have hinj : Function.Injective fun n : ℕ ↦ 2 * n + 1 := fun a b hab ↦ by simpa using hab
  rw [← hinj.hasSum_iff fun d hd ↦ ?_] at h
  · convert h using 1
    · ext n
      simp [pow_succ, pow_mul]
    · norm_num
  · have hd : Even d := Nat.not_odd_iff_even.mp fun ⟨n, hn⟩ ↦ hd ⟨n, by dsimp only; omega⟩
    simp [hd.neg_one_pow]

/-- The **Poonen–Rains moments**: for `p > 1` and every `m`,
`∑_d a_d p^{m d} = ∏_{i=1}^{m} (p^i + 1)`. At `p = 2`, `m = 1` this is the average size `3` of
`2`-Selmer groups found by Bhargava and Shankar. -/
theorem hasSum_poonenRainsWeight_mul_pow_mul (hp : 1 < p) (m : ℕ) :
    HasSum (fun d ↦ poonenRainsWeight p d * (p : ℝ) ^ (m * d))
      (∏ i ∈ range m, ((p : ℝ) ^ (i + 1) + 1)) := by
  have h := hasSum_poonenRainsWeight_mul_pow_real hp ((p : ℝ) ^ m)
  rw [tprod_one_add_pow_mul_inv_pow hp, poonenRainsConstant_eq_inv_tprod hp, mul_left_comm,
    inv_mul_cancel₀ (tprod_one_add_inv_pow_pos hp).ne', mul_one] at h
  simpa only [pow_mul] using h

end GeneratingFunction

/-! ### The probability mass function -/

/-- The Poonen–Rains distribution on `ℕ`, as a probability mass function, for `p > 1`. -/
def poonenRainsPMF (p : ℕ) (hp : 1 < p) : PMF ℕ :=
  ⟨fun d ↦ ENNReal.ofReal (poonenRainsWeight p d), by
    rw [← ENNReal.ofReal_one, ← tsum_poonenRainsWeight hp,
      ENNReal.ofReal_tsum_of_nonneg (poonenRainsWeight_nonneg hp) (summable_poonenRainsWeight hp)]
    exact CompleteLattice.summable.hasSum⟩

@[simp]
theorem poonenRainsPMF_apply {p : ℕ} (hp : 1 < p) (d : ℕ) :
    poonenRainsPMF p hp d = ENNReal.ofReal (poonenRainsWeight p d) :=
  (rfl)

/-- Every dimension lies in the support of the Poonen–Rains distribution. -/
@[simp]
theorem support_poonenRainsPMF {p : ℕ} (hp : 1 < p) : (poonenRainsPMF p hp).support = Set.univ :=
  Set.eq_univ_of_forall fun d ↦ by
    simpa [PMF.mem_support_iff] using poonenRainsWeight_pos hp d

theorem toReal_poonenRainsPMF_apply {p : ℕ} (hp : 1 < p) (d : ℕ) :
    (poonenRainsPMF p hp d).toReal = poonenRainsWeight p d := by
  rw [poonenRainsPMF_apply, ENNReal.toReal_ofReal (poonenRainsWeight_nonneg hp d)]

end TauCeti
