/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.RCLike.Basic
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

* `TauCeti.Probability.poonenRainsConstant p`: the normalizing constant
  `c_p = ∏_{i ≥ 0} (1 + p^{-i})⁻¹`.
* `TauCeti.Probability.poonenRainsWeight p d`: the weight `a_d = c_p ∏_{j=1}^{d} p / (p^j - 1)`.
* `TauCeti.Probability.poonenRainsFactor p z i`: the normalized linear factor
  `(1 + z p^{-i}) / (1 + p^{-i})`.
* `TauCeti.Probability.poonenRainsPMF p hp`: the weights packaged as a probability mass function
  on `ℕ`.

## Main results

* `TauCeti.Probability.hasProd_poonenRainsConstant`: convergence of the normalizing product.
* `TauCeti.Probability.poonenRainsConstant_eq_half_mul_tprod`: the alternate product
  `c_p = (1/2) ∏_{i ≥ 0} (1 - p^{-(2i+1)})`.
* `TauCeti.Probability.poonenRainsWeight_succ`, `TauCeti.Probability.poonenRainsWeight_pos`: the
  recurrence `a_{d+1} = a_d p / (p^{d+1} - 1)` and positivity of every weight, so that
  `TauCeti.Probability.poonenRainsPMF` has full support
  (`TauCeti.Probability.support_poonenRainsPMF`).
* `TauCeti.Probability.hasSum_poonenRainsWeight_mul_pow`: the generating function
  `∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})`, over `ℝ` and `ℂ`.
* `TauCeti.Probability.hasProd_poonenRainsFactor` and
  `TauCeti.Probability.summable_norm_poonenRainsFactor_sub_one`: for `p > 1` the normalized factors
  have product `∑_d a_d z^d` and summable distances from one, even at a zero of the product.
* `TauCeti.Probability.hasSum_poonenRainsWeight`: the weights sum to one.
* `TauCeti.Probability.hasSum_poonenRainsWeight_two_mul`,
  `TauCeti.Probability.hasSum_poonenRainsWeight_two_mul_add_one`: the even and the odd dimensions
  each have total mass one half.
* `TauCeti.Probability.hasSum_poonenRainsWeight_mul_pow_mul`: the moments
  `∑_d a_d p^{m d} = ∏_{i=1}^{m} (p^i + 1)`.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), 245–269: Proposition 2.6(d),(f), Definition 2.9 and
  Proposition 2.22.
-/

public section

noncomputable section

open Finset

namespace TauCeti.Probability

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

/-! ### The constant `c_p` -/

section Constant

variable {p : ℕ}

/-- The finite normalizing products converge to the Poonen–Rains constant. -/
theorem hasProd_poonenRainsConstant (q : ℕ) :
    HasProd (fun i : ℕ ↦ (1 + (q : ℝ)⁻¹ ^ i)⁻¹) (poonenRainsConstant q) := by
  rw [poonenRainsConstant_def]
  apply Multipliable.hasProd
  -- The partial products decrease and are bounded below by zero, even for q = 1.
  refine ⟨_, tendsto_atTop_ciInf (prod_anti_set_of_le_one₀
    (fun _ ↦ by positivity) (fun _ ↦ inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (by positivity)))) ?_⟩
  exact ⟨0, Set.forall_mem_range.mpr fun _ ↦ by positivity⟩

/-- The Poonen–Rains constant is nonnegative for every parameter, including `0` and `1`. -/
theorem poonenRainsConstant_nonneg (q : ℕ) : 0 ≤ poonenRainsConstant q :=
  (hasProd_poonenRainsConstant q).nonneg fun _ ↦ by positivity

/-- For `p > 1`, `c_p` is the inverse of the convergent product `∏_{i ≥ 0} (1 + p^{-i})`. -/
theorem poonenRainsConstant_eq_inv_tprod (hp : 1 < p) :
    poonenRainsConstant p = (∏' i : ℕ, (1 + (p : ℝ)⁻¹ ^ i))⁻¹ :=
  have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp
  (by simpa using multipliable_one_add_mul_pow hq 1 : Multipliable fun i : ℕ ↦ 1 + (p : ℝ)⁻¹ ^ i)
    |>.tprod_inv₀ (tprod_one_add_pow_zero_pos hq).ne'

/-- For `p > 1` the Poonen–Rains constant is positive. -/
theorem poonenRainsConstant_pos (hp : 1 < p) : 0 < poonenRainsConstant p := by
  rw [poonenRainsConstant_eq_inv_tprod hp]
  exact inv_pos.mpr (tprod_one_add_pow_zero_pos (RCLike.norm_natCast_inv_lt_one hp))

/-- The alternate product `c_p = (1/2) ∏_{i ≥ 0} (1 - p^{-(2i+1)})`, from Euler's identity
`∏_{i ≥ 1} (1 + tⁱ) ∏_{i ≥ 0} (1 - t^{2i+1}) = 1`. -/
theorem poonenRainsConstant_eq_half_mul_tprod (hp : 1 < p) :
    poonenRainsConstant p = 1 / 2 * ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (2 * i + 1)) := by
  have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp
  rw [poonenRainsConstant_eq_inv_tprod hp, tprod_one_add_pow_zero_eq_two_mul hq,
    eq_inv_of_mul_eq_one_right (tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq)]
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

/-- Every Poonen–Rains weight is nonnegative, also for the parameters `0` and `1`. -/
theorem poonenRainsWeight_nonneg (q d : ℕ) : 0 ≤ poonenRainsWeight q d := by
  rw [poonenRainsWeight_def]
  refine mul_nonneg (poonenRainsConstant_nonneg q) (prod_nonneg fun j _ ↦ ?_)
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  · exact div_nonneg q.cast_nonneg (sub_nonneg.mpr (one_le_pow₀ (Nat.one_le_cast.mpr hq)))

/-- The **generating function** of the Poonen–Rains distribution: for `p > 1` and every `z` in `ℝ`
or `ℂ`, `∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})`, which is
`∏_{i ≥ 0} (1 + z p^{-i}) / (1 + p^{-i})`. -/
theorem hasSum_poonenRainsWeight_mul_pow {𝕜 : Type*} [RCLike 𝕜] (hp : 1 < p) (z : 𝕜) :
    HasSum (fun d ↦ (poonenRainsWeight p d : 𝕜) * z ^ d)
      (poonenRainsConstant p * ∏' i : ℕ, (1 + z * (p : 𝕜)⁻¹ ^ i)) := by
  have hp0 : (p : 𝕜) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  -- The sign `(-1)ᵈ` of Euler's expansion cancels against the sign of `(-z)ᵈ`.
  have hsign (d : ℕ) (w : 𝕜) : (-1) ^ d * w * (-z) ^ d = w * z ^ d := by
    rw [neg_pow z, mul_mul_mul_comm, ← mul_pow]
    norm_num
  have h := (hasSum_tprod_one_sub_mul_pow (RCLike.norm_natCast_inv_lt_one (K := 𝕜) hp)
    (-z)).mul_left (poonenRainsConstant p : 𝕜)
  simp only [neg_mul, sub_neg_eq_add, hsign] at h
  refine h.congr_fun fun d ↦ ?_
  rw [poonenRainsWeight_def]
  push_cast
  rw [prod_div_pow_sub_one_eq hp0]
  ring

/-- The real generating function `∑_d a_d z^d = c_p ∏_{i ≥ 0} (1 + z p^{-i})`. -/
theorem hasSum_poonenRainsWeight_mul_pow_real (hp : 1 < p) (z : ℝ) :
    HasSum (fun d ↦ poonenRainsWeight p d * z ^ d)
      (poonenRainsConstant p * ∏' i : ℕ, (1 + z * (p : ℝ)⁻¹ ^ i)) := by
  simpa using hasSum_poonenRainsWeight_mul_pow (𝕜 := ℝ) hp z

/-- The Poonen–Rains weights sum to one. -/
theorem hasSum_poonenRainsWeight (hp : 1 < p) : HasSum (poonenRainsWeight p) 1 := by
  have h := hasSum_poonenRainsWeight_mul_pow_real hp 1
  simp only [one_pow, mul_one, one_mul] at h
  rwa [poonenRainsConstant_eq_inv_tprod hp,
    inv_mul_cancel₀ (tprod_one_add_pow_zero_pos (RCLike.norm_natCast_inv_lt_one hp)).ne'] at h

theorem summable_poonenRainsWeight (hp : 1 < p) : Summable (poonenRainsWeight p) :=
  (hasSum_poonenRainsWeight hp).summable

theorem tsum_poonenRainsWeight (hp : 1 < p) : ∑' d, poonenRainsWeight p d = 1 :=
  (hasSum_poonenRainsWeight hp).tsum_eq

/-- The alternating sum `∑_d (-1)^d a_d` vanishes: the generating function has the factor
`1 + z` at `i = 0`. -/
theorem hasSum_neg_one_pow_mul_poonenRainsWeight (hp : 1 < p) :
    HasSum (fun d ↦ (-1) ^ d * poonenRainsWeight p d) 0 := by
  have h := hasSum_poonenRainsWeight_mul_pow_real hp (-1)
  have hmult : Multipliable fun i : ℕ ↦ 1 + -1 * (p : ℝ)⁻¹ ^ (i + 1) :=
    (multipliable_one_sub_pow_mul (RCLike.norm_natCast_inv_lt_one (K := ℝ) hp) 1).congr
      fun i ↦ by ring
  rw [tprod_eq_zero_mul' hmult] at h
  convert h using 1
  · exact funext fun d ↦ mul_comm _ _
  · norm_num

/-- The dimensions of parity `r ∈ {0, 1}` have total Poonen–Rains mass one half: average the
normalization with `(-1)ʳ` times the vanishing alternating sum. -/
private theorem hasSum_poonenRainsWeight_two_mul_add (hp : 1 < p) {r : ℕ} (hr : r < 2) :
    HasSum (fun n ↦ poonenRainsWeight p (2 * n + r)) (1 / 2) := by
  have h := ((hasSum_poonenRainsWeight hp).add
    ((hasSum_neg_one_pow_mul_poonenRainsWeight hp).mul_left ((-1) ^ r))).div_const 2
  have hinj : Function.Injective fun n : ℕ ↦ 2 * n + r := fun a b hab ↦ by simpa using hab
  rw [← hinj.hasSum_iff fun d hd ↦ ?_] at h
  · convert h using 1
    · ext n
      have he : Even (r + (2 * n + r)) := ⟨n + r, by ring⟩
      simp [← mul_assoc, ← pow_add, he.neg_one_pow]
    · norm_num
  · have ho : Odd (r + d) := Nat.odd_iff.mpr <| by
      by_contra h'
      exact hd ⟨d / 2, by dsimp only; omega⟩
    simp [← mul_assoc, ← pow_add, ho.neg_one_pow]

/-- The even dimensions have total Poonen–Rains mass one half. -/
theorem hasSum_poonenRainsWeight_two_mul (hp : 1 < p) :
    HasSum (fun n ↦ poonenRainsWeight p (2 * n)) (1 / 2) := by
  simpa using hasSum_poonenRainsWeight_two_mul_add hp two_pos

/-- The odd dimensions have total Poonen–Rains mass one half. -/
theorem hasSum_poonenRainsWeight_two_mul_add_one (hp : 1 < p) :
    HasSum (fun n ↦ poonenRainsWeight p (2 * n + 1)) (1 / 2) :=
  hasSum_poonenRainsWeight_two_mul_add hp one_lt_two

/-- The **Poonen–Rains moments**: for `p > 1` and every `m`,
`∑_d a_d p^{m d} = ∏_{i=1}^{m} (p^i + 1)`. At `p = 2`, `m = 1` this is the average size `3` of
`2`-Selmer groups found by Bhargava and Shankar. -/
theorem hasSum_poonenRainsWeight_mul_pow_mul (hp : 1 < p) (m : ℕ) :
    HasSum (fun d ↦ poonenRainsWeight p d * (p : ℝ) ^ (m * d))
      (∏ i ∈ range m, ((p : ℝ) ^ (i + 1) + 1)) := by
  have hp0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (zero_lt_one.trans hp).ne')
  have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp
  have hsplit := tprod_one_add_inv_pow_mul_pow hq hp0 m
  simp only [inv_inv] at hsplit
  have h := hasSum_poonenRainsWeight_mul_pow_real hp ((p : ℝ) ^ m)
  rw [hsplit, poonenRainsConstant_eq_inv_tprod hp, mul_left_comm,
    inv_mul_cancel₀ (tprod_one_add_pow_zero_pos hq).ne', mul_one] at h
  simpa only [pow_mul] using h

end GeneratingFunction

/-! ### The normalized generating product -/

section NormalizedProduct

section Factor

variable {𝕜 : Type*} [DivisionSemiring 𝕜]

/-- The normalized linear factors of the Poonen–Rains generating function, starting
with `(1 + z) / 2`. -/
def poonenRainsFactor (q : ℕ) (z : 𝕜) : ℕ → 𝕜 :=
  fun i ↦ (1 + z * (q : 𝕜)⁻¹ ^ i) / (1 + (q : 𝕜)⁻¹ ^ i)

theorem poonenRainsFactor_apply (q : ℕ) (z : 𝕜) (i : ℕ) :
    poonenRainsFactor q z i = (1 + z * (q : 𝕜)⁻¹ ^ i) / (1 + (q : 𝕜)⁻¹ ^ i) := (rfl)

/-- The initial factor is independent of the field size. -/
@[simp] theorem poonenRainsFactor_apply_zero (q : ℕ) (z : 𝕜) :
    poonenRainsFactor q z 0 = (1 + z) / 2 := by
  simp [poonenRainsFactor_apply, one_add_one_eq_two]

/-- At zero the factors give the product defining the normalizing constant. -/
@[simp] theorem poonenRainsFactor_zero (q i : ℕ) :
    poonenRainsFactor q (0 : 𝕜) i = (1 + (q : 𝕜)⁻¹ ^ i)⁻¹ := by
  simp [poonenRainsFactor_apply]

/-- Each normalized factor has value one at `z = 1` in characteristic zero. -/
@[simp] theorem poonenRainsFactor_one [CharZero 𝕜] (q i : ℕ) :
    poonenRainsFactor q (1 : 𝕜) i = 1 := by
  rw [poonenRainsFactor_apply, one_mul, inv_pow, ← Nat.cast_pow]
  apply div_self
  by_cases h : (↑(q ^ i) : 𝕜) = 0
  · simp [h]
  intro he
  have he' := congrArg (· * (↑(q ^ i) : 𝕜)) he
  rw [add_mul, one_mul, inv_mul_cancel₀ h, zero_mul] at he'
  exact Nat.cast_add_one_ne_zero _ he'

end Factor

/-- Subtracting the value at one isolates the linear dependence on `z - 1`. -/
theorem poonenRainsFactor_sub_one {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    (q : ℕ) (z : 𝕜) (i : ℕ) :
    poonenRainsFactor q z i - 1 = (z - 1) * (q : 𝕜)⁻¹ ^ i / (1 + (q : 𝕜)⁻¹ ^ i) := by
  conv_lhs => rw [← poonenRainsFactor_one q i]
  rw [poonenRainsFactor_apply, poonenRainsFactor_apply, ← sub_div, add_sub_add_left_eq_sub,
    sub_mul]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Poonen–Rains series is summable for every real or complex argument. For the
degenerate parameters `q = 0, 1`, all coefficients of positive degree vanish. -/
theorem summable_poonenRainsWeight_mul_pow (q : ℕ) (z : 𝕜) :
    Summable fun d ↦ (poonenRainsWeight q d : 𝕜) * z ^ d := by
  by_cases hq : 1 < q
  · exact (hasSum_poonenRainsWeight_mul_pow hq z).summable
  rw [← summable_nat_add_iff 1]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [poonenRainsWeight_succ]

/-- The normalized product converges to the generating series for every real or complex
argument. In particular, a vanishing numerator is allowed. -/
theorem hasProd_poonenRainsFactor {q : ℕ} (hq : 1 < q) (z : 𝕜) :
    HasProd (poonenRainsFactor q z) (∑' d, (poonenRainsWeight q d : 𝕜) * z ^ d) := by
  rw [(hasSum_poonenRainsWeight_mul_pow hq z).tsum_eq]
  have hc := (hasProd_poonenRainsConstant q).map (algebraMap ℝ 𝕜)
    (continuous_algebraMap ℝ 𝕜)
  rw [RCLike.algebraMap_eq_ofReal] at hc
  have hz := multipliable_one_add_mul_pow (RCLike.norm_natCast_inv_lt_one hq) z
  refine (hc.mul hz.hasProd).congr_fun fun i ↦ ?_
  simp [poonenRainsFactor_apply, div_eq_mul_inv, mul_comm]

/-- The distance of a factor from one is `‖z - 1‖ q⁻ⁱ / (1 + q⁻ⁱ)`. -/
theorem norm_poonenRainsFactor_sub_one (q : ℕ) (z : 𝕜) (i : ℕ) :
    ‖poonenRainsFactor q z i - 1‖ = ‖z - 1‖ * ‖(q : 𝕜)⁻¹ ^ i‖ / (1 + (q : ℝ)⁻¹ ^ i) := by
  rw [poonenRainsFactor_sub_one, norm_div, norm_mul]
  apply congrArg (‖z - 1‖ * ‖(q : 𝕜)⁻¹ ^ i‖ / ·)
  simpa using RCLike.norm_of_nonneg (K := 𝕜) (r := 1 + (q : ℝ)⁻¹ ^ i) (by positivity)

/-- At index `i` the deviation of the generating factor from one is at most
`‖z - 1‖ q⁻ⁱ`. -/
theorem norm_poonenRainsFactor_sub_one_le (q : ℕ) (z : 𝕜) (i : ℕ) :
    ‖poonenRainsFactor q z i - 1‖ ≤ ‖z - 1‖ * ‖(q : 𝕜)⁻¹ ^ i‖ := by
  rw [norm_poonenRainsFactor_sub_one]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

/-- Absolute convergence of the normalized product, measured by the sum of the distances
of the factors from one. At `q = 0` only the initial factor can differ from one. -/
theorem summable_norm_poonenRainsFactor_sub_one {q : ℕ} (hq : q ≠ 1) (z : 𝕜) :
    Summable fun i ↦ ‖poonenRainsFactor q z i - 1‖ := by
  have ht : ‖(q : 𝕜)⁻¹‖ < 1 := by
    by_cases h : q = 0
    · simp [h]
    exact RCLike.norm_natCast_inv_lt_one (by omega)
  exact ((summable_norm_geometric_of_norm_lt_one ht).mul_left ‖z - 1‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_poonenRainsFactor_sub_one_le q z)

end NormalizedProduct

/-! ### The probability mass function -/

/-- The Poonen–Rains distribution on `ℕ`, as a probability mass function, for `p > 1`. -/
def poonenRainsPMF (p : ℕ) (hp : 1 < p) : PMF ℕ :=
  ⟨fun d ↦ ENNReal.ofReal (poonenRainsWeight p d), by
    rw [← ENNReal.ofReal_one, ← tsum_poonenRainsWeight hp,
      ENNReal.ofReal_tsum_of_nonneg (poonenRainsWeight_nonneg p) (summable_poonenRainsWeight hp)]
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
  rw [poonenRainsPMF_apply, ENNReal.toReal_ofReal (poonenRainsWeight_nonneg p d)]

end TauCeti.Probability
