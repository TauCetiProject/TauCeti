/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativeFormula
import TauCeti.Algebra.BigOperators.SymmetricIcc
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SymmetricSineProd

/-!
# Double products for the Jacobi theta functions

For `0 < τ.im` the four Jacobi theta functions are double products over a lattice of linear
factors, taken as iterated limits (DLMF 20.5.14–20.5.17). With
`w₁ = (m + n τ) π`, `w₂ = (m - 1 / 2 + n τ) π`, `w₃ = (m - 1 / 2 + (n - 1 / 2) τ) π` and
`w₄ = (m + (n - 1 / 2) τ) π`, the inner limit `Lⱼ n` of the products of `1 + z / wⱼ` over `m`
exists for every integer `n`, and `cⱼ * ∏ n, Lⱼ n` tends to `θⱼ(z | τ)`, where `c₁ = z θ₁'(0 | τ)`
and `cⱼ = θⱼ(0 | τ)` for `j = 2, 3, 4`. The index `m` runs over `-M ≤ m ≤ M` for `j = 1, 4` and
over `1 - M ≤ m ≤ M` for `j = 2, 3`; the index `n` runs over `-N ≤ n ≤ N` for `j = 1, 2` and
over `1 - N ≤ n ≤ N` for `j = 3, 4`; the factor `(m, n) = (0, 0)` is omitted for `j = 1`. The
pairing of the factors matters, because the double products do not converge absolutely.

The inner limits are quotients of sines or cosines, by Euler's sine product over a symmetric
range (`Complex.tendsto_prod_Icc_one_add_div_intCast_add_mul_pi`), and the outer limits are the
trigonometric forms of the Jacobi triple product
(`TauCeti.hasProd_jacobiThetaFour_div_jacobiThetaFour_zero` and its companions).

## Main results

* `TauCeti.tendsto_jacobiThetaOne_doubleProd`, `TauCeti.tendsto_jacobiThetaTwo_doubleProd`,
  `TauCeti.tendsto_jacobiThetaThree_doubleProd`, `TauCeti.tendsto_jacobiThetaFour_doubleProd`:
  the four double products.
* `TauCeti.tendsto_deriv_jacobiThetaOne_zero_mul_prod_sin_div_sin`,
  `TauCeti.tendsto_jacobiThetaTwo_zero_mul_prod_cos_div_cos`,
  `TauCeti.tendsto_jacobiThetaThree_zero_mul_prod_cos_div_cos`,
  `TauCeti.tendsto_jacobiThetaFour_zero_mul_prod_sin_div_sin`: the outer limits, with the inner
  limits in closed form.
* `TauCeti.not_summable_div_intCast_add_intCast_mul_mul_pi`: for `z ≠ 0` the family
  `(m, n) ↦ z / ((m + n τ) π)` is not summable.

## References

* NIST *Digital Library of Mathematical Functions*, 20.5.14–20.5.17.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
  `DLMF/Theta/Products/LogDerivativesAndDoubleProducts.lean`, from which the route is adapted.
-/

public section

open Complex Finset Filter Topology
open scoped Real

namespace TauCeti

/-- The factors at `-a` and at `a` of a product of sine quotients combine into the factor of the
trigonometric product for `θ₁` and `θ₄`. -/
private theorem sin_neg_add_div_mul_sin_add_div (a z : ℂ) :
    sin (-a + z) / sin (-a) * (sin (a + z) / sin a) = sin (a + z) * sin (a - z) / sin a ^ 2 := by
  rw [neg_add_eq_sub, ← neg_sub a z, sin_neg, sin_neg, neg_div_neg_eq, div_mul_div_comm, sq,
    mul_comm (sin (a - z))]

/-- The factors at `-a` and at `a` of a product of cosine quotients combine into the factor of the
trigonometric product for `θ₂` and `θ₃`. -/
private theorem cos_neg_add_div_mul_cos_add_div (a z : ℂ) :
    cos (-a + z) / cos (-a) * (cos (a + z) / cos a) = cos (a + z) * cos (a - z) / cos a ^ 2 := by
  rw [neg_add_eq_sub, ← neg_sub a z, cos_neg, cos_neg, div_mul_div_comm, sq,
    mul_comm (cos (a - z))]

/-- The half-period points `π (n - 1 / 2) τ` are not real. -/
private theorem im_pi_mul_intCast_sub_half_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    ((π : ℂ) * ((n - 1 / 2) * τ)).im ≠ 0 := by
  have e : ((π : ℂ) * ((n - 1 / 2) * τ)).im = π * (((n : ℝ) - 1 / 2) * τ.im) := by simp
  rw [e]
  refine mul_ne_zero Real.pi_ne_zero (mul_ne_zero (fun h ↦ ?_) hτ.ne')
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The period points `π n τ` with `n ≠ 0` are not real. -/
private theorem im_pi_mul_intCast_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {n : ℤ} (hn : n ≠ 0) :
    ((π : ℂ) * (n * τ)).im ≠ 0 := by
  have e : ((π : ℂ) * (n * τ)).im = π * ((n : ℝ) * τ.im) := by simp
  rw [e]
  exact mul_ne_zero Real.pi_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hn) hτ.ne')

/-- The argument `π (n - 1 / 2) τ` at `n = -k`. -/
private theorem pi_mul_neg_natCast_sub_half_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * ((((-(k : ℤ) : ℤ) : ℂ) - 1 / 2) * τ) = -((k + 1 / 2) * π * τ) := by
  push_cast
  ring

/-- The argument `π (n - 1 / 2) τ` at `n = k + 1`. -/
private theorem pi_mul_natCast_add_one_sub_half_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * (((((k : ℤ) + 1 : ℤ) : ℂ) - 1 / 2) * τ) = (k + 1 / 2) * π * τ := by
  push_cast
  ring

/-- The argument `π n τ` at `n = -(k + 1)`. -/
private theorem pi_mul_neg_natCast_add_one_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * (((-((k : ℤ) + 1) : ℤ) : ℂ) * τ) = -((k + 1) * π * τ) := by
  push_cast
  ring

/-- The argument `π n τ` at `n = k + 1`. -/
private theorem pi_mul_natCast_add_one_mul (τ : ℂ) (k : ℕ) :
    (π : ℂ) * ((((k : ℤ) + 1 : ℤ) : ℂ) * τ) = (k + 1) * π * τ := by
  push_cast
  ring

/-! ### `θ₄` -/

/-- The outer limit for `θ₄`: `θ₄(0 | τ)` times the product of
`sin (π (n - 1 / 2) τ + z) / sin (π (n - 1 / 2) τ)` over `1 - N ≤ n ≤ N` tends to `θ₄(z | τ)`. -/
theorem tendsto_jacobiThetaFour_zero_mul_prod_sin_div_sin (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ jacobiThetaFour 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N,
        sin (π * ((n - 1 / 2) * τ) + z) / sin (π * ((n - 1 / 2) * τ))) atTop
      (𝓝 (jacobiThetaFour z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaFour_undef _ hτ, zero_mul]
    exact tendsto_const_nhds
  have h := ((hasProd_jacobiThetaFour_div_jacobiThetaFour_zero z hτ).tendsto_prod_nat).const_mul
    (jacobiThetaFour 0 τ)
  rw [mul_div_cancel₀ _ (jacobiThetaFour_zero_ne_zero hτ)] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_one_sub_natCast_eq_prod_range]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [pi_mul_neg_natCast_sub_half_mul, pi_mul_natCast_add_one_sub_half_mul,
    sin_neg_add_div_mul_sin_add_div]

/-- **The double product for `θ₄`** (DLMF 20.5.17): the inner limits over `-M ≤ m ≤ M` of the
products of `1 + z / ((m + (n - 1 / 2) τ) π)` exist, and `θ₄(0 | τ)` times their product over
`1 - N ≤ n ≤ N` tends to `θ₄(z | τ)`. -/
theorem tendsto_jacobiThetaFour_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (-(M : ℤ)) M,
          (1 + z / ((m + (n - 1 / 2) * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ jacobiThetaFour 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N, L n) atTop
        (𝓝 (jacobiThetaFour z τ)) :=
  ⟨_, fun n ↦ tendsto_prod_Icc_one_add_div_intCast_add_mul_pi
    (sin_ne_zero_of_im_ne_zero (im_pi_mul_intCast_sub_half_mul_ne_zero hτ n)) z,
    tendsto_jacobiThetaFour_zero_mul_prod_sin_div_sin z τ⟩

/-! ### `θ₃` -/

/-- The outer limit for `θ₃`: `θ₃(0 | τ)` times the product of
`cos (π (n - 1 / 2) τ + z) / cos (π (n - 1 / 2) τ)` over `1 - N ≤ n ≤ N` tends to `θ₃(z | τ)`. -/
theorem tendsto_jacobiThetaThree_zero_mul_prod_cos_div_cos (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ jacobiThetaThree 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N,
        cos (π * ((n - 1 / 2) * τ) + z) / cos (π * ((n - 1 / 2) * τ))) atTop
      (𝓝 (jacobiThetaThree z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaThree_undef _ hτ, zero_mul]
    exact tendsto_const_nhds
  have h := ((hasProd_jacobiThetaThree_div_jacobiThetaThree_zero z hτ).tendsto_prod_nat).const_mul
    (jacobiThetaThree 0 τ)
  rw [mul_div_cancel₀ _ (jacobiThetaThree_zero_ne_zero hτ)] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_one_sub_natCast_eq_prod_range]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [pi_mul_neg_natCast_sub_half_mul, pi_mul_natCast_add_one_sub_half_mul,
    cos_neg_add_div_mul_cos_add_div]

/-- **The double product for `θ₃`** (DLMF 20.5.16): the inner limits over `1 - M ≤ m ≤ M` of the
products of `1 + z / ((m - 1 / 2 + (n - 1 / 2) τ) π)` exist, and `θ₃(0 | τ)` times their product
over `1 - N ≤ n ≤ N` tends to `θ₃(z | τ)`. -/
theorem tendsto_jacobiThetaThree_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (1 - (M : ℤ)) M,
          (1 + z / ((m - 1 / 2 + (n - 1 / 2) * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ jacobiThetaThree 0 τ * ∏ n ∈ Icc (1 - (N : ℤ)) N, L n) atTop
        (𝓝 (jacobiThetaThree z τ)) :=
  ⟨_, fun n ↦ tendsto_prod_Icc_one_sub_one_add_div_intCast_sub_half_add_mul_pi
    (cos_ne_zero_of_im_ne_zero (im_pi_mul_intCast_sub_half_mul_ne_zero hτ n)) z,
    tendsto_jacobiThetaThree_zero_mul_prod_cos_div_cos z τ⟩

/-! ### `θ₂` -/

/-- The cosine does not vanish at the period points `π n τ`. -/
private theorem cos_pi_mul_intCast_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    cos (π * (n * τ)) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Int.cast_zero, zero_mul, mul_zero, cos_zero]
    exact one_ne_zero
  · exact cos_ne_zero_of_im_ne_zero (im_pi_mul_intCast_mul_ne_zero hτ hn)

/-- The outer limit for `θ₂`: `θ₂(0 | τ)` times the product of `cos (π n τ + z) / cos (π n τ)`
over `-N ≤ n ≤ N` tends to `θ₂(z | τ)`. -/
theorem tendsto_jacobiThetaTwo_zero_mul_prod_cos_div_cos (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ jacobiThetaTwo 0 τ * ∏ n ∈ Icc (-(N : ℤ)) N,
        cos (π * (n * τ) + z) / cos (π * (n * τ))) atTop (𝓝 (jacobiThetaTwo z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaTwo_undef _ hτ, zero_mul]
    exact tendsto_const_nhds
  have h := ((multipliable_cos_add_mul_cos_sub_div_cos_sq z hτ).hasProd.tendsto_prod_nat).const_mul
    (jacobiThetaTwo 0 τ * cos z)
  rw [← jacobiThetaTwo_eq_mul_cos_mul_tprod z hτ] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_neg_natCast_eq_mul_prod_range, Int.cast_zero, zero_mul, mul_zero, zero_add,
    cos_zero, div_one, mul_assoc]
  refine congrArg _ (congrArg _ (prod_congr rfl fun k _ ↦ ?_))
  rw [pi_mul_neg_natCast_add_one_mul, pi_mul_natCast_add_one_mul,
    cos_neg_add_div_mul_cos_add_div]

/-- **The double product for `θ₂`** (DLMF 20.5.15): the inner limits over `1 - M ≤ m ≤ M` of the
products of `1 + z / ((m - 1 / 2 + n τ) π)` exist, and `θ₂(0 | τ)` times their product over
`-N ≤ n ≤ N` tends to `θ₂(z | τ)`. -/
theorem tendsto_jacobiThetaTwo_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (1 - (M : ℤ)) M,
          (1 + z / ((m - 1 / 2 + n * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ jacobiThetaTwo 0 τ * ∏ n ∈ Icc (-(N : ℤ)) N, L n) atTop
        (𝓝 (jacobiThetaTwo z τ)) :=
  ⟨_, fun n ↦ tendsto_prod_Icc_one_sub_one_add_div_intCast_sub_half_add_mul_pi
    (cos_pi_mul_intCast_mul_ne_zero hτ n) z,
    tendsto_jacobiThetaTwo_zero_mul_prod_cos_div_cos z τ⟩

/-! ### `θ₁` -/

/-- The outer limit for `θ₁`: `θ₁'(0 | τ) sin z` times the product of
`sin (π n τ + z) / sin (π n τ)` over the nonzero `n` with `-N ≤ n ≤ N` tends to `θ₁(z | τ)`. -/
theorem tendsto_deriv_jacobiThetaOne_zero_mul_prod_sin_div_sin (z τ : ℂ) :
    Tendsto (fun N : ℕ ↦ deriv (jacobiThetaOne · τ) 0 * sin z *
        ∏ n ∈ Icc (-(N : ℤ)) N, (if n = 0 then 1 else sin (π * (n * τ) + z) / sin (π * (n * τ))))
      atTop (𝓝 (jacobiThetaOne z τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, deriv_const, zero_mul]
    exact tendsto_const_nhds
  have h := ((multipliable_sin_add_mul_sin_sub_div_sin_sq z hτ).hasProd.tendsto_prod_nat).const_mul
    (deriv (jacobiThetaOne · τ) 0 * sin z)
  rw [← jacobiThetaOne_eq_deriv_mul_sin_mul_tprod z hτ] at h
  refine h.congr fun N ↦ ?_
  rw [prod_Icc_neg_natCast_eq_mul_prod_range, ite_eq_left rfl, one_mul]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), pi_mul_neg_natCast_add_one_mul,
    pi_mul_natCast_add_one_mul, sin_neg_add_div_mul_sin_add_div]

/-- **The double product for `θ₁`** (DLMF 20.5.14): the inner limits over `-M ≤ m ≤ M` of the
products of `1 + z / ((m + n τ) π)`, with the factor `(m, n) = (0, 0)` omitted, exist, and
`z θ₁'(0 | τ)` times their product over `-N ≤ n ≤ N` tends to `θ₁(z | τ)`. -/
theorem tendsto_jacobiThetaOne_doubleProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : ℤ → ℂ,
      (∀ n : ℤ, Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (-(M : ℤ)) M,
          (if m = 0 ∧ n = 0 then 1 else 1 + z / ((m + n * τ) * π))) atTop (𝓝 (L n))) ∧
      Tendsto (fun N : ℕ ↦ z * deriv (jacobiThetaOne · τ) 0 * ∏ n ∈ Icc (-(N : ℤ)) N, L n)
        atTop (𝓝 (jacobiThetaOne z τ)) := by
  refine ⟨fun n ↦ (if n = 0 then (if z = 0 then 1 else sin z / z) else 1) *
    (if n = 0 then 1 else sin (π * (n * τ) + z) / sin (π * (n * τ))), fun n ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [and_true, Int.cast_zero, zero_mul, add_zero, ite_true, mul_one]
      rcases eq_or_ne z 0 with rfl | hz
      · simp only [zero_div, add_zero, ite_self, prod_const_one, ite_true]
        exact tendsto_const_nhds
      · rw [ite_eq_right hz]
        exact tendsto_prod_Icc_ite_one_add_div_intCast_mul_pi hz
    · simp only [hn, and_false, ite_false, one_mul]
      exact tendsto_prod_Icc_one_add_div_intCast_add_mul_pi
        (sin_ne_zero_of_im_ne_zero (im_pi_mul_intCast_mul_ne_zero hτ hn)) z
  · refine (tendsto_deriv_jacobiThetaOne_zero_mul_prod_sin_div_sin z τ).congr fun N ↦ ?_
    have h0 : (0 : ℤ) ∈ Icc (-(N : ℤ)) N := mem_Icc.2 ⟨by omega, by omega⟩
    have hz : z * (if z = 0 then 1 else sin z / z) = sin z := by
      rcases eq_or_ne z 0 with rfl | hz
      · rw [zero_mul, sin_zero]
      · rw [ite_eq_right hz, mul_div_cancel₀ _ hz]
    rw [prod_mul_distrib, prod_ite_eq' _ (0 : ℤ) fun _ ↦ (if z = 0 then 1 else sin z / z),
      ite_eq_left h0]
    conv_lhs => rw [← hz]
    ring

/-! ### Failure of absolute convergence -/

/-- For `z ≠ 0` the family `(m, n) ↦ z / ((m + n τ) π)` of the terms of the double products is
not summable: already the terms with `n = 0` and `m ≥ 1` form a multiple of the harmonic
series. -/
theorem not_summable_div_intCast_add_intCast_mul_mul_pi {z : ℂ} (hz : z ≠ 0) (τ : ℂ) :
    ¬ Summable fun p : ℤ × ℤ ↦ z / ((p.1 + p.2 * τ) * π) := by
  intro hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hinj : Function.Injective fun n : ℕ ↦ (((n : ℤ) + 1), (0 : ℤ)) := fun a b h ↦ by
    simpa using h
  have h1 := (hs.comp_injective hinj).mul_left (π / z)
  have h2 : Summable fun n : ℕ ↦ ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    refine h1.congr fun n ↦ ?_
    have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    simp only [Function.comp_apply]
    push_cast
    field_simp
    ring
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).1 (Complex.summable_ofReal.1 h2))

end TauCeti
