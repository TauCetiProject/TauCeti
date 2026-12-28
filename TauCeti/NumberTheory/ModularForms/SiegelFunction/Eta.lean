/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The level-two Siegel functions as eta quotients

The three Siegel functions of level two, `g₀ = g_{(0, 1/2)}`, `g₁ = g_{(1/2, 0)}` and
`g₂ = g_{(1/2, 1/2)}`, are quotients of values of Mathlib's Dedekind eta function
`η = ModularForm.eta`, with exact constants:
`g₀(τ) = 2 i (η(2τ) / η(τ))²`, `g₁(τ) = -(η(τ/2) / η(τ))²` and
`g₂(τ) = -e^{-π i / 3} (η((τ + 1)/2) / η(τ))²`.
The first is the case `n = 2` of a level-`n` identity, valid for every `n ≥ 1`: the product of
the Siegel functions `g_{(0, k/n)}` over `0 < k < n` is `iⁿ⁻¹ n (η(n τ) / η(τ))²`
(`prod_siegelFunction_zero_div_eq_eta`). Its twelfth power is `n¹² Δ(n τ) / Δ(τ)`, the ratio of
the discriminant of the superlattice `ℤ τ + ℤ / n` to that of `ℤ τ + ℤ`. The other two follow
from the product expansions of `g₁, g₂` and the product identities for `η` at `τ/2` and
`(τ + 1)/2`.

The transformation of `η` under `S : τ ↦ -1/τ` then gives the transformation of the level-two
Siegel functions under `S`, with exact roots of unity:
`g₀(-1/τ) = -i g₁(τ)`, `g₁(-1/τ) = i g₀(τ)` and `g₂(-1/τ) = g₂(τ)`; the last follows from the first
two and `g₀ g₁ g₂ = 2 ζ₈`. Together with the translations `τ ↦ τ + 1`
(`siegelFunction_zero_half_apply_add_one` and its two companions) this shows that `SL₂(ℤ)`
permutes the twelfth powers `g₀¹², g₁¹², g₂¹²`: `S` exchanges `g₀¹²` and `g₁¹²` and fixes `g₂¹²`,
while `T` fixes `g₀¹²` and exchanges `g₁¹²` and `g₂¹²`. Equivalently, the monic cubic
`(X - g₀¹²)(X - g₁¹²)(X - g₂¹²)` is invariant under `SL₂(ℤ)`: its coefficients are
`SL₂(ℤ)`-invariant holomorphic functions on the upper half-plane. This is the input for expressing
the cube root `γ₂` of `j` through the level-two Siegel functions.

## Main results

* `TauCeti.ModularForm.siegelFunction_zero_half_eq_eta`,
  `TauCeti.ModularForm.siegelFunction_half_zero_eq_eta`,
  `TauCeti.ModularForm.siegelFunction_half_half_eq_eta`: `g₀, g₁, g₂` as eta quotients.
* `TauCeti.ModularForm.prod_siegelFunction_zero_div_eq_eta`:
  `∏_{0 < k < n} g_{(0, k/n)}(τ) = iⁿ⁻¹ n (η(n τ) / η(τ))²`.
* `TauCeti.ModularForm.siegelFunction_zero_half_apply_neg_one_div`,
  `TauCeti.ModularForm.siegelFunction_half_zero_apply_neg_one_div`,
  `TauCeti.ModularForm.siegelFunction_half_half_apply_neg_one_div`: the transformation of
  `g₀, g₁, g₂` under `τ ↦ -1/τ`.
* `TauCeti.ModularForm.prod_X_sub_C_siegelFunction_pow_twelve_smul`: the cubic with roots
  `g₀¹², g₁¹², g₂¹²` is invariant under `SL₂(ℤ)`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §12 (Weber's functions `𝔣, 𝔣₁, 𝔣₂` as eta quotients and
  their transformations under `SL₂(ℤ)`).
* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1.
-/

public section

open Complex Polynomial
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups

namespace TauCeti.ModularForm

/-! ### The product of the Siegel functions `g_{(0, k/n)}` -/

/-- `g_{(0, k / n)}(τ) = -e^{π i τ / 6} e^{-π i k / n} θ_q(ζₙᵏ)` with `q = e^{2π i τ}` and
`ζₙ = e^{2π i / n}`. -/
private theorem siegelFunction_zero_div (k n : ℕ) (τ : ℂ) :
    siegelFunction ![0, (k : ℝ) / n] τ =
      -cexp (π * I * τ / 6) * cexp (-(π * I * k / n)) *
        qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I / n) ^ k) := by
  have hw : cexp (2 * π * I * (((0 : ℝ) : ℂ) * τ + (((k : ℝ) / n : ℝ) : ℂ))) =
      cexp (2 * π * I / n) ^ k := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hB : cexp (π * I * bernoulliFun 2 0 * τ) = cexp (π * I * τ / 6) := by
    rw [bernoulliFun_two]
    congr 1
    push_cast
    ring
  have hph : cexp (π * I * (((k : ℝ) / n : ℝ) : ℂ) * (((0 : ℝ) : ℂ) - 1)) =
      cexp (-(π * I * k / n)) := by
    congr 1
    push_cast
    ring
  rw [siegelFunction_eq_qTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hw, hB, hph]

/-- The phases of the product: `(-1)ᵐ ∏_{k < m} e^{-π i (k + 1) / (m + 1)} = iᵐ`. -/
private theorem neg_one_pow_mul_prod_exp_eq_I_pow (m : ℕ) :
    (-1 : ℂ) ^ m * ∏ k ∈ Finset.range m, cexp (-(π * I * (1 + k : ℕ) / (m + 1 : ℕ))) = I ^ m := by
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((1 + k : ℕ) : ℂ) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have e₁ : (-1 : ℂ) ^ m = cexp (m * (π * I)) := by rw [Complex.exp_natCast_mul, exp_pi_mul_I]
  have e₂ : I ^ m = cexp (m * (π / 2 * I)) := by
    rw [Complex.exp_natCast_mul, exp_pi_div_two_mul_I]
  have e₃ : ∑ k ∈ Finset.range m, -(π * I * (1 + k : ℕ) / (m + 1 : ℕ)) =
      -(π * I / (m + 1 : ℕ)) * ∑ k ∈ Finset.range m, ((1 + k : ℕ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [e₁, e₂, ← Complex.exp_sum, ← Complex.exp_add, e₃, hsum]
  congr 1
  push_cast
  field_simp
  ring

/-- **The product of the Siegel functions `g_{(0, k/n)}`, `0 < k < n`, as an eta quotient**:
`∏_{0 < k < n} g_{(0, k/n)}(τ) = iⁿ⁻¹ n (η(n τ) / η(τ))²` on the upper half-plane. -/
theorem prod_siegelFunction_zero_div_eq_eta {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ k ∈ Finset.Ico 1 n, siegelFunction ![0, (k : ℝ) / n] τ =
      I ^ (n - 1) * n * (η (n * τ) / η τ) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set q := cexp (2 * π * I * τ) with hq_def
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hζ : IsPrimitiveRoot (cexp (2 * π * I / (m + 1 : ℕ))) (m + 1) :=
    Complex.isPrimitiveRoot_exp (m + 1) m.succ_ne_zero
  have hP : ∏' j : ℕ, (1 - q ^ (j + 1)) ≠ 0 := tprod_one_sub_pow_ne_zero hq
  have hθ := prod_qTheta_pow_succ_mul_tprod_sq hq hζ
  have hE : (cexp (2 * π * I * ((m + 1 : ℕ) * τ) / 24) / cexp (2 * π * I * τ / 24)) ^ 2 =
      cexp (π * I * τ / 6) ^ m := by
    rw [← Complex.exp_sub, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hqn : cexp (2 * π * I * ((m + 1 : ℕ) * τ)) = q ^ (m + 1) := by
    rw [hq_def, ← Complex.exp_natCast_mul]
    congr 1
    ring
  have hΘ : ∏ k ∈ Finset.range m, qTheta q (cexp (2 * π * I / (m + 1 : ℕ)) ^ (1 + k)) =
      (m + 1) * (∏' j : ℕ, (1 - (q ^ (m + 1)) ^ (j + 1))) ^ 2 /
        (∏' j : ℕ, (1 - q ^ (j + 1))) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hP), ← hθ]
    simp only [add_comm 1]
  -- the product of the Siegel functions splits into an exponential factor, a phase and `hΘ`
  have hg : ∏ k ∈ Finset.Ico 1 (m + 1), siegelFunction ![0, (k : ℝ) / (m + 1 : ℕ)] τ =
      (-cexp (π * I * τ / 6)) ^ m *
        (∏ k ∈ Finset.range m, cexp (-(π * I * (1 + k : ℕ) / (m + 1 : ℕ)))) *
        ∏ k ∈ Finset.range m, qTheta q (cexp (2 * π * I / (m + 1 : ℕ)) ^ (1 + k)) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
      Finset.prod_congr rfl fun k _ ↦ siegelFunction_zero_div (1 + k) (m + 1) τ,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  -- the eta quotient in the same terms
  have hη : (η ((m + 1 : ℕ) * τ) / η τ) ^ 2 = cexp (π * I * τ / 6) ^ m *
      ((∏' j : ℕ, (1 - (q ^ (m + 1)) ^ (j + 1))) ^ 2 / (∏' j : ℕ, (1 - q ^ (j + 1))) ^ 2) := by
    rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hqn, ← hq_def, mul_div_mul_comm, mul_pow,
      hE, div_pow]
  rw [Nat.add_sub_cancel, hg, hΘ, hη, ← neg_one_pow_mul_prod_exp_eq_I_pow m, neg_pow]
  push_cast
  field_simp

/-! ### Eta quotients -/

/-- `g_{(0, 1/2)}(τ) = 2 i (η(2τ) / η(τ))²` on the upper half-plane: the case `n = 2` of
`TauCeti.ModularForm.prod_siegelFunction_zero_div_eq_eta`. -/
theorem siegelFunction_zero_half_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] τ = 2 * I * (η (2 * τ) / η τ) ^ 2 := by
  convert prod_siegelFunction_zero_div_eq_eta (n := 2) two_pos hτ using 1
  · norm_num
  · push_cast
    ring

/-- `g_{(1/2, 0)}(τ) = -(η(τ/2) / η(τ))²` on the upper half-plane. -/
theorem siegelFunction_half_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] τ = -(η (τ / 2) / η τ) ^ 2 := by
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have he : cexp (-(π * I * τ / 12)) = cexp (-(π * I * τ / 24)) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [siegelFunction_half_zero hτ, eta_div_two hτ, he]
  field_simp

/-- `g_{(1/2, 1/2)}(τ) = -e^{-π i / 3} (η((τ + 1)/2) / η(τ))²` on the upper half-plane. -/
theorem siegelFunction_half_half_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] τ = -cexp (-(π * I / 3)) * (η ((τ + 1) / 2) / η τ) ^ 2 := by
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have he : cexp (-(π * I / 4)) * cexp (-(π * I * τ / 12)) =
      cexp (-(π * I / 3)) * cexp (π * I / 24) ^ 2 * cexp (-(π * I * τ / 24)) ^ 2 := by
    simp only [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hq : (cexp (π * I / 24) * cexp (-(π * I * τ / 24)) * η τ *
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) / η τ =
      cexp (π * I / 24) * cexp (-(π * I * τ / 24)) *
        ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1)) := by
    field_simp
  rw [siegelFunction_half_half hτ, eta_add_one_div_two hτ, hq]
  linear_combination (-(∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2) * he

/-! ### The transformation `τ ↦ -1/τ` -/

/-- `g₀(-1/τ) = -i g₁(τ)` on the upper half-plane, where `g₀ = g_{(0, 1/2)}` and
`g₁ = g_{(1/2, 0)}`. -/
theorem siegelFunction_zero_half_apply_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] (-1 / τ) = -I * siegelFunction ![1 / 2, 0] τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have hτ₂ : 0 < (τ / 2).im := by simpa using hτ
  have him : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have harg : 2 * (-1 / τ) = -1 / (τ / 2) := by field_simp
  rw [siegelFunction_zero_half_eq_eta him,
    siegelFunction_half_zero_eq_eta hτ, harg, div_pow, div_pow,
    eta_neg_one_div_sq hτ₂, eta_neg_one_div_sq hτ]
  field_simp

/-- `g₁(-1/τ) = i g₀(τ)` on the upper half-plane, where `g₀ = g_{(0, 1/2)}` and
`g₁ = g_{(1/2, 0)}`. -/
theorem siegelFunction_half_zero_apply_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] (-1 / τ) = I * siegelFunction ![0, 1 / 2] τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have hτ₂ : 0 < (2 * τ).im := by simpa using hτ
  have him : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hI (x : ℂ) : I * (2 * I * x) = -2 * x := by linear_combination 2 * x * I_sq
  have harg : -1 / τ / 2 = -1 / (2 * τ) := by field_simp
  rw [siegelFunction_half_zero_eq_eta him,
    siegelFunction_zero_half_eq_eta hτ, hI, harg, div_pow, div_pow,
    eta_neg_one_div_sq hτ₂, eta_neg_one_div_sq hτ]
  field_simp

/-- `g₂(-1/τ) = g₂(τ)` on the upper half-plane, where `g₂ = g_{(1/2, 1/2)}`. -/
theorem siegelFunction_half_half_apply_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] (-1 / τ) = siegelFunction ![1 / 2, 1 / 2] τ := by
  -- Compare `g₀ g₁ g₂ = 2 ζ₈` at `-1/τ` and at `τ`: the factors `g₀ g₁` agree.
  have him : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have h₁ := siegelFunction_zero_half_mul_half_zero_mul_half_half him
  rw [siegelFunction_zero_half_apply_neg_one_div hτ,
    siegelFunction_half_zero_apply_neg_one_div hτ] at h₁
  have h₂ := siegelFunction_zero_half_mul_half_zero_mul_half_half hτ
  have h₀ : siegelFunction ![0, 1 / 2] τ * siegelFunction ![1 / 2, 0] τ ≠ 0 :=
    mul_ne_zero (siegelFunction_ne_zero_of_apply_eq_half (i := 1) (by simp) hτ)
      (siegelFunction_ne_zero_of_apply_eq_half (i := 0) (by simp) hτ)
  refine mul_left_cancel₀ h₀ ?_
  linear_combination h₁ - h₂ + siegelFunction ![0, 1 / 2] τ * siegelFunction ![1 / 2, 0] τ *
    siegelFunction ![1 / 2, 1 / 2] (-1 / τ) * I_sq

/-! ### The action of `SL₂(ℤ)` on the twelfth powers -/

/-- The cubic `(X - g₀¹²)(X - g₁¹²)(X - g₂¹²)` is fixed by `S`. -/
private theorem prod_X_sub_C_siegelFunction_pow_twelve_S_smul (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] ↑(ModularGroup.S • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 0] ↑(ModularGroup.S • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] ↑(ModularGroup.S • τ) ^ 12)) =
      (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) := by
  have hI : I ^ 12 = 1 := by
    have h12 : 12 = 4 * 3 := by norm_num
    rw [h12, pow_mul, I_pow_four, one_pow]
  have hneg : (-1 : ℂ) ^ 12 = 1 := by norm_num
  rw [ModularGroup.coe_S_smul, siegelFunction_zero_half_apply_neg_one_div τ.im_pos,
    siegelFunction_half_zero_apply_neg_one_div τ.im_pos,
    siegelFunction_half_half_apply_neg_one_div τ.im_pos, mul_pow, mul_pow, neg_pow, hI, hneg]
  simp only [one_mul]
  ring

/-- The cubic `(X - g₀¹²)(X - g₁¹²)(X - g₂¹²)` is fixed by `T`. -/
private theorem prod_X_sub_C_siegelFunction_pow_twelve_T_smul (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] ↑(ModularGroup.T • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 0] ↑(ModularGroup.T • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] ↑(ModularGroup.T • τ) ^ 12)) =
      (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) := by
  have h₆ : cexp (π * I / 6) ^ 12 = 1 := by
    have harg : ((12 : ℕ) : ℂ) * (π * I / 6) = 2 * π * I := by push_cast; ring
    rw [← Complex.exp_natCast_mul, harg, exp_two_pi_mul_I]
  have h₃ : cexp (-(π * I / 3)) ^ 12 = 1 := by
    have harg : ((12 : ℕ) : ℂ) * -(π * I / 3) = ((-2 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [← Complex.exp_natCast_mul, harg, exp_int_mul_two_pi_mul_I]
  rw [ModularGroup.coe_T_smul, siegelFunction_zero_half_apply_add_one,
    siegelFunction_half_zero_apply_add_one, siegelFunction_half_half_apply_add_one, mul_pow,
    mul_pow, mul_pow, h₆, h₃]
  simp only [one_mul]
  ring

/-- **`SL₂(ℤ)` permutes the twelfth powers of the level-two Siegel functions**: for every
`γ ∈ SL₂(ℤ)` and `τ` in the upper half-plane, the monic cubic `(X - g₀¹²)(X - g₁¹²)(X - g₂¹²)`
takes the same value at `γ τ` as at `τ`, where `g₀ = g_{(0, 1/2)}`, `g₁ = g_{(1/2, 0)}` and
`g₂ = g_{(1/2, 1/2)}`. -/
theorem prod_X_sub_C_siegelFunction_pow_twelve_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] ↑(γ • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 0] ↑(γ • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] ↑(γ • τ) ^ 12)) =
      (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) :=
  TauCeti.Matrix.SpecialLinearGroup.apply_smul_eq_of_S_smul_of_T_smul
    (f := fun τ : ℍ ↦ (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) *
      (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)))
    prod_X_sub_C_siegelFunction_pow_twelve_S_smul prod_X_sub_C_siegelFunction_pow_twelve_T_smul γ τ

end TauCeti.ModularForm
