/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.ModularUnit
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Product

/-!
# Siegel functions as modular functions with cyclotomic Fourier coefficients

For `a ∈ ℤ²` and `N ≥ 1`, the power `g_{a/N}^{12N / gcd(6, N)}` of the Siegel function is a
modular function of level `N` whose Fourier expansion at `∞`, in `x = exp (2πiτ / N)`, has its
coefficients in the cyclotomic field `ℚ(ζ_N)` (Shin, Remark 2.2). So the Siegel modular units
`∏ g_{aᵢ/N}^{mᵢ}` with every exponent `mᵢ` divisible by `12N / gcd(6, N)` lie in the field `F_N`
of modular functions of level `N` with coefficients in `ℚ(ζ_N)` (`TauCeti.modularFunctionField`).
For example `g_{(0, 1/2)}¹²` and the other twelfth powers of the level-two Siegel functions lie in
`F_2`, and the twelfth powers of the level-three ones lie in `F_3`.

Write `x = exp (2πiτ / N)` and `ζ = exp (2πi / N)`. Translating `a` by `N ℤ²` does not change
`g_{a/N}^{12N / gcd(6, N)}` (`TauCeti.ModularForm.siegelFunction_add_intCast_pow_twelve_mul`), so
we may take `0 ≤ a₁ < N`. Then `q = xᴺ` and `exp (2πi (a₁τ + a₂) / N) = ζ^{a₂} x^{a₁}`, and the
product defining the Siegel function becomes

  `g_{a/N} = -exp (πi B₂(a₁/N) τ) exp (πi a₂ (a₁ - N) / N²)`
    `· ∏_{n ≥ 0} (1 - ζ^{a₂} x^{N n + a₁}) ∏_{n ≥ 0} (1 - ζ^{-a₂} x^{N (n + 1) - a₁})`.

With `g = gcd(6, N)`, the power `12N / g` turns the leading exponential into the integral power
`x^{(6/g) a₁² - (6N/g) a₁ + N²/g}` and the constant into the root of unity
`ζ^{(6/g) a₂ (a₁ - N)}`, while the two products have Taylor coefficients in `ℤ[ζ_N]`
(`TauCeti.UpperHalfPlane.qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem`).

## Main results

* `TauCeti.ModularForm.meromorphicAt_cuspFunction_siegelFunction_pow` and
  `TauCeti.ModularForm.laurentQExpansion_siegelFunction_pow_coeff_mem`: for every `a ∈ ℤ²`, the
  function `g_{a/N}^{12N / gcd(6, N)}` is meromorphic at `∞`, and its Laurent expansion in
  `x = exp (2πiτ / N)` has its coefficients in every subring of `ℂ` containing the `N`-th roots
  of unity, such as `ℚ(ζ_N)` or the ring of algebraic integers.
* `TauCeti.ModularForm.siegelMeromorphicFunction_mem_coeffSubfield` and
  `TauCeti.ModularForm.siegelMeromorphicFunction_mem_modularFunctionField`: the Siegel modular
  unit `∏ g_{aᵢ/N}^{mᵢ}` has its coefficients in every such subfield, so lies in `F_N`, when
  `12N / gcd(6, N)` divides every exponent `mᵢ`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Proposition 2.1 and
  Remark 2.2.
* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1, and Chapter 3, §5.
-/

public noncomputable section

open Complex UpperHalfPlane Subgroup.CompactifiedQuotient
open scoped Real

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

variable {N : ℕ}

/-! ### The product expansion in `x = exp (2πiτ / N)` -/

/-- In terms of `x`, `qⁿ w = ζ^β x^{N n + α}` for `q = exp (2πiτ)` and
`w = exp (2πi (ατ + β) / N)`. -/
private theorem exp_pow_mul_exp_eq [NeZero N] (α : ℕ) (β : ℤ) (n : ℕ) (τ : ℂ) :
    cexp (2 * π * I * τ) ^ n * cexp (2 * π * I * (((α / N : ℝ) : ℂ) * τ + ((β / N : ℝ) : ℂ))) =
      cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← zpow_natCast (𝕢 N τ), TauCeti.Periodic.qParam_zpow, ← Complex.exp_intCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- In terms of `x`, `qⁿ⁺¹ w⁻¹ = ζ^{-β} x^{N (n + 1) - α}` for `q = exp (2πiτ)`,
`w = exp (2πi (ατ + β) / N)` and `α < N`. -/
private theorem exp_pow_mul_exp_neg_eq [NeZero N] {α : ℕ} (hα : α < N) (β : ℤ) (n : ℕ)
    (τ : ℂ) :
    cexp (2 * π * I * τ) ^ (n + 1) *
        cexp (-(2 * π * I * (((α / N : ℝ) : ℂ) * τ + ((β / N : ℝ) : ℂ)))) =
      cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hαn : α ≤ N * (n + 1) := hα.le.trans (Nat.le_mul_of_pos_right N n.succ_pos)
  rw [← zpow_natCast (𝕢 N τ), TauCeti.Periodic.qParam_zpow, ← Complex.exp_intCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub hαn]
  congr 1
  push_cast
  field_simp
  ring

/-- **The product expansion of `g_{(α/N, β/N)}` in `x = exp (2πiτ / N)`**, for `0 ≤ α < N`:
the factor `1 - w` joins the first product as its term `n = 0`. -/
private theorem siegelFunction_div_eq_mul_tprod_mul_tprod [NeZero N] {α : ℕ} (hα : α < N)
    (β : ℤ) (τ : ℍ) :
    siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ =
      -cexp (π * I * bernoulliFun 2 (α / N) * τ) *
        cexp (π * I * (β / N : ℝ) * ((α / N : ℝ) - 1)) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))) := by
  have hmul := multipliable_one_sub_pow_mul (norm_exp_two_pi_I_lt_one τ)
    (cexp (2 * π * I * (((α / N : ℝ) : ℂ) * τ + ((β / N : ℝ) : ℂ))))
  simp_rw [exp_pow_mul_exp_eq α β] at hmul
  rw [siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos,
    tprod_eq_zero_mul' (f := fun n ↦ 1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α)) hmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp_rw [exp_pow_mul_exp_eq α β, exp_pow_mul_exp_neg_eq hα β,
    ← exp_pow_mul_exp_eq α β 0 τ, pow_zero, one_mul]
  ring

/-- The leading factor of `g_{(α/N, β/N)}`, raised to the power `12k` with `6k = tN`, is the
root of unity `ζ^{t β (α - N)}` times the integral power `x^{t α² - 6kα + kN}`. -/
private theorem leadingFactor_pow_eq [NeZero N] (α : ℕ) (β : ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) (τ : ℂ) :
    (-cexp (π * I * bernoulliFun 2 (α / N) * τ) *
        cexp (π * I * (β / N : ℝ) * ((α / N : ℝ) - 1))) ^ (12 * k) =
      cexp (2 * π * I / N) ^ (t * β * (α - N)) *
        𝕢 N τ ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hkt' : (6 * k : ℂ) = t * N := by exact_mod_cast hkt
  rw [neg_mul, Even.neg_pow ⟨6 * k, by ring⟩, Function.Periodic.qParam, ← Complex.exp_intCast_mul,
    ← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_natCast_mul, bernoulliFun_two]
  congr 1
  push_cast
  field_simp
  linear_combination 12 * (τ * α ^ 2 + β * (α - N)) * hkt'

/-- **`g_{(α/N, β/N)}^{12k}` as a product in `x = exp (2πiτ / N)`**, for `0 ≤ α < N` and
`6k = tN`. -/
private theorem siegelFunction_div_pow_eq [NeZero N] {α : ℕ} (hα : α < N) (β : ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) (τ : ℍ) :
    siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k) =
      cexp (2 * π * I / N) ^ (t * β * (α - N)) *
        (𝕢 N τ ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ β * 𝕢 N τ ^ (N * n + α))) *
            ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))) ^
              (12 * k)) := by
  rw [siegelFunction_div_eq_mul_tprod_mul_tprod hα, mul_pow, leadingFactor_pow_eq α β hkt,
    mul_assoc]

/-! ### Reducing the first coordinate modulo `N` -/

/-- With `g = gcd(6, N)`, `6 (N / g) = (6 / g) N`. -/
private theorem six_mul_div_gcd (N : ℕ) : 6 * (N / Nat.gcd 6 N) = 6 / Nat.gcd 6 N * N := by
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right 6 N), Nat.div_mul_right_comm (Nat.gcd_dvd_left 6 N)]

/-- If `6k = tN`, then `6k (x / N) = t x`. -/
private theorem six_mul_mul_div_eq {k t : ℕ} (hN : (N : ℝ) ≠ 0) (hkt : (6 * k : ℝ) = t * N)
    (x : ℝ) : 6 * k * (x / N) = t * x := by
  rw [hkt]
  field_simp

/-- Replacing `a₁` by its residue modulo `N` does not change `g_{a/N}^{12k}` when `6k` is a
multiple of `N`. -/
private theorem siegelFunction_div_pow_eq_emod [NeZero N] (a : Fin 2 → ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) (τ : ℍ) :
    siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * k) =
      siegelFunction ![(((a 0 % N).toNat : ℕ) / N : ℝ), (a 1 / N : ℝ)] τ ^ (12 * k) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hkt' : (6 * k : ℝ) = t * N := by exact_mod_cast hkt
  have hα : (((a 0 % N).toNat : ℕ) : ℝ) = ((a 0 % N : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne N))]
  have hr : (fun j ↦ (a j : ℝ) / N) =
      ![(((a 0 % N).toNat : ℕ) / N : ℝ), (a 1 / N : ℝ)] + fun i ↦ ((![a 0 / N, 0] i : ℤ) : ℝ) := by
    funext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero, hα]
      field_simp
      exact_mod_cast (Int.emod_add_mul_ediv (a 0) N).symm.trans (by ring)
    · simp
  rw [hr, siegelFunction_add_intCast_pow_twelve_mul _ _ k ?_ τ.im_pos]
  intro i
  fin_cases i
  · refine ⟨t * ((a 0 % N).toNat : ℕ), ?_⟩
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    push_cast
    exact six_mul_mul_div_eq hN hkt' _
  · refine ⟨t * a 1, ?_⟩
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    exact six_mul_mul_div_eq hN hkt' _

/-! ### The Laurent expansion at `∞` -/

/-- Every integral power of `ζ_N = exp (2πi / N)` is an `N`-th root of unity, so it lies in every
subring `S` of `ℂ` containing the `N`-th roots of unity. -/
private theorem exp_zpow_mem [NeZero N] {S : Subring ℂ} (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S)
    (m : ℤ) : cexp (2 * π * I / N) ^ m ∈ S :=
  hS _ (by rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one, one_zpow])

/-- A product `∏ (1 - ζ_N^m x^{e n})` with `n ≤ e n` has an analytic cusp function, and its
expansion in `x = exp (2πiτ / N)` has its coefficients in any subring `S` containing the `N`-th
roots of unity. -/
private theorem analyticAt_cuspFunction_tprod_and_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) (m : ℤ) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    AnalyticAt ℂ (cuspFunction N fun τ : ℍ ↦
        ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ m * 𝕢 N τ ^ e n)) 0 ∧
      (qExpansion N (fun τ : ℍ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I / N) ^ m * 𝕢 N τ ^ e n)) :
          LaurentSeries ℂ) ∈ TauCeti.LaurentSeries.coeffSubring S := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hc (_ : ℕ) : ‖cexp (2 * π * I / N) ^ m‖ ≤ 1 := by
    rw [norm_zpow, hζ.norm'_eq_one (NeZero.ne N), one_zpow]
  exact ⟨UpperHalfPlane.analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow hN hc he,
    TauCeti.LaurentSeries.coe_mem_coeffSubring.mpr <|
      UpperHalfPlane.qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem (K := S) hN
        (fun _ ↦ exp_zpow_mem hS m) hc he⟩

/-- For `0 ≤ α < N` and `6k = tN`, the function `g_{(α/N, β/N)}^{12k}` is meromorphic at `∞`
and its Laurent expansion in `x = exp (2πiτ / N)` has its coefficients in any subring `S`
containing the `N`-th roots of unity. -/
private theorem laurentQExpansion_siegelFunction_div_pow_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) {α : ℕ} (hα : α < N) (β : ℤ) {k t : ℕ}
    (hkt : 6 * k = t * N) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) 0 ∧
      UpperHalfPlane.laurentQExpansion N
          (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) ∈
        TauCeti.LaurentSeries.coeffSubring S := by
  set ζ := cexp (2 * π * I / N)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  -- the two products have analytic cusp functions with coefficients in `S`
  obtain ⟨hP₁, hP₁S⟩ := analyticAt_cuspFunction_tprod_and_mem (N := N) hS β (e := fun n ↦ N * n + α)
    fun n ↦ Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n (NeZero.pos N))
  obtain ⟨hP₂, hP₂S⟩ := analyticAt_cuspFunction_tprod_and_mem (N := N) hS (-β)
    (e := fun n ↦ N * (n + 1) - α) fun n ↦ by
      have h₁ : n ≤ N * n := Nat.le_mul_of_pos_left n (NeZero.pos N)
      have h₂ : N * (n + 1) = N * n + N := by ring
      omega
  set P₁ : ℍ → ℂ := fun τ ↦ ∏' n : ℕ, (1 - ζ ^ β * 𝕢 N τ ^ (N * n + α))
  set P₂ : ℍ → ℂ := fun τ ↦ ∏' n : ℕ, (1 - ζ ^ (-β) * 𝕢 N τ ^ (N * (n + 1) - α))
  have hφ := UpperHalfPlane.analyticAt_cuspFunction_qParam (N : ℝ)
  -- `g^{12k}` is a constant times a power of `x` times a power of `P₁ P₂`
  have hfun : (fun τ : ℍ ↦ siegelFunction ![(α / N : ℝ), (β / N : ℝ)] τ ^ (12 * k)) =
      (fun _ ↦ ζ ^ (t * β * (α - N))) *
        ((fun τ : ℍ ↦ 𝕢 N τ) ^ (t * α ^ 2 - 6 * k * α + k * N : ℤ) * (P₁ * P₂) ^ (12 * k)) := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    exact siegelFunction_div_pow_eq hα β hkt τ
  have hP := UpperHalfPlane.meromorphicAt_cuspFunction_mul hP₁.meromorphicAt hP₂.meromorphicAt
  have hφκ := UpperHalfPlane.meromorphicAt_cuspFunction_zpow hφ.meromorphicAt
    (t * α ^ 2 - 6 * k * α + k * N : ℤ)
  have hPk := UpperHalfPlane.meromorphicAt_cuspFunction_pow hP (12 * k)
  have hmer := UpperHalfPlane.meromorphicAt_cuspFunction_mul hφκ hPk
  have hC := UpperHalfPlane.meromorphicAt_cuspFunction_const (h := N) (ζ ^ (t * β * (α - N)))
  rw [hfun]
  refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_mul hC hmer, ?_⟩
  rw [UpperHalfPlane.laurentQExpansion_mul hC hmer, UpperHalfPlane.laurentQExpansion_mul hφκ hPk,
    UpperHalfPlane.laurentQExpansion_zpow hφ.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_pow hP,
    UpperHalfPlane.laurentQExpansion_mul hP₁.meromorphicAt hP₂.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_const,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hφ, UpperHalfPlane.qExpansion_qParam hN,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hP₁,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hP₂]
  -- every factor has its coefficients in `S`
  have hXS : ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^
      (t * α ^ 2 - 6 * k * α + k * N : ℤ) ∈ TauCeti.LaurentSeries.coeffSubring S := by
    rw [PowerSeries.coe_X, ← RatFunc.single_zpow,
      TauCeti.LaurentSeries.single_mem_coeffSubring]
    exact S.one_mem
  exact mul_mem (TauCeti.LaurentSeries.C_mem_coeffSubring.mpr (exp_zpow_mem hS _))
    (mul_mem hXS (pow_mem (mul_mem hP₁S hP₂S) _))

/-- For every `a ∈ ℤ²`, `g_{a/N}^{12N / gcd(6, N)}` is meromorphic at `∞` and its Laurent expansion
in `x = exp (2πiτ / N)` has its coefficients in any subring `S` containing the `N`-th roots of
unity. -/
private theorem laurentQExpansion_siegelFunction_pow_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) (a : Fin 2 → ℤ) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) 0 ∧
      UpperHalfPlane.laurentQExpansion N
          (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) ∈
        TauCeti.LaurentSeries.coeffSubring S := by
  have hα : (a 0 % N).toNat < N := by
    have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
    have := Int.emod_lt_of_pos (a 0) hN
    have := Int.emod_nonneg (a 0) hN.ne'
    omega
  rw [Nat.mul_div_assoc _ (Nat.gcd_dvd_right 6 N)]
  simp_rw [siegelFunction_div_pow_eq_emod a (six_mul_div_gcd N)]
  exact laurentQExpansion_siegelFunction_div_pow_mem hS hα (a 1) (six_mul_div_gcd N)

/-- **`g_{a/N}^{12N / gcd(6, N)}` is meromorphic at `∞`**: its cusp function in
`x = exp (2πiτ / N)` is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_siegelFunction_pow [NeZero N] (a : Fin 2 → ℤ) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) 0 :=
  (laurentQExpansion_siegelFunction_pow_mem (S := ⊤) (fun _ _ ↦ Subring.mem_top _) a).1

/-- **The Fourier coefficients of `g_{a/N}^{12N / gcd(6, N)}` lie in `ℤ[ζ_N]`** (Shin,
Remark 2.2): for every `a ∈ ℤ²`, the Laurent expansion at `∞` in `x = exp (2πiτ / N)` has its
coefficients in every subring `S` of `ℂ` containing the `N`-th roots of unity, such as `ℚ(ζ_N)`
or the ring of algebraic integers. -/
theorem laurentQExpansion_siegelFunction_pow_coeff_mem [NeZero N] {S : Subring ℂ}
    (hS : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ S) (a : Fin 2 → ℤ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion N fun τ : ℍ ↦
        siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)).coeff n ∈ S :=
  TauCeti.LaurentSeries.mem_coeffSubring.mp (laurentQExpansion_siegelFunction_pow_mem hS a).2 n

/-! ### Siegel modular units in `F_N` -/

/-- **Siegel modular units with exponents divisible by `12N / gcd(6, N)` have Fourier coefficients
in `ℚ(ζ_N)`.** If `12N / gcd(6, N)` divides every exponent `mᵢ`, then the Laurent expansion at `∞`
of `∏ g_{aᵢ/N}^{mᵢ}` has its coefficients in every subfield `K` of `ℂ` containing the `N`-th roots
of unity. When the Kubert–Lang conditions fail, the unit is `0` by definition. -/
theorem siegelMeromorphicFunction_mem_coeffSubfield [NeZero N] {K : Subfield ℂ}
    (hK : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ K) {ι : Type*} {s : Finset ι} {a : ι → Fin 2 → ℤ}
    {m : ι → ℤ} (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i) :
    siegelMeromorphicFunction N s a m ∈ coeffSubfield (cuspDatumInftyGamma N) K := by
  by_cases h : IsSiegelUnitData N s a m
  swap
  · rw [siegelMeromorphicFunction_of_not h]
    exact zero_mem _
  have hG (i : ι) := laurentQExpansion_siegelFunction_pow_mem (N := N) (S := K.toSubring) hK (a i)
  have hfun : (fun τ : ℍ ↦
      (siegelMeromorphicFunction N s a m).finitePart (ofQuotient (Quotient.mk _ τ))) =
        ∏ i ∈ s, (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^
          (12 * N / Nat.gcd 6 N)) ^ (m i / (12 * N / Nat.gcd 6 N : ℕ)) := by
    funext τ
    rw [finitePart_siegelMeromorphicFunction_ofQuotient_mk h, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Pi.pow_apply]
    rw [← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' (hm i hi)]
  refine (mem_coeffSubfield _).mpr fun n ↦ TauCeti.LaurentSeries.mem_coeffSubfield.mp ?_ n
  rw [laurentQExpansion_cuspDatumInftyGamma, hfun, UpperHalfPlane.laurentQExpansion_prod
    fun i _ ↦ UpperHalfPlane.meromorphicAt_cuspFunction_zpow (hG i).1 _]
  exact prod_mem fun i _ ↦ by
    rw [UpperHalfPlane.laurentQExpansion_zpow (hG i).1]
    exact zpow_mem (TauCeti.LaurentSeries.mem_coeffSubfield.mpr
      (TauCeti.LaurentSeries.mem_coeffSubring.mp (hG i).2)) _

/-- **Siegel modular units with exponents divisible by `12N / gcd(6, N)` lie in `F_N`.** If
`12N / gcd(6, N)` divides every exponent `mᵢ`, then `∏ g_{aᵢ/N}^{mᵢ}` is a modular function of
level `N` whose Fourier expansion at `∞` has its coefficients in `ℚ(ζ_N)`. In particular
`g_{a/N}^{12N / gcd(6, N)}` lies in `F_N` for every `a ∉ N ℤ²` (Shin, Remark 2.2). When the
Kubert–Lang conditions fail, the unit is `0` by definition, which also lies in `F_N`. -/
theorem siegelMeromorphicFunction_mem_modularFunctionField [NeZero N] {ι : Type*}
    {s : Finset ι} {a : ι → Fin 2 → ℤ} {m : ι → ℤ}
    (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i) :
    siegelMeromorphicFunction N s a m ∈ modularFunctionField N := by
  rw [modularFunctionField_def]
  exact siegelMeromorphicFunction_mem_coeffSubfield (fun _ hζ ↦ Subfield.subset_closure hζ) hm

end TauCeti.ModularForm
