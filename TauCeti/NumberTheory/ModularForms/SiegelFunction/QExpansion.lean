/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence
public import TauCeti.RingTheory.PowerSeries.QPochhammer
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.QPochhammer

/-!
# Laurent `q_N`-expansions and cusp orders of Siegel functions

For `0 < N` and `v ∈ (ℤ/Nℤ)²`, `g_{v/N}^{12 N}` expands in `q_N = e^{2π i τ / N}` as
`q_N^{m(v)} ψ(q_N)` with `m(v) = 6 N² B₂({v₀ / N}) = 6 r₀² - 6 N r₀ + N²` (`r₀ = (v 0).val`) and
a holomorphic factor `ψ` (a unit at `q_N = 0` when `v ≠ 0`, vanishing identically when `v = 0`).
Its Laurent coefficients lie in `ℤ[ζ_N]` (`ζ_N = e^{2π i / N}`) and transform under
`ζ_N ↦ ζ_N^d` via `(v₀, v₁) ↦ (v₀, d v₁)`. Consequently, every `Γ(N)`-invariant Kubert–Lang
product `∏ᵢ g_{aᵢ/N}^{mᵢ}` is meromorphic at every cusp `γ • ∞`, and for `0 < N` and
`aᵢ ∉ N ℤ²` (whenever `mᵢ ≠ 0`), any cusp-meromorphic product has `12 N` times its `q_N`-order at
`γ • ∞` equal to `∑ᵢ mᵢ · 6 N² B₂({(aᵢ γ)₀ / N})`.

## Main definitions and results

* `TauCeti.ModularForm.siegelPowerCuspExponent`, `siegelPowerCuspExponent_eq_mul_bernoulliFun`:
  `6 r₀² - 6 N r₀ + N² = 6 N² B₂((v 0).val / N)` (for `0 < N`), the `q_N`-order of
  `g_{v/N}^{12 N}` at `i∞` when `v ≠ 0`.
* `TauCeti.ModularForm.siegelPowerLaurentSeries`, `siegelPowerLaurentSeries_def`,
  `siegelPowerLaurentSeries_zero`, `coeff_siegelPowerLaurentSeries_eq_zero_of_lt`,
  `coeff_siegelPowerLaurentSeries_siegelPowerCuspExponent`, `orderTop_siegelPowerLaurentSeries`,
  `leadingCoeff_siegelPowerLaurentSeries`, `mapRingHom_aeval_exp_pow_siegelPowerLaurentSeries`,
  `mapRingHom_aeval_exp_siegelPowerLaurentSeries`,
  `laurentQExpansion_siegelFunction_div_pow_twelve_mul_coeff_mem_adjoin`,
  `laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent`,
  `laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_eq_zero_of_lt`,
  `laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent_ne_zero`,
  `leadingCoeff_laurentQExpansion_siegelFunction_zmod_pow_twelve_mul`: universal
  `HahnSeries ℤ ℤ[X]` lift (for `0 < N`), its zero case, defining product formula, order and
  leading coefficient, diagonal `ζ_N ↦ ζ_N^d` action, `ℤ[ζ_N]`-integrality, vanishing below and
  nonvanishing at the cusp exponent, and leading coefficient (nonzero iff `v ≠ 0`, `0` at `v = 0`).
* `TauCeti.ModularForm.meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul`,
  `meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul_smul`,
  `meromorphicAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul`,
  `meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul`,
  `meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul_smul`,
  `meromorphicOrderAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul`,
  `meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul_of_Gamma_invariant`,
  `meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul`,
  `natCast_twelve_mul_mul_meromorphicOrderAt_cuspFunction_prod_siegelFunction_div_zpow_smul`,
  `meromorphicOrderAt_cuspFunction_prod_siegelFunction_div_zpow_smul`: cusp
  meromorphy (from `Γ(N)`-invariance or the Kubert–Lang congruences) and exact `q_N`-orders at
  `i∞` and `γ • ∞` (for `0 < N` and nonzero division parameters).

## References

* D. S. Kubert, S. Lang, *Modular Units*, GTM 244, Chapter 2, §§1–2, and Chapter 3, §5.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public noncomputable section

open Complex Filter Topology
open UpperHalfPlane hiding I
open TauCeti.UpperHalfPlane
open scoped Real Matrix MatrixGroups Manifold Polynomial

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

/-! ### Cusp exponent and `q_N`-factorization of `g_{v/N}^{12 N}` -/

/-- **The cusp-order exponent of a level-`N` Siegel `(12 N)`-th power**:
`6 r₀² - 6 N r₀ + N²` where `r₀ = (v 0).val`. For `0 < N`, this equals
`6 N² B₂((v 0).val / N)` (`siegelPowerCuspExponent_eq_mul_bernoulliFun`), and when `v ≠ 0` it is the
`q_N`-order of `g_{v/N}^{12 N}` at `i∞`. -/
def siegelPowerCuspExponent (N : ℕ) (v : Fin 2 → ZMod N) : ℤ :=
  6 * ((v 0).val : ℤ) ^ 2 - 6 * (N : ℤ) * (v 0).val + (N : ℤ) ^ 2

/-- Defining formula for `siegelPowerCuspExponent`. -/
theorem siegelPowerCuspExponent_def (N : ℕ) (v : Fin 2 → ZMod N) :
    siegelPowerCuspExponent N v =
      6 * ((v 0).val : ℤ) ^ 2 - 6 * (N : ℤ) * (v 0).val + (N : ℤ) ^ 2 :=
  (rfl)

/-- `siegelPowerCuspExponent N v` depends only on the first coordinate `v 0`. -/
theorem siegelPowerCuspExponent_congr {N : ℕ} {v w : Fin 2 → ZMod N} (h : v 0 = w 0) :
    siegelPowerCuspExponent N v = siegelPowerCuspExponent N w := by
  simp only [siegelPowerCuspExponent, h]

/-- If `v 0 = 0`, then `siegelPowerCuspExponent N v = N ^ 2`. -/
theorem siegelPowerCuspExponent_of_apply_zero_eq_zero {N : ℕ} {v : Fin 2 → ZMod N}
    (hv : v 0 = 0) :
    siegelPowerCuspExponent N v = (N : ℤ) ^ 2 := by
  simp [siegelPowerCuspExponent, hv]

/-- At `v = 0`, `siegelPowerCuspExponent N 0 = N ^ 2`. -/
@[simp]
theorem siegelPowerCuspExponent_zero (N : ℕ) : siegelPowerCuspExponent N 0 = (N : ℤ) ^ 2 :=
  siegelPowerCuspExponent_of_apply_zero_eq_zero rfl

/-- At `v = ![0, y]`, `siegelPowerCuspExponent N ![0, y] = N ^ 2`. -/
@[simp]
theorem siegelPowerCuspExponent_cons_zero (N : ℕ) (y : ZMod N) :
    siegelPowerCuspExponent N ![0, y] = (N : ℤ) ^ 2 :=
  siegelPowerCuspExponent_of_apply_zero_eq_zero (Matrix.cons_val_zero _ _)

/-- `siegelPowerCuspExponent` is invariant under negation of the division vector. -/
@[simp]
theorem siegelPowerCuspExponent_neg {N : ℕ} (v : Fin 2 → ZMod N) :
    siegelPowerCuspExponent N (-v) = siegelPowerCuspExponent N v := by
  rcases eq_or_ne N 0 with rfl | hN; · simp [siegelPowerCuspExponent, ZMod.val_neg']
  have : NeZero N := ⟨hN⟩
  rcases eq_or_ne (v 0) 0 with hv0 | hv0; · simp [siegelPowerCuspExponent, hv0]
  have : NeZero (v 0) := ⟨hv0⟩
  simp only [siegelPowerCuspExponent, Pi.neg_apply, ZMod.val_neg_of_ne_zero (v 0),
    Nat.cast_sub (v 0).val_lt.le]
  ring

/-- For `[NeZero N]`, `siegelPowerCuspExponent N (a mod N)` equals `6 N² B₂({a₀ / N})`, where
`{x} = Int.fract x` is the fractional part and `B₂` is the second Bernoulli polynomial. -/
theorem siegelPowerCuspExponent_eq_mul_bernoulliFun {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) :
    (siegelPowerCuspExponent N (fun i ↦ (a i : ZMod N)) : ℝ) =
      6 * (N : ℝ) ^ 2 * bernoulliFun 2 (Int.fract ((a 0 : ℝ) / N)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [siegelPowerCuspExponent, Int.fract_div_intCast_eq_div_intCast_mod, bernoulliFun_two]
  push_cast
  rw [← Int.cast_natCast (a 0 : ZMod N).val, ZMod.val_intCast]
  field_simp

/-- The holomorphic factor `ψ_{N, v}(τ)` in `g_{v/N}(τ)^{12N} = q_N^{m(v)} ψ_{N, v}(τ)`,
packaged in `analyticAtCuspSubring N`. For `0 < N`, it is a unit at `q_N = 0` when `v ≠ 0` and
vanishes identically when `v = 0`. -/
private def siegelAnalyticFactor (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N) :
    analyticAtCuspSubring N :=
  let hN : 0 < N := NeZero.pos N
  let hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ω := cexp (2 * π * I / N) ^ (v 1).val
  ⟨fun _ : ℍ ↦ ω ^ (6 * (v 0).val),
    mem_analyticAtCuspSubring.mpr (analyticAt_cuspFunction_const N _)⟩ *
    ⟨fun τ : ℍ ↦ 1 - ω * 𝕢 N τ ^ (v 0).val,
      mem_analyticAtCuspSubring.mpr (analyticAt_cuspFunction_one_sub_mul_qParam_pow N _ ω)⟩ ^
        (12 * N) *
    ⟨fun τ : ℍ ↦ shiftedQPochhammerFun N (N + (v 0).val) ω (𝕢 N τ),
      mem_analyticAtCuspSubring.mpr
        (analyticAt_cuspFunction_shiftedQPochhammerFun hNR hN _ ω)⟩ ^ (12 * N) *
    ⟨fun τ : ℍ ↦ shiftedQPochhammerFun N (N - (v 0).val) (ω ^ (N - 1)) (𝕢 N τ),
      mem_analyticAtCuspSubring.mpr
        (analyticAt_cuspFunction_shiftedQPochhammerFun hNR hN _ (ω ^ (N - 1)))⟩ ^ (12 * N)

/-- Exact factorization
`g_{v/N}(τ)^{12 N} = q_N^{siegelPowerCuspExponent N v} * (siegelAnalyticFactor N v : ℍ → ℂ) τ`. -/
private theorem siegelFunction_zmod_pow_twelve_mul_eq {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N)
    (τ : ℍ) :
    siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N) =
      𝕢 N τ ^ siegelPowerCuspExponent N v * (siegelAnalyticFactor N v : ℍ → ℂ) τ := by
  have hN : 0 < N := NeZero.pos N
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let ω := cexp (2 * π * I / N) ^ (v 1).val
  have hωN : ω ^ N = 1 := by
    rw [← pow_mul, mul_comm (v 1).val N, pow_mul,
      (Complex.isPrimitiveRoot_exp N hN.ne').pow_eq_one, one_pow]
  have hω_inv : ω⁻¹ = ω ^ (N - 1) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hN, hωN])
  have hq1 : cexp (2 * π * I * (τ : ℂ)) = 𝕢 N τ ^ N := by
    simpa [Function.Periodic.qParam] using
      (TauCeti.Periodic.qParam_nat_mul_pow (h := 1) hN.ne' (τ : ℂ)).symm
  have hw : cexp (2 * π * I * ((((v 0).val : ℝ) / N : ℝ) * (τ : ℂ) +
      (((v 1).val : ℝ) / N : ℝ))) = ω * 𝕢 N τ ^ (v 0).val := by
    simp only [ω, Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hB : cexp (π * I * bernoulliFun 2 (((v 0).val : ℝ) / N) * (τ : ℂ)) ^ (12 * N) =
      𝕢 N τ ^ siegelPowerCuspExponent N v := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_intCast_mul,
      bernoulliFun_two, siegelPowerCuspExponent]; congr 1; push_cast; field_simp; ring
  have hph : cexp (π * I * ((((v 1).val : ℝ) / N : ℝ) : ℂ) *
      ((((v 0).val : ℝ) / N : ℝ) - 1)) ^ (12 * N) = ω ^ (6 * (v 0).val) := by
    have hexp : ((12 * N : ℕ) : ℂ) * (π * I * ((((v 1).val : ℝ) / N : ℝ) : ℂ) *
        ((((v 0).val : ℝ) / N : ℝ) - 1)) =
        ((6 * (v 0).val * (v 1).val : ℕ) : ℂ) * (2 * π * I / N) +
          (-(6 * ((v 1).val : ℤ)) : ℤ) * (2 * π * I) := by push_cast; field_simp; ring
    rw [← Complex.exp_natCast_mul, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one, Complex.exp_natCast_mul]
    simp only [ω, ← pow_mul, mul_comm (6 * (v 0).val) (v 1).val, mul_assoc]
  rw [siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos, Complex.exp_neg, hq1, hw,
    tprod_one_sub_pow_succ_mul_eq_shiftedQPochhammerFun,
    tprod_one_sub_pow_succ_mul_inv_eq_shiftedQPochhammerFun (v 0).val_lt.le ω
      (Function.Periodic.qParam_ne_zero _), hω_inv]
  simp only [neg_mul, neg_pow, Even.neg_one_pow (⟨6 * N, by ring⟩ : Even (12 * N)), one_mul,
    mul_pow, hB, hph, siegelAnalyticFactor, Subring.coe_mul, Subring.coe_pow, Pi.mul_apply,
    Pi.pow_apply, ω]; ring

/-- Function-level factorization
`g_{v/N}^{12 N} = q_N^{siegelPowerCuspExponent N v} * (siegelAnalyticFactor N v : ℍ → ℂ)`. -/
private theorem siegelFunction_zmod_pow_twelve_mul_eq_fun {N : ℕ} [NeZero N]
    (v : Fin 2 → ZMod N) :
    (fun τ : ℍ ↦ siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N)) =
      fun τ : ℍ ↦
        𝕢 N τ ^ siegelPowerCuspExponent N v * (siegelAnalyticFactor N v : ℍ → ℂ) τ :=
  funext (siegelFunction_zmod_pow_twelve_mul_eq v)

/-! ### Universal polynomial Laurent series and diagonal cyclotomic action -/

/-- Universal power series over `ℤ[X]` whose evaluation at `X = e^{2π i / N}` (for `[NeZero N]`)
is the `q_N`-expansion of `siegelAnalyticFactor N v`. -/
private def siegelPowerSeriesFactor (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N) :
    PowerSeries ℤ[X] :=
  PowerSeries.C (Polynomial.X ^ (6 * (v 0).val * (v 1).val)) *
    (1 - PowerSeries.C (Polynomial.X ^ (v 1).val) * PowerSeries.X ^ (v 0).val) ^ (12 * N) *
    shiftedQPochhammerSeries N (N + (v 0).val) (Polynomial.X ^ (v 1).val) ^ (12 * N) *
    shiftedQPochhammerSeries N (N - (v 0).val) (Polynomial.X ^ ((N - 1) * (v 1).val)) ^ (12 * N)

/-- **Universal polynomial Laurent series of `g_{v/N}^{12N}`**: a formal Laurent series in
`HahnSeries ℤ ℤ[X]` (for `[NeZero N]`) whose coefficientwise evaluation at `X = e^{2π i / N}` equals
the Laurent `q_N`-expansion of `g_{v/N}^{12 N}`. -/
def siegelPowerLaurentSeries (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N) : HahnSeries ℤ ℤ[X] :=
  HahnSeries.single (siegelPowerCuspExponent N v) 1 *
    HahnSeries.ofPowerSeries ℤ ℤ[X] (siegelPowerSeriesFactor N v)

/-- Defining product formula for `siegelPowerLaurentSeries` in terms of
`shiftedQPochhammerSeries`. -/
theorem siegelPowerLaurentSeries_def (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N) :
    siegelPowerLaurentSeries N v =
      HahnSeries.single (siegelPowerCuspExponent N v) 1 *
        HahnSeries.ofPowerSeries ℤ ℤ[X]
          (PowerSeries.C (Polynomial.X ^ (6 * (v 0).val * (v 1).val)) *
            (1 - PowerSeries.C (Polynomial.X ^ (v 1).val) * PowerSeries.X ^ (v 0).val) ^ (12 * N) *
            shiftedQPochhammerSeries N (N + (v 0).val) (Polynomial.X ^ (v 1).val) ^ (12 * N) *
            shiftedQPochhammerSeries N (N - (v 0).val)
              (Polynomial.X ^ ((N - 1) * (v 1).val)) ^ (12 * N)) :=
  (rfl)

/-- Coefficients of `siegelPowerLaurentSeries N v` vanish strictly below
`siegelPowerCuspExponent N v`. -/
theorem coeff_siegelPowerLaurentSeries_eq_zero_of_lt (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N)
    {n : ℤ} (hn : n < siegelPowerCuspExponent N v) :
    (siegelPowerLaurentSeries N v).coeff n = 0 := by
  rw [siegelPowerLaurentSeries, HahnSeries.coeff_single_mul, one_mul,
    HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  simp only [Nat.castOrderEmbedding_apply] at hm
  omega

/-- For `0 < N`, the universal Laurent series at `v = 0` vanishes identically. -/
@[simp]
theorem siegelPowerLaurentSeries_zero (N : ℕ) [NeZero N] :
    siegelPowerLaurentSeries N 0 = 0 := by
  have hN : 0 < N := NeZero.pos N
  have h12N : 12 * N ≠ 0 := by positivity
  simp [siegelPowerLaurentSeries, siegelPowerSeriesFactor, h12N]

private theorem constantCoeff_siegelPowerSeriesFactor {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) :
    (siegelPowerSeriesFactor N v).constantCoeff =
      Polynomial.X ^ (6 * (v 0).val * (v 1).val) *
        (if v 0 = 0 then (1 - Polynomial.X ^ (v 1).val) ^ (12 * N) else 1) := by
  have hr₀ : (v 0).val < N := (v 0).val_lt
  simp only [siegelPowerSeriesFactor, map_mul, map_pow, map_sub, map_one,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    constantCoeff_shiftedQPochhammerSeries_of_pos_shift (by omega : 0 < N + (v 0).val),
    constantCoeff_shiftedQPochhammerSeries_of_pos_shift (by omega : 0 < N - (v 0).val),
    one_pow, mul_one]
  by_cases hv0 : v 0 = 0
  · simp [hv0]
  · simp [hv0, zero_pow (mt (ZMod.val_eq_zero _).mp hv0)]

/-- For `0 < N`, the coefficient of `siegelPowerLaurentSeries N v` at
`siegelPowerCuspExponent N v`. -/
theorem coeff_siegelPowerLaurentSeries_siegelPowerCuspExponent {N : ℕ} [NeZero N]
    (v : Fin 2 → ZMod N) :
    (siegelPowerLaurentSeries N v).coeff (siegelPowerCuspExponent N v) =
      Polynomial.X ^ (6 * (v 0).val * (v 1).val) *
        (if v 0 = 0 then (1 - Polynomial.X ^ (v 1).val) ^ (12 * N) else 1) := by
  have h0 : (HahnSeries.ofPowerSeries ℤ ℤ[X] (siegelPowerSeriesFactor N v)).coeff 0 =
      (siegelPowerSeriesFactor N v).constantCoeff := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (siegelPowerSeriesFactor N v) 0
  rw [siegelPowerLaurentSeries, HahnSeries.coeff_single_mul, one_mul, sub_self, h0,
    constantCoeff_siegelPowerSeriesFactor]

private theorem siegelPowerLeadingCoeff_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) {x : R} (hx : x ≠ 0)
    (hx_pow : ∀ k < N, x ^ k = 1 → k = 0) :
    x ^ (6 * (v 0).val * (v 1).val) *
      (if v 0 = 0 then (1 - x ^ (v 1).val) ^ (12 * N) else 1) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ hx) ?_
  split_ifs with hv0
  · refine pow_ne_zero _ (sub_ne_zero.mpr fun h1 ↦ hv ?_)
    have hv1 : v 1 = 0 := (ZMod.val_eq_zero _).mp (hx_pow _ (v 1).val_lt h1.symm)
    exact funext (Fin.forall_fin_two.mpr ⟨hv0, hv1⟩)
  · exact one_ne_zero

/-- For `0 < N` and `v ≠ 0`, `siegelPowerLaurentSeries N v` has order
`siegelPowerCuspExponent N v`. -/
theorem orderTop_siegelPowerLaurentSeries {N : ℕ} [NeZero N] {v : Fin 2 → ZMod N}
    (hv : v ≠ 0) :
    (siegelPowerLaurentSeries N v).orderTop = siegelPowerCuspExponent N v := by
  refine HahnSeries.orderTop_eq_of_le ((HahnSeries.mem_support _ _).mpr ?_) fun g hg ↦
    not_lt.mp fun hlt ↦ (HahnSeries.mem_support _ _).mp hg
      (coeff_siegelPowerLaurentSeries_eq_zero_of_lt N v hlt)
  rw [coeff_siegelPowerLaurentSeries_siegelPowerCuspExponent]
  exact siegelPowerLeadingCoeff_ne_zero hv Polynomial.X_ne_zero
    fun _ _ h1 ↦ by simpa using congrArg Polynomial.natDegree h1

/-- For `0 < N` and every `v : Fin 2 → ZMod N` (including `v = 0`), the leading coefficient of
`siegelPowerLaurentSeries N v`. At `v = 0`, both sides equal `0`. -/
theorem leadingCoeff_siegelPowerLaurentSeries {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) :
    (siegelPowerLaurentSeries N v).leadingCoeff =
      Polynomial.X ^ (6 * (v 0).val * (v 1).val) *
        (if v 0 = 0 then (1 - Polynomial.X ^ (v 1).val) ^ (12 * N) else 1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h12N : 12 * N ≠ 0 := by have := NeZero.pos N; positivity
    simp [h12N]
  · have hord := orderTop_siegelPowerLaurentSeries hv
    rw [← HahnSeries.coeff_untop_eq_leadingCoeff (by rw [hord]; exact WithTop.coe_ne_top),
      (WithTop.untop_eq_iff _).mpr hord, coeff_siegelPowerLaurentSeries_siegelPowerCuspExponent]

private theorem map_aeval_siegelPowerSeriesFactor {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) (z : ℂ) :
    (siegelPowerSeriesFactor N v).map (Polynomial.aeval z).toRingHom =
      PowerSeries.C ((z ^ (v 1).val) ^ (6 * (v 0).val)) *
        (1 - PowerSeries.C (z ^ (v 1).val) * PowerSeries.X ^ (v 0).val) ^ (12 * N) *
        shiftedQPochhammerSeries N (N + (v 0).val) (z ^ (v 1).val) ^ (12 * N) *
        shiftedQPochhammerSeries N (N - (v 0).val) ((z ^ (v 1).val) ^ (N - 1)) ^ (12 * N) := by
  simp only [siegelPowerSeriesFactor, map_mul, map_pow, map_sub, map_one, PowerSeries.map_C,
    PowerSeries.map_X, map_shiftedQPochhammerSeries, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.aeval_X]
  simp only [← map_pow, ← pow_mul, mul_comm (v 1).val]

private theorem qExpansion_siegelAnalyticFactor {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) :
    qExpansion N (siegelAnalyticFactor N v : ℍ → ℂ) =
      (siegelPowerSeriesFactor N v).map (Polynomial.aeval (cexp (2 * π * I / N))).toRingHom := by
  have hN : 0 < N := NeZero.pos N
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← qExpansionRingHom_apply N (siegelAnalyticFactor N v)]
  simp only [siegelAnalyticFactor, map_mul, map_pow, qExpansionRingHom_apply, qExpansion_const,
    qExpansion_one_sub_mul_qParam_pow hNR, qExpansion_shiftedQPochhammerFun hNR,
    map_aeval_siegelPowerSeriesFactor]

/-- **Diagonal cyclotomic action on the Laurent `q_N`-expansion of `g_{v/N}^{12N}`.**
For `0 < N`, evaluating `siegelPowerLaurentSeries N v` at `X = e^{2π i / N}^d` yields the Laurent
`q_N`-expansion of `g_{(v₀, d v₁)/N}^{12 N}`. -/
theorem mapRingHom_aeval_exp_pow_siegelPowerLaurentSeries {N : ℕ} [NeZero N]
    (v : Fin 2 → ZMod N) (d : ℕ) :
    HahnSeries.mapRingHom (Polynomial.aeval (cexp (2 * π * I / N) ^ d)).toRingHom
        (siegelPowerLaurentSeries N v) =
      laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((![v 0, (d : ZMod N) * v 1] i).val : ℝ) / N) τ ^ (12 * N)) := by
  set v' : Fin 2 → ZMod N := ![v 0, (d : ZMod N) * v 1]
  have hN : 0 < N := NeZero.pos N
  set ζ := cexp (2 * π * I / N)
  have hpow : (ζ ^ d) ^ (v 1).val = ζ ^ (v' 1).val := by
    have hv1 : (v' 1).val = (d * (v 1).val) % N := by simp [v', ZMod.val_mul]
    rw [← pow_mul, hv1, ← pow_eq_pow_mod _ (Complex.isPrimitiveRoot_exp N hN.ne').pow_eq_one]
  have hv0 : v' 0 = v 0 := Matrix.cons_val_zero _ _
  have hunit : (siegelPowerSeriesFactor N v).map (Polynomial.aeval (ζ ^ d)).toRingHom =
      (siegelPowerSeriesFactor N v').map (Polynomial.aeval ζ).toRingHom := by
    rw [map_aeval_siegelPowerSeriesFactor, map_aeval_siegelPowerSeriesFactor, hpow, hv0]
  rw [siegelFunction_zmod_pow_twelve_mul_eq_fun v',
    laurentQExpansion_qParam_zpow_mul (Nat.cast_pos.mpr hN)
      (siegelPowerCuspExponent N v')
      (mem_analyticAtCuspSubring.mp (siegelAnalyticFactor N v').property).meromorphicAt,
    laurentQExpansion_of_analyticAt
      (mem_analyticAtCuspSubring.mp (siegelAnalyticFactor N v').property),
    qExpansion_siegelAnalyticFactor v', ← hunit, ← siegelPowerCuspExponent_congr hv0.symm,
    siegelPowerLaurentSeries, map_mul, HahnSeries.mapRingHom_single, map_one,
    HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]

/-- For `0 < N`, evaluating `siegelPowerLaurentSeries N v` at `ζ_N = e^{2π i / N}` gives the
Laurent `q_N`-expansion of `g_{v/N}^{12 N}`. -/
theorem mapRingHom_aeval_exp_siegelPowerLaurentSeries {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) :
    HahnSeries.mapRingHom (Polynomial.aeval (cexp (2 * π * I / N))).toRingHom
        (siegelPowerLaurentSeries N v) =
      laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N)) := by
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  simpa [hv] using mapRingHom_aeval_exp_pow_siegelPowerLaurentSeries v 1

/-- **Every Laurent `q_N`-coefficient of `g_{a/N}^{12 N}` lies in `ℤ[ζ_N]`**, where
`ζ_N = e^{2π i / N}`. For `0 < N`, these are the coefficients of the `q_N`-expansion at `i∞`;
at `N = 0`, division by zero makes the function identically `1`. -/
theorem laurentQExpansion_siegelFunction_div_pow_twelve_mul_coeff_mem_adjoin {N : ℕ}
    (a : Fin 2 → ℤ) (n : ℤ) :
    (laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N))).coeff n ∈
      Algebra.adjoin ℤ {cexp (2 * π * I / N)} := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hconst : (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / (0 : ℕ)) τ ^ (12 * 0)) =
        1 := funext fun _ ↦ by simp
    rw [hconst, laurentQExpansion_one]
    by_cases hn : n = 0 <;> simp [hn, one_mem, zero_mem]
  have : NeZero N := ⟨hN⟩
  set v : Fin 2 → ZMod N := fun i ↦ (a i : ZMod N)
  have hfun : (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N)) =
      fun τ : ℍ ↦ siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N) :=
    funext fun τ ↦
      siegelFunction_div_pow_twelve_mul_eq_siegelFunction_zmod_pow_twelve_mul
        (dvd_mul_left N 6) a τ.im_pos
  rw [hfun, ← mapRingHom_aeval_exp_siegelPowerLaurentSeries v, HahnSeries.coeff_mapRingHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨(siegelPowerLaurentSeries N v).coeff n, rfl⟩

/-! ### Cusp meromorphy, cusp orders, and leading coefficients -/

/-- **The Laurent `q_N`-coefficient of `g_{v/N}^{12 N}` at `q_N^{siegelPowerCuspExponent N v}`.**
For `0 < N` and `v ≠ 0`, this is the nonzero leading Laurent `q_N`-coefficient of `g_{v/N}^{12 N}`;
when `v = 0`, it equals `0` (since `g_0 = 0` has the zero Laurent series). -/
theorem laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent
    {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) :
    (laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))).coeff
          (siegelPowerCuspExponent N v) =
      cexp (2 * π * I / N) ^ (6 * (v 0).val * (v 1).val) *
        (if v 0 = 0 then (1 - cexp (2 * π * I / N) ^ (v 1).val) ^ (12 * N) else 1) := by
  rw [← mapRingHom_aeval_exp_siegelPowerLaurentSeries v, HahnSeries.coeff_mapRingHom,
    coeff_siegelPowerLaurentSeries_siegelPowerCuspExponent]
  simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  split_ifs <;> simp

/-- For `0 < N`, the Laurent `q_N`-coefficients of `g_{v/N}^{12 N}` vanish strictly below
`siegelPowerCuspExponent N v`. -/
theorem laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_eq_zero_of_lt
    {N : ℕ} [NeZero N] (v : Fin 2 → ZMod N) {n : ℤ}
    (hn : n < siegelPowerCuspExponent N v) :
    (laurentQExpansion N (fun τ : ℍ ↦
      siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))).coeff n = 0 := by
  rw [← mapRingHom_aeval_exp_siegelPowerLaurentSeries v, HahnSeries.coeff_mapRingHom,
    coeff_siegelPowerLaurentSeries_eq_zero_of_lt N v hn, map_zero]

/-- For `0 < N` and `v ≠ 0`, the Laurent `q_N`-coefficient of `g_{v/N}^{12 N}` at
`siegelPowerCuspExponent N v` is nonzero. -/
theorem
    laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent_ne_zero
    {N : ℕ} [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    (laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))).coeff
          (siegelPowerCuspExponent N v) ≠ 0 := by
  rw [laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent]
  exact siegelPowerLeadingCoeff_ne_zero hv (Complex.exp_ne_zero _) fun _ hk h1 ↦
    Nat.eq_zero_of_dvd_of_lt ((Complex.isPrimitiveRoot_exp N (NeZero.ne N)).dvd_of_pow_eq_one _ h1)
      hk

/-- **Cusp meromorphy of `g_{v/N}^{12 N}` at `q_N = 0`.** For `0 < N`, this is meromorphy at `i∞`
in the cusp coordinate `q_N`; at `N = 0`, the exponent `12 * 0` makes the function identically
`1`. -/
theorem meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul (N : ℕ)
    (v : Fin 2 → ZMod N) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N)) 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [mul_zero, pow_zero]; exact meromorphicAt_cuspFunction_const 1
  have : NeZero N := ⟨hN⟩
  rw [siegelFunction_zmod_pow_twelve_mul_eq_fun v]
  exact meromorphicAt_cuspFunction_qParam_zpow_mul _
    (mem_analyticAtCuspSubring.mp (siegelAnalyticFactor N v).property).meromorphicAt

/-- **Cusp meromorphy of `g_{v/N}(γ • τ)^{12 N}` at `q_N = 0`.** For `0 < N`, this is
meromorphy at every cusp `γ • ∞` in the cusp coordinate `q_N`; at `N = 0`, the exponent `12 * 0`
makes the function identically `1`. -/
theorem meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul_smul (N : ℕ)
    (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      siegelFunction (fun i ↦ ((v i).val : ℝ) / N) ↑(γ • τ) ^ (12 * N)) 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [mul_zero, pow_zero]; exact meromorphicAt_cuspFunction_const 1
  have : NeZero N := ⟨hN⟩
  simp_rw [siegelFunction_zmod_pow_twelve_mul_smul (dvd_mul_left N 6) v γ]
  exact meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul N _

/-- **Cusp order of `g_{v/N}^{12 N}` at `i∞`.** For `0 < N` and `v ≠ 0`, the `q_N`-order of
`τ ↦ g_{v/N}(τ)^{12 N}` at `i∞` is `siegelPowerCuspExponent N v`. -/
theorem meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul {N : ℕ} [NeZero N]
    {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    meromorphicOrderAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N)) 0 =
      siegelPowerCuspExponent N v := by
  rw [← orderTop_laurentQExpansion
    (meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul N v)]
  exact HahnSeries.orderTop_eq_of_le
    ((HahnSeries.mem_support _ _).mpr
      (laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent_ne_zero
        hv))
    fun g hg ↦ not_lt.mp fun hlt ↦ (HahnSeries.mem_support _ _).mp hg
      (laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_eq_zero_of_lt v hlt)

/-- **The leading Laurent `q_N`-coefficient of `g_{v/N}^{12 N}`** for `0 < N` and every
`v : Fin 2 → ZMod N` (including `v = 0`, where both sides equal `0`). -/
theorem leadingCoeff_laurentQExpansion_siegelFunction_zmod_pow_twelve_mul {N : ℕ} [NeZero N]
    (v : Fin 2 → ZMod N) :
    (laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))).leadingCoeff =
      cexp (2 * π * I / N) ^ (6 * (v 0).val * (v 1).val) *
        (if v 0 = 0 then (1 - cexp (2 * π * I / N) ^ (v 1).val) ^ (12 * N) else 1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h12N : 12 * N ≠ 0 := by have := NeZero.pos N; positivity
    have h0 : (fun τ : ℍ ↦
        siegelFunction (fun i ↦ (((0 : Fin 2 → ZMod N) i).val : ℝ) / N) τ ^ (12 * N)) = 0 :=
      funext fun τ ↦ by
        have h' : siegelFunction (fun i ↦ (((0 : Fin 2 → ZMod N) i).val : ℝ) / N) τ = 0 := by
          simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_div, ← Pi.zero_def,
            siegelFunction_zero]
        rw [Pi.zero_apply, h', zero_pow h12N]
    rw [h0, laurentQExpansion_zero, HahnSeries.leadingCoeff_zero]
    simp [h12N]
  · have hord : (laurentQExpansion N (fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))).orderTop =
        siegelPowerCuspExponent N v :=
      (orderTop_laurentQExpansion
        (meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul N v)).trans
        (meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul hv)
    rw [← HahnSeries.coeff_untop_eq_leadingCoeff (by rw [hord]; exact WithTop.coe_ne_top),
      (WithTop.untop_eq_iff _).mpr hord,
      laurentQExpansion_siegelFunction_zmod_pow_twelve_mul_coeff_siegelPowerCuspExponent]

/-- **Cusp order of `g_{v/N}^{12 N}` at `γ • ∞`.** For `0 < N` and `v ≠ 0`, the `q_N`-order of
`τ ↦ g_{v/N}(γ • τ)^{12 N}` at `i∞` is `siegelPowerCuspExponent N` evaluated at
`v ᵥ* (γ mod N)`. -/
theorem meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul_smul {N : ℕ} [NeZero N]
    {v : Fin 2 → ZMod N} (hv : v ≠ 0) (γ : SL(2, ℤ)) :
    meromorphicOrderAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) ↑(γ • τ) ^ (12 * N)) 0 =
      siegelPowerCuspExponent N
        (v ᵥ* (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  let e := Matrix.SpecialLinearGroup.toLin'
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ).transpose
  have hev : v ᵥ* (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
      Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 0 := by
    simpa [e] using e.injective.ne hv
  simp_rw [siegelFunction_zmod_pow_twelve_mul_smul (dvd_mul_left N 6) v γ]
  exact meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul hev

/-- **Cusp meromorphy of `g_{a/N}(γ • τ)^{12 N}` at `q_N = 0`.** For `0 < N`, this is
meromorphy at every cusp `γ • ∞` in the cusp coordinate `q_N`; at `N = 0`, the exponent `12 * 0`
makes the function identically `1`. -/
theorem meromorphicAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul (N : ℕ)
    (a : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      siegelFunction (fun i ↦ (a i : ℝ) / N) ↑(γ • τ) ^ (12 * N)) 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [mul_zero, pow_zero]; exact meromorphicAt_cuspFunction_const 1
  have : NeZero N := ⟨hN⟩
  simp_rw [siegelFunction_div_pow_twelve_mul_smul_eq_siegelFunction_zmod_pow_twelve_mul
    (dvd_mul_left N 6) a γ]
  exact meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul N _

/-- **Cusp order of `g_{a/N}^{12 N}` at `γ • ∞`.** For `0 < N` and `a ∉ N ℤ²`, the `q_N`-order of
`τ ↦ g_{a/N}(γ • τ)^{12 N}` at `i∞` is `siegelPowerCuspExponent N ((a γ) mod N)`. -/
theorem meromorphicOrderAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul {N : ℕ} [NeZero N]
    {a : Fin 2 → ℤ} (ha : (fun i ↦ (a i : ZMod N)) ≠ 0) (γ : SL(2, ℤ)) :
    meromorphicOrderAt (cuspFunction N fun τ : ℍ ↦
        siegelFunction (fun i ↦ (a i : ℝ) / N) ↑(γ • τ) ^ (12 * N)) 0 =
      siegelPowerCuspExponent N (fun i ↦ ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) i : ZMod N)) := by
  have hfun : (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) ↑(γ • τ) ^ (12 * N)) =
      fun τ : ℍ ↦ siegelFunction (fun i ↦
        (((Int.castRingHom (ZMod N) ∘ a) i).val : ℝ) / N) ↑(γ • τ) ^ (12 * N) :=
    funext fun τ ↦
      siegelFunction_div_pow_twelve_mul_eq_siegelFunction_zmod_pow_twelve_mul
        (dvd_mul_left N 6) a (γ • τ).im_pos
  rw [hfun, meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul_smul
    (v := Int.castRingHom (ZMod N) ∘ a) ha γ]
  refine congrArg (fun w ↦ (siegelPowerCuspExponent N w : WithTop ℤ)) (funext fun j ↦ ?_)
  exact ((Int.castRingHom (ZMod N)).map_vecMul (γ : Matrix (Fin 2) (Fin 2) ℤ) a j).symm

/-! ### Cusp meromorphy and cusp orders of `Γ(N)`-invariant Siegel products -/

private theorem prod_siegelFunction_div_zpow_filter_ne_zero {N : ℕ} {ι : Type*}
    (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) =
      fun τ : ℍ ↦
        ∏ i ∈ s.filter (m · ≠ 0), siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i :=
  funext fun _ ↦
    (Finset.prod_filter_of_ne (p := (m · ≠ 0)) fun _ _ h h0 ↦ h (by simp [h0])).symm

private theorem pow_prod_siegelFunction_div_zpow_smul {N : ℕ} {ι : Type*}
    (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) ^
        (12 * N) =
      ∏ i ∈ s, (fun τ : ℍ ↦
        siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ (12 * N)) ^ m i := by
  have hF_prod :
      (fun τ : ℍ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) =
        ∏ i ∈ s, (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ)) ^ m i := by
    ext τ; simp [Finset.prod_apply]
  rw [hF_prod]
  exact Finset.pow_prod_zpow_comm s
    (fun i (τ : ℍ) ↦ siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ)) m (12 * N)

private theorem meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul_of_ne_zero
    {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ)
    (ha : ∀ i ∈ s, (fun j ↦ (a i j : ZMod N)) ≠ 0)
    (hinv : ∀ {δ : SL(2, ℤ)}, δ ∈ CongruenceSubgroup.Gamma N → ∀ τ : ℍ,
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(δ • τ) ^ m i =
        ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i)
    (γ : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0 := by
  set F : ℍ → ℂ := fun τ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i
  have hF_mdiff : MDiff F := mdifferentiable_prod_siegelFunction_div_zpow s a m ha
  have hper : Function.Periodic ((fun τ : ℍ ↦ F (γ • τ)) ∘ ofComplex) N :=
    TauCeti.periodic_smul_comp_ofComplex_of_Gamma_invariant (fun _ hδ τ ↦ hinv hδ τ) γ
  refine meromorphicAt_cuspFunction_of_pow (Nat.cast_pos.mpr (NeZero.pos N))
    (hF_mdiff.comp γ.mdifferentiable_smul) hper
    (by have := NeZero.pos N; positivity : 0 < 12 * N) ?_
  rw [pow_prod_siegelFunction_div_zpow_smul s a m γ]
  exact meromorphicAt_cuspFunction_prod fun i _ ↦
    meromorphicAt_cuspFunction_zpow
      (meromorphicAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul N (a i) γ) (m i)

/-- **Cusp meromorphy of a `Γ(N)`-invariant Siegel product.** For `0 < N`, every product
`∏ i ∈ s, g_{aᵢ/N}^{mᵢ}` invariant under the principal congruence subgroup `Γ(N)` is meromorphic
at `q_N = 0` at every cusp `γ • ∞`. At `N = 0`, division by zero reduces the product to the
constant `∏ i ∈ s, (0 : ℂ) ^ m i`. -/
theorem meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul_of_Gamma_invariant {N : ℕ}
    {ι : Type*} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ)
    (hinv : ∀ {δ : SL(2, ℤ)}, δ ∈ CongruenceSubgroup.Gamma N → ∀ τ : ℍ,
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(δ • τ) ^ m i =
        ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i)
    (γ : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · convert meromorphicAt_cuspFunction_const (∏ i ∈ s, (0 : ℂ) ^ m i) using 2
    ext _; simp [div_zero, ← Pi.zero_def]
  have : NeZero N := ⟨hN⟩
  set s' := s.filter (m · ≠ 0)
  rw [prod_siegelFunction_div_zpow_filter_ne_zero s a m γ]
  by_cases ha : ∀ i ∈ s', (fun j ↦ (a i j : ZMod N)) ≠ 0
  · refine meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul_of_ne_zero s' a m ha
      (fun {δ} hδ τ ↦ ?_) γ
    have h₁ := congrFun (prod_siegelFunction_div_zpow_filter_ne_zero (N := N) s a m δ) τ
    have h₂ := congrFun (prod_siegelFunction_div_zpow_filter_ne_zero (N := N) s a m 1) τ
    simp only [one_smul] at h₂
    rw [← h₁, ← h₂]
    exact hinv hδ τ
  · obtain ⟨i₀, hi₀, hz⟩ := by push Not at ha; exact ha
    obtain ⟨t, ht⟩ := (TauCeti.exists_div_eq_intCast_iff_zmod_eq_zero (K := ℝ) hN (a i₀)).mpr hz
    convert meromorphicAt_cuspFunction_const (h := N) 0 using 2
    exact funext fun _ ↦ Finset.prod_eq_zero hi₀
      (by rw [ht, siegelFunction_intCast, zero_zpow _ (Finset.mem_filter.mp hi₀).2])

/-- **Cusp meromorphy of `Γ(N)`-invariant Kubert–Lang products.** For `0 < N`, every product
`∏ i ∈ s, g_{aᵢ/N}^{mᵢ}` satisfying the Kubert–Lang congruence relations is meromorphic at
`q_N = 0` at every cusp `γ • ∞`. At `N = 0`, division by zero reduces the product to the
constant `∏ i ∈ s, (0 : ℂ) ^ m i`. -/
theorem meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul {N : ℕ}
    {ι : Type*} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ)
    (h₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2)
    (h₁ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2)
    (h₀₁ : (N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1))
    (h₁₂ : (12 : ℤ) ∣ Nat.gcd 12 N * ∑ i ∈ s, m i) (γ : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0 :=
  meromorphicAt_cuspFunction_prod_siegelFunction_div_zpow_smul_of_Gamma_invariant s a m
    (fun hδ τ ↦ prod_siegelFunction_div_zpow_smul_of_mem_Gamma s a m h₀ h₁ h₀₁ h₁₂ hδ τ) γ

/-- **Cusp order of a cusp-meromorphic Siegel product at `γ • ∞`.** For `0 < N` and non-integral
parameters `aᵢ ∉ N ℤ²` whenever `mᵢ ≠ 0`, if `τ ↦ ∏ i ∈ s, g_{aᵢ/N}(γ • τ)^{mᵢ}` is meromorphic
at `q_N = 0`, then `12 N` times its `q_N`-order at `0` equals
`∑ i ∈ s, mᵢ * siegelPowerCuspExponent N ((aᵢ γ) mod N)`. -/
theorem natCast_twelve_mul_mul_meromorphicOrderAt_cuspFunction_prod_siegelFunction_div_zpow_smul
    {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ)
    (ha : ∀ i ∈ s, m i ≠ 0 → (fun j ↦ (a i j : ZMod N)) ≠ 0) (γ : SL(2, ℤ))
    (hmer : MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0) :
    ↑(12 * N) * meromorphicOrderAt (cuspFunction N fun τ : ℍ ↦
        ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0 =
      ((∑ i ∈ s, m i * siegelPowerCuspExponent N
        (fun j ↦ ((a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) j : ZMod N)) : ℤ) :
          WithTop ℤ) := by
  set s' := s.filter (m · ≠ 0)
  rw [prod_siegelFunction_div_zpow_filter_ne_zero s a m γ] at hmer ⊢
  rw [← Finset.sum_filter_of_ne (p := (m · ≠ 0)) fun _ _ h h0 ↦ h (by simp [h0])]
  rw [← meromorphicOrderAt_cuspFunction_pow hmer (12 * N),
    pow_prod_siegelFunction_div_zpow_smul s' a m γ,
    meromorphicOrderAt_cuspFunction_prod s' fun i _ ↦ meromorphicAt_cuspFunction_zpow
      (meromorphicAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul N (a i) γ) (m i),
    WithTop.coe_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_filter.mp hi
  rw [meromorphicOrderAt_cuspFunction_zpow
      (meromorphicAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul N (a i) γ) (m i),
    meromorphicOrderAt_cuspFunction_siegelFunction_div_pow_twelve_mul_smul (ha i hi'.1 hi'.2) γ,
    ← WithTop.coe_mul]

/-- **Direct cusp order of a cusp-meromorphic Siegel product at `γ • ∞`.** For `0 < N` and
non-integral parameters `aᵢ ∉ N ℤ²` whenever `mᵢ ≠ 0`, if `τ ↦ ∏ i ∈ s, g_{aᵢ/N}(γ • τ)^{mᵢ}` is
meromorphic at `q_N = 0`, then its `q_N`-order at `0` equals
`(∑ i ∈ s, mᵢ * siegelPowerCuspExponent N ((aᵢ γ) mod N)) / (12 * N)`. -/
theorem meromorphicOrderAt_cuspFunction_prod_siegelFunction_div_zpow_smul
    {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ)
    (ha : ∀ i ∈ s, m i ≠ 0 → (fun j ↦ (a i j : ZMod N)) ≠ 0) (γ : SL(2, ℤ))
    (hmer : MeromorphicAt (cuspFunction N fun τ : ℍ ↦
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0) :
    meromorphicOrderAt (cuspFunction N fun τ : ℍ ↦
        ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0 =
      (((∑ i ∈ s, m i * siegelPowerCuspExponent N
        (fun j ↦ ((a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) j : ZMod N))) /
          ((12 * N : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  have hmul :=
    natCast_twelve_mul_mul_meromorphicOrderAt_cuspFunction_prod_siegelFunction_div_zpow_smul
      s a m ha γ hmer
  have h12N_pos : 0 < 12 * N := by have := NeZero.pos N; positivity
  have h12N_ne : ((12 * N : ℕ) : ℤ) ≠ 0 := by positivity
  cases hord : meromorphicOrderAt (cuspFunction N fun τ : ℍ ↦
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i) 0 with
  | top =>
    rw [hord, WithTop.mul_top (by exact_mod_cast h12N_pos.ne')] at hmul
    exact absurd hmul WithTop.top_ne_coe
  | coe z =>
    rw [hord, ← WithTop.coe_natCast, ← WithTop.coe_mul, WithTop.coe_inj] at hmul
    rw [WithTop.coe_inj, ← hmul, Int.mul_ediv_cancel_left z h12N_ne]

end TauCeti.ModularForm
