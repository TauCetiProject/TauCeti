/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Normalized.Basic
public import TauCeti.RingTheory.QCalculus.FormalProduct
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.Taylor.FormalIdentity
import TauCeti.Analysis.Complex.Taylor.InfiniteProd
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Taylor
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion

/-!
# The integral expansion of the twelfth power of Jacobi's theta function

Let `Θ(τ, z) = i θ₁(πz|τ) / η(τ)` be `TauCeti.normalizedJacobiTheta`. With `q = e^{2πiτ}` and
`ζ = e^{2πiz}`,

`Θ(τ, z)¹² = q ζ⁻⁶ (ζ - 1)¹² ∏_{n ≥ 1} (1 - ζ qⁿ)¹² (1 - ζ⁻¹ qⁿ)¹² = ∑_{n ≥ 1} cₙ(ζ) qⁿ`

with `cₙ ∈ ℤ[ζ, ζ⁻¹]`. The product is defined here as a formal power series in `q` over
`ℤ[ζ, ζ⁻¹]`, and its powers are shown to converge to those of `Θ¹²` on all of `ℍ × ℂ`. The
coefficients are symmetric under `ζ ↦ ζ⁻¹` and divisible by `(ζ - 1)¹²`, the quotients take at
`ζ = 1` the values `1, -24, 252, …` of Ramanujan's `τ` function, and

`c₁ = ζ⁻⁶ (ζ - 1)¹²`, `c₂ = -12 (ζ + ζ⁻¹) c₁`.

In particular `Θ¹²` vanishes to order `1` in `q` at the cusp, and `Θ²⁴` to order `2`.

The proof compares Taylor series on the unit disc: for a fixed unit `ζ`, the formal product is the
Taylor series of the holomorphic function of `q` given by the same product.

## Main definitions

* `TauCeti.normalizedJacobiThetaPowTwelveSeries`: the expansion of `Θ¹²` in `ℤ[ζ, ζ⁻¹]⟦q⟧`.

## Main results

* `TauCeti.hasSum_normalizedJacobiTheta_pow`: its `m`-th power, evaluated at `ζ = e^{2πiz}` and
  `q = e^{2πiτ}`, converges to `Θ(τ, z)^{12m}`.
* `TauCeti.coeff_one_normalizedJacobiThetaPowTwelveSeries`,
  `TauCeti.coeff_two_normalizedJacobiThetaPowTwelveSeries`,
  `TauCeti.order_normalizedJacobiThetaPowTwelveSeries`: the first two coefficients and the order.
* `TauCeti.invert_coeff_normalizedJacobiThetaPowTwelveSeries`: `cₙ(ζ⁻¹) = cₙ(ζ)`.
* `TauCeti.exists_normalizedJacobiThetaPowTwelveSeries_eq_C_mul`: divisibility by `(ζ - 1)¹²`, with
  quotient the `q`-expansion of the modular discriminant at `ζ = 1`.

## References

* J. Bruinier, B. Howard, S. Kudla, M. Rapoport, T. Yang, *Modularity of generating series of
  divisors on unitary Shimura varieties*, arXiv:1702.07812, §5.1.
-/

public section

open Complex LaurentPolynomial Metric PowerSeries
open scoped Real ModularForm

namespace TauCeti

/-- The series `q ζ⁻⁶ (ζ - 1)¹² ∏_{n ≥ 1} (1 - ζ qⁿ)¹² (1 - ζ⁻¹ qⁿ)¹²` in `ℤ[ζ, ζ⁻¹]⟦q⟧`, the
expansion of `Θ¹²` (`TauCeti.hasSum_normalizedJacobiTheta_pow`). -/
noncomputable def normalizedJacobiThetaPowTwelveSeries : ℤ[T;T⁻¹]⟦X⟧ :=
  X * PowerSeries.C (T (-6) * (T 1 - 1) ^ 12) *
    (formalQPochhammerTail (T 1) * formalQPochhammerTail (T (-1))) ^ 12

/-- The defining product of the expansion of `Θ¹²`. -/
theorem normalizedJacobiThetaPowTwelveSeries_def :
    normalizedJacobiThetaPowTwelveSeries =
      X * PowerSeries.C (T (-6) * (T 1 - 1) ^ 12) *
        (formalQPochhammerTail (T 1) * formalQPochhammerTail (T (-1))) ^ 12 := (rfl)

/-- The expansion of `Θ¹²` at a unit `ζ` of a commutative ring. -/
theorem map_eval₂_normalizedJacobiThetaPowTwelveSeries {R : Type*} [CommRing R] (ζ : Rˣ) :
    PowerSeries.map (eval₂ (Int.castRingHom R) ζ) normalizedJacobiThetaPowTwelveSeries =
      X * PowerSeries.C (((ζ⁻¹ : Rˣ) : R) ^ 6 * (ζ - 1) ^ 12) *
        (formalQPochhammerTail (ζ : R) * formalQPochhammerTail ((ζ⁻¹ : Rˣ) : R)) ^ 12 := by
  have h : (eval₂ (Int.castRingHom R) ζ) (T (-6)) = ((ζ⁻¹ : Rˣ) : R) ^ 6 :=
    eval₂_T_neg_n _ _ 6
  simp only [normalizedJacobiThetaPowTwelveSeries, map_mul, map_pow, map_X, PowerSeries.map_C,
    map_formalQPochhammerTail, map_sub, map_one, h, eval₂_T, zpow_one, zpow_neg_one]

/-- The function `x ζ⁻⁶ (ζ - 1)¹² ∏_{n ≥ 1} (1 - ζ xⁿ)¹² (1 - ζ⁻¹ xⁿ)¹²` on the unit disc, whose
Taylor series is the expansion of `Θ¹²` at `ζ`. -/
private noncomputable def discFunction (ζ : ℂˣ) (x : ℂ) : ℂ :=
  x * (((ζ⁻¹ : ℂˣ) : ℂ) ^ 6 * (ζ - 1) ^ 12) *
    ((∏' n : ℕ, (1 - (ζ : ℂ) * x ^ (n + 1))) * ∏' n : ℕ, (1 - ((ζ⁻¹ : ℂˣ) : ℂ) * x ^ (n + 1))) ^ 12

private theorem differentiableOn_discFunction (ζ : ℂˣ) :
    DifferentiableOn ℂ (discFunction ζ) (ball 0 1) := by
  have hP (a : ℂ) : DifferentiableOn ℂ (fun x : ℂ ↦ ∏' n : ℕ, (1 - a * x ^ (n + 1))) (ball 0 1) :=
    (analyticOnNhd_tprod_one_sub_mul_pow (c := fun _ ↦ a) (e := (· + 1)) (fun _ ↦ le_rfl)
      Nat.le_succ).differentiableOn
  exact (differentiableOn_id.mul_const _).mul (((hP _).mul (hP _)).pow 12)

private theorem taylorSeries_discFunction (ζ : ℂˣ) :
    taylorSeries (discFunction ζ) 0 =
      PowerSeries.map (eval₂ (Int.castRingHom ℂ) ζ) normalizedJacobiThetaPowTwelveSeries := by
  have hP (a : ℂ) : AnalyticAt ℂ (fun x : ℂ ↦ ∏' n : ℕ, (1 - a * x ^ (n + 1))) 0 :=
    analyticAt_tprod_one_sub_mul_pow (c := fun _ ↦ a) (e := (· + 1)) (fun _ ↦ le_rfl) Nat.le_succ
  have hid : AnalyticAt ℂ (fun x : ℂ ↦ x) 0 := analyticAt_id
  rw [map_eval₂_normalizedJacobiThetaPowTwelveSeries,
    ← taylorSeries_tprod_one_sub_mul_pow_succ, ← taylorSeries_tprod_one_sub_mul_pow_succ,
    ← taylorSeries_mul (hP _) (hP _), ← taylorSeries_pow ((hP _).mul (hP _)),
    ← taylorSeries_id (𝕜 := ℂ), ← taylorSeries_const (𝕜 := ℂ) (a := 0),
    ← taylorSeries_mul hid analyticAt_const,
    ← taylorSeries_mul (hid.mul analyticAt_const) (((hP _).mul (hP _)).pow 12)]
  refine congrArg (taylorSeries · 0) (funext fun x ↦ ?_)
  simp only [discFunction, Pi.mul_apply, Pi.pow_apply]

private theorem discFunction_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    discFunction (Units.mk0 (cexp (2 * π * I * z)) (exp_ne_zero _)) (cexp (2 * π * I * τ)) =
      normalizedJacobiTheta τ z ^ 12 := by
  have he : (-cexp (π * I * (τ / 6 - z))) ^ 12 =
      cexp (2 * π * I * τ) * (cexp (2 * π * I * z))⁻¹ ^ 6 := by
    rw [Even.neg_pow (by decide), ← exp_neg, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [normalizedJacobiTheta_eq_qTheta hτ, qTheta_eq_mul_tprod_mul_tprod
    (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ), mul_pow, he, discFunction]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm (cexp (2 * π * I * τ) ^ _)]
  ring

/-- **The expansion of the powers of `Θ¹²`**: with `q = e^{2πiτ}` and `ζ = e^{2πiz}`,
`Θ(τ, z)^{12m} = ∑ₙ cₙ(ζ) qⁿ`, where `cₙ ∈ ℤ[ζ, ζ⁻¹]` is the `n`-th coefficient of the `m`-th power
of `TauCeti.normalizedJacobiThetaPowTwelveSeries`. -/
theorem hasSum_normalizedJacobiTheta_pow (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun n : ℕ ↦ eval₂ (Int.castRingHom ℂ) (Units.mk0 (cexp (2 * π * I * z)) (exp_ne_zero _))
        (PowerSeries.coeff n (normalizedJacobiThetaPowTwelveSeries ^ m)) * cexp (2 * π * I * τ) ^ n)
      (normalizedJacobiTheta τ z ^ (12 * m)) := by
  set ζ := Units.mk0 (cexp (2 * π * I * z)) (exp_ne_zero _) with hζ
  have hf := differentiableOn_discFunction ζ
  have h := (differentiableOn_const (c := (1 : ℂ))).hasSum_coeff_mul_pow_of_mul_taylorSeries_eq
    (hf.pow m) (fun _ _ ↦ one_ne_zero)
    (F := PowerSeries.map (eval₂ (Int.castRingHom ℂ) ζ) (normalizedJacobiThetaPowTwelveSeries ^ m))
    (by rw [taylorSeries_const, map_one, mul_one, map_pow, ← taylorSeries_discFunction,
          taylorSeries_pow (hf.analyticAt (ball_mem_nhds 0 one_pos))])
    (mem_ball_zero_iff.2 (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ))
  simpa only [PowerSeries.coeff_map, sub_zero, div_one, Pi.pow_apply, hζ, discFunction_eq hτ,
    ← pow_mul] using h

/-! ### The coefficients -/

/-- The expansion of `Θ¹²` has no constant term. -/
@[simp]
theorem constantCoeff_normalizedJacobiThetaPowTwelveSeries :
    constantCoeff normalizedJacobiThetaPowTwelveSeries = 0 := by
  simp [normalizedJacobiThetaPowTwelveSeries]

/-- **The leading coefficient** `c₁ = ζ⁻⁶ (ζ - 1)¹²` of the expansion of `Θ¹²`. -/
theorem coeff_one_normalizedJacobiThetaPowTwelveSeries :
    PowerSeries.coeff 1 normalizedJacobiThetaPowTwelveSeries = T (-6) * (T 1 - 1) ^ 12 := by
  rw [normalizedJacobiThetaPowTwelveSeries, mul_assoc, ← zero_add 1, coeff_succ_X_mul]
  simp

/-- **The second coefficient** `c₂ = -12 (ζ + ζ⁻¹) c₁` of the expansion of `Θ¹²`. -/
theorem coeff_two_normalizedJacobiThetaPowTwelveSeries :
    PowerSeries.coeff 2 normalizedJacobiThetaPowTwelveSeries =
      -12 * (T 1 + T (-1)) * PowerSeries.coeff 1 normalizedJacobiThetaPowTwelveSeries := by
  rw [coeff_one_normalizedJacobiThetaPowTwelveSeries, normalizedJacobiThetaPowTwelveSeries,
    mul_assoc, ← one_add_one_eq_two, coeff_succ_X_mul, coeff_C_mul, coeff_one_pow, coeff_one_mul,
    coeff_one_formalQPochhammerTail, coeff_one_formalQPochhammerTail]
  simp
  ring

/-- **Symmetry**: the coefficients of the expansion of `Θ¹²` satisfy `cₙ(ζ⁻¹) = cₙ(ζ)`. -/
@[simp]
theorem invert_coeff_normalizedJacobiThetaPowTwelveSeries (n : ℕ) :
    invert (PowerSeries.coeff n normalizedJacobiThetaPowTwelveSeries) =
      PowerSeries.coeff n normalizedJacobiThetaPowTwelveSeries := by
  have hc : (T 6 * (T (-1) - 1) ^ 12 : ℤ[T;T⁻¹]) = T (-6) * (T 1 - 1) ^ 12 := by
    have h : (T (-1) - 1 : ℤ[T;T⁻¹]) = -(T (-1) * (T 1 - 1)) := by
      rw [mul_sub, ← T_add]
      simp
    rw [h, Even.neg_pow (by decide), mul_pow, T_pow, ← mul_assoc, ← T_add]
    norm_num
  have h : PowerSeries.map ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
      normalizedJacobiThetaPowTwelveSeries = normalizedJacobiThetaPowTwelveSeries := by
    have hc' : ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
        (T (-6) * (T 1 - 1) ^ 12) = T (-6) * (T 1 - 1) ^ 12 := by simpa using hc
    rw [normalizedJacobiThetaPowTwelveSeries, map_mul, map_mul, map_X, PowerSeries.map_C, hc',
      map_pow (PowerSeries.map _), map_mul (PowerSeries.map _), map_formalQPochhammerTail,
      map_formalQPochhammerTail]
    simp [mul_comm (formalQPochhammerTail (T (-1)))]
  simpa using congr(PowerSeries.coeff n $h)

/-- The expansion of `Θ¹²` begins in degree one. -/
@[simp]
theorem order_normalizedJacobiThetaPowTwelveSeries :
    normalizedJacobiThetaPowTwelveSeries.order = 1 := by
  refine PowerSeries.order_eq_nat.2 ⟨?_, fun i hi ↦ ?_⟩
  · have hT : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h ↦ by
      simpa using congr(eval₂ (Int.castRingHom ℤ) (-1) $h)
    rw [coeff_one_normalizedJacobiThetaPowTwelveSeries]
    exact mul_ne_zero (isUnit_T _).ne_zero (pow_ne_zero _ hT)
  · obtain rfl : i = 0 := by omega
    simp

/-- **Divisibility by `(ζ - 1)¹²`, and the discriminant**: the coefficients of the expansion of
`Θ¹²` are `cₙ = (ζ - 1)¹² dₙ` with `dₙ ∈ ℤ[ζ, ζ⁻¹]`, and `dₙ(1)` is the `n`-th coefficient of the
modular discriminant `Δ = q ∏_{n ≥ 1} (1 - qⁿ)²⁴`. -/
theorem exists_normalizedJacobiThetaPowTwelveSeries_eq_C_mul :
    ∃ D : ℤ[T;T⁻¹]⟦X⟧,
      normalizedJacobiThetaPowTwelveSeries = PowerSeries.C ((T 1 - 1) ^ 12) * D ∧
      PowerSeries.map (eval₂ (Int.castRingHom ℂ) 1) D =
        UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
  refine ⟨X * PowerSeries.C (T (-6)) *
    (formalQPochhammerTail (T 1) * formalQPochhammerTail (T (-1))) ^ 12, ?_, ?_⟩
  · rw [normalizedJacobiThetaPowTwelveSeries, map_mul]
    ring
  · rw [TauCeti.ModularForm.qExpansion_discriminant]
    simp [formalQPochhammerTail_one, ← pow_two, ← pow_mul]

end TauCeti
