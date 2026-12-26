/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
import TauCeti.RingTheory.LaurentSeries.Lattice
import Mathlib.RingTheory.HahnSeries.Valuation

/-!
# The Laurent expansion and principal part of `Δ⁻¹`

The inverse of the discriminant is a weak modular form of weight `-12`. At period `N` its
Laurent expansion starts with `q⁻ᴺ`, with leading coefficient `1`. At period `1`, write
`Δ = q U`, where `U = (qExpansion 1 Δ).divXPowOrder = 1 - 24 q + 252 q² + ⋯`.
The power-series inverse recurrence gives `U⁻¹ = 1 + 24 q + 324 q² + ⋯`. Hence
`Δ⁻¹ = q⁻¹ U⁻¹` has inclusive principal part `q⁻¹ + 24`, and its coefficient of `q` is `324`.
These are precisely the coefficients used in *Modular Forms Part II*, §§6.4–6.5.

## Main results

* `TauCeti.ModularForm.orderTop_laurentQExpansion_inv_discriminant`: `Δ⁻¹` has order `-N`.
* `TauCeti.ModularForm.laurentQExpansion_inv_discriminant_coeff_neg`: its leading coefficient
  is `1`.
* `TauCeti.ModularForm.laurentQExpansion_one_inv_discriminant_coeff_zero`: its constant
  coefficient at period `1` is `24`.
* `TauCeti.ModularForm.laurentQExpansion_one_inv_discriminant_coeff_one`: its coefficient of
  `q` at period `1` is `324`.
* `TauCeti.ModularForm.principalPart_inv_discriminant` and
  `TauCeti.ModularForm.weakFormPrincipalMap_inv_discriminant`: its inclusive principal part.

## References

* J.-P. Serre, *A Course in Arithmetic*, VII.4.
-/

public noncomputable section

open UpperHalfPlane ModularForm TauCeti.UpperHalfPlane HahnSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N]

/-- The Laurent expansions of `Δ` and `Δ⁻¹` at period `N` are inverse. -/
theorem laurentQExpansion_discriminant_mul_inv :
    laurentQExpansion N discriminant * laurentQExpansion N discriminant⁻¹ = 1 := by
  have hne : laurentQExpansion N discriminant ≠ 0 := by
    intro h
    have hord := orderTop_laurentQExpansion_discriminant_pow (N := N) 1
    simp only [pow_one] at hord
    rw [h, HahnSeries.orderTop_zero] at hord
    exact WithTop.top_ne_coe hord
  rw [laurentQExpansion_inv
    (analyticAt_cuspFunction_discriminant (N := N)).meromorphicAt, mul_inv_cancel₀ hne]

/-- **`Δ⁻¹` has a pole of order `N` at period `N`.** -/
@[simp]
theorem orderTop_laurentQExpansion_inv_discriminant :
    (laurentQExpansion N discriminant⁻¹).orderTop = (-(N : ℤ) : ℤ) := by
  have horder := orderTop_laurentQExpansion_discriminant_pow (N := N) 1
  simp only [pow_one] at horder
  rw [laurentQExpansion_inv
    (analyticAt_cuspFunction_discriminant (N := N)).meromorphicAt,
    ← HahnSeries.addVal_apply, AddValuation.map_inv, HahnSeries.addVal_apply,
    horder]
  simp

private theorem laurentQExpansion_discriminant_mem_lattice :
    laurentQExpansion N discriminant ∈ TauCeti.LaurentSeries.lattice ℂ ℂ N :=
  TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.mpr
    (by simpa using (orderTop_laurentQExpansion_discriminant_pow (N := N) 1).ge)

private theorem laurentQExpansion_inv_discriminant_mem_lattice :
    laurentQExpansion N discriminant⁻¹ ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-(N : ℤ)) :=
  TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.mpr
    (orderTop_laurentQExpansion_inv_discriminant (N := N)).ge

/-- **The expansion of `Δ⁻¹` begins with `q⁻ᴺ`**: its coefficient of `q⁻ᴺ` is `1`. -/
@[simp]
theorem laurentQExpansion_inv_discriminant_coeff_neg :
    (laurentQExpansion N discriminant⁻¹).coeff (-(N : ℤ)) = 1 := by
  have hcoeff :
      (laurentQExpansion N discriminant).coeff (N : ℤ) =
        (qExpansion N discriminant).coeff N := by
    rw [laurentQExpansion_of_analyticAt (analyticAt_cuspFunction_discriminant (N := N))]
    simp
  have h := TauCeti.LaurentSeries.coeff_mul_of_mem_lattice
    (laurentQExpansion_discriminant_mem_lattice (N := N))
    (laurentQExpansion_inv_discriminant_mem_lattice (N := N))
  rw [add_neg_cancel, laurentQExpansion_discriminant_mul_inv, HahnSeries.coeff_one,
    hcoeff, qExpansion_natCast_discriminant_coeff_self, one_mul] at h
  simpa using h.symm

/-! ### The normalized discriminant and its inverse recurrence -/

/-- The constant coefficient of `U⁻¹` is `1`. -/
private theorem coeff_zero_divXPowOrder_inv :
    PowerSeries.coeff 0 ((qExpansion 1 discriminant).divXPowOrder⁻¹) = 1 := by
  simp

/-- The coefficient of `q` in `U⁻¹` is `24`. -/
private theorem coeff_one_divXPowOrder_inv :
    PowerSeries.coeff 1 ((qExpansion 1 discriminant).divXPowOrder⁻¹) = 24 := by
  have hU : PowerSeries.constantCoeff (qExpansion 1 discriminant).divXPowOrder ≠ 0 := by simp
  have h := congrArg (PowerSeries.coeff 1)
    (PowerSeries.mul_inv_cancel (qExpansion 1 discriminant).divXPowOrder hU)
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_one, zero_add] at h
  simp only [coeff_divXPowOrder_qExpansion_discriminant, coeff_zero_divXPowOrder_inv] at h
  norm_num [ModularForm.discriminant_qExpansion_coeff_one,
    discriminant_qExpansion_coeff_two] at h
  linear_combination h

/-- The coefficient of `q²` in `U⁻¹` is `324`. -/
private theorem coeff_two_divXPowOrder_inv :
    PowerSeries.coeff 2 ((qExpansion 1 discriminant).divXPowOrder⁻¹) = 324 := by
  have hU : PowerSeries.constantCoeff (qExpansion 1 discriminant).divXPowOrder ≠ 0 := by simp
  have h := congrArg (PowerSeries.coeff 2)
    (PowerSeries.mul_inv_cancel (qExpansion 1 discriminant).divXPowOrder hU)
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_one, zero_add] at h
  simp only [coeff_divXPowOrder_qExpansion_discriminant, coeff_zero_divXPowOrder_inv,
    coeff_one_divXPowOrder_inv] at h
  norm_num [ModularForm.discriminant_qExpansion_coeff_one,
    discriminant_qExpansion_coeff_two, discriminant_qExpansion_coeff_three] at h
  linear_combination h

/-- **`Δ⁻¹ = q⁻¹ U⁻¹`** at period `1`. -/
private theorem laurentQExpansion_one_inv_discriminant_eq :
    laurentQExpansion 1 discriminant⁻¹ =
      single (-1) 1 * (((qExpansion 1 discriminant).divXPowOrder⁻¹ : PowerSeries ℂ) :
        LaurentSeries ℂ) := by
  set U := (qExpansion 1 discriminant).divXPowOrder
  have hU : PowerSeries.constantCoeff U ≠ 0 := by
    rw [constantCoeff_divXPowOrder_qExpansion_discriminant]
    exact one_ne_zero
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa using analyticAt_cuspFunction_discriminant (N := 1)
  have hD : laurentQExpansion 1 discriminant = single 1 1 * (U : LaurentSeries ℂ) := by
    rw [laurentQExpansion_of_analyticAt hΔ,
      ← PowerSeries.X_pow_order_mul_divXPowOrder (f := qExpansion 1 discriminant),
      ModularForm.discriminant_qExpansion_order, ENat.toNat_one, pow_one, map_mul,
      HahnSeries.ofPowerSeries_X]
  have hinv : ((U : LaurentSeries ℂ))⁻¹ = ((U⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, PowerSeries.mul_inv_cancel U hU, map_one]
  rw [laurentQExpansion_inv hΔ.meromorphicAt, hD, mul_inv, inv_single, inv_one, hinv]

private theorem coeff_divXPowOrder_inv (n : ℕ) :
    PowerSeries.coeff n ((qExpansion 1 discriminant).divXPowOrder⁻¹) =
      (laurentQExpansion 1 discriminant⁻¹).coeff ((n : ℤ) - 1) := by
  rw [laurentQExpansion_one_inv_discriminant_eq]
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ))
    (x := (((qExpansion 1 discriminant).divXPowOrder⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ))
    (a := (n : ℤ)) (b := -1)
  rw [one_mul, PowerSeries.coeff_coe] at h
  rw [show (n : ℤ) - 1 = (n : ℤ) + -1 by ring, h]
  simp

/-- **The constant term of `Δ⁻¹` at period `1` is `24`.** -/
@[simp]
theorem laurentQExpansion_one_inv_discriminant_coeff_zero :
    (laurentQExpansion 1 discriminant⁻¹).coeff 0 = 24 := by
  simpa using (coeff_divXPowOrder_inv 1).symm.trans coeff_one_divXPowOrder_inv

/-- **The coefficient of `q` in `Δ⁻¹` at period `1` is `324`.** -/
@[simp]
theorem laurentQExpansion_one_inv_discriminant_coeff_one :
    (laurentQExpansion 1 discriminant⁻¹).coeff 1 = 324 := by
  simpa using (coeff_divXPowOrder_inv 2).symm.trans coeff_two_divXPowOrder_inv

private theorem laurentQExpansion_one_inv_discriminant_coeff_of_lt {n : ℤ} (hn : n < -1) :
    (laurentQExpansion 1 discriminant⁻¹).coeff n = 0 := by
  simpa using (TauCeti.LaurentSeries.mem_lattice_iff.mp
    (laurentQExpansion_inv_discriminant_mem_lattice (N := 1))) n (by simpa using hn)

/-- **The inclusive principal part of `Δ⁻¹`** at period `1` is `q⁻¹ + 24`. -/
@[simp]
theorem principalPart_inv_discriminant :
    principalPart 1 discriminant⁻¹ = Finsupp.single 1 1 + Finsupp.single 0 24 := by
  ext n
  rw [principalPart_apply]
  rcases n with _ | _ | n
  · simpa using laurentQExpansion_one_inv_discriminant_coeff_zero
  · simpa using laurentQExpansion_inv_discriminant_coeff_neg (N := 1)
  · rw [laurentQExpansion_one_inv_discriminant_coeff_of_lt (by omega)]
    simp

/-- **The principal map on weight `-12` weak forms sends `Δ⁻¹` to `q⁻¹ + 24`.** -/
@[simp]
theorem weakFormPrincipalMap_inv_discriminant :
    weakFormPrincipalMap ⊤ (-12)
        ⟨discriminant⁻¹, (mem_weakFormCarrier_iff _ _ _).mpr isWeakForm_inv_discriminant⟩ =
      Finsupp.single 1 1 + Finsupp.single 0 24 := by
  rw [weakFormPrincipalMap_eq_principalPart, Subgroup.strictLevel_top, Nat.cast_one,
    principalPart_inv_discriminant]

end TauCeti.ModularForm
