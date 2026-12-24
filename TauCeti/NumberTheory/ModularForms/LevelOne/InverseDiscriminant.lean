/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.StrictLevel

/-!
# The Laurent expansion and principal part of `Δ⁻¹`

The inverse `Δ⁻¹` of the discriminant is a weak form of weight `-12` on `SL(2, ℤ)`
(`TauCeti.isWeakForm_inv_discriminant`). At every positive integer period `N` its Laurent
expansion in `exp (2 π i τ / N)` begins with `q⁻ᴺ`: it has order `-N` and leading coefficient `1`.
At period `1`, `Δ = q - 24 q² + ⋯` gives `Δ⁻¹ = q⁻¹ + 24 + ⋯`, so the principal part of `Δ⁻¹`,
with its degree-`0` coefficient kept as in `TauCeti.UpperHalfPlane.principalPart`, is
`q⁻¹ + 24`. This is the value of the principal map of the weak-form space on `Δ⁻¹`. With
`E₄ = 1 + 240 q + ⋯`, the principal part of `E₄ Δ⁻¹` is `q⁻¹ + 264`.

## Main results

* `TauCeti.ModularForm.orderTop_laurentQExpansion_inv_discriminant`,
  `TauCeti.ModularForm.laurentQExpansion_inv_discriminant_coeff_neg`: at period `N`, the
  expansion of `Δ⁻¹` begins with `q⁻ᴺ`.
* `TauCeti.ModularForm.laurentQExpansion_one_inv_discriminant_coeff_zero`: its constant term
  at period `1` is `24`.
* `TauCeti.ModularForm.principalPart_inv_discriminant`,
  `TauCeti.ModularForm.weakFormPrincipalMap_inv_discriminant`: the principal part `q⁻¹ + 24`.
* `TauCeti.ModularForm.principalPart_E₄_mul_inv_discriminant`: the principal part `q⁻¹ + 264`
  of `E₄ Δ⁻¹`.

## References

* J.-P. Serre, *A Course in Arithmetic*, VII.4.
-/

public noncomputable section

open UpperHalfPlane ModularForm TauCeti.UpperHalfPlane HahnSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N]

private theorem analyticAt_cuspFunction_natCast_discriminant :
    AnalyticAt ℂ (cuspFunction N discriminant) 0 := by
  simpa only [CuspForm.coe_discriminant] using
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
      (Nat.cast_pos.mpr (NeZero.pos N)) (by rw [Subgroup.strictPeriods_SL2Z]; exact ⟨N, by simp⟩)

private theorem orderTop_laurentQExpansion_discriminant :
    (laurentQExpansion N discriminant).orderTop = (N : ℤ) := by
  simpa using orderTop_laurentQExpansion_discriminant_pow (N := N) 1

/-- The Laurent expansions of `Δ` and `Δ⁻¹` at period `N` are inverse. -/
theorem laurentQExpansion_discriminant_mul_inv :
    laurentQExpansion N discriminant * laurentQExpansion N discriminant⁻¹ = 1 := by
  have hne : laurentQExpansion N discriminant ≠ 0 := by
    intro h
    have := orderTop_laurentQExpansion_discriminant (N := N)
    rw [h, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  rw [laurentQExpansion_inv analyticAt_cuspFunction_natCast_discriminant.meromorphicAt,
    mul_inv_cancel₀ hne]

/-- **`Δ⁻¹` has a pole of order `N` at period `N`.** -/
theorem orderTop_laurentQExpansion_inv_discriminant :
    (laurentQExpansion N discriminant⁻¹).orderTop = (-(N : ℤ) : ℤ) := by
  have h := HahnSeries.orderTop_mul (laurentQExpansion N discriminant)
    (laurentQExpansion N discriminant⁻¹)
  rw [laurentQExpansion_discriminant_mul_inv, HahnSeries.orderTop_one,
    orderTop_laurentQExpansion_discriminant] at h
  generalize (laurentQExpansion N discriminant⁻¹).orderTop = t at h ⊢
  induction t using WithTop.recTopCoe with
  | top => exact absurd h (by simp)
  | coe t =>
    have : (0 : ℤ) = N + t := by exact_mod_cast h
    rw [show t = -(N : ℤ) by omega]

private theorem laurentQExpansion_discriminant_mem_lattice :
    laurentQExpansion N discriminant ∈ TauCeti.LaurentSeries.lattice ℂ ℂ N :=
  TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.mpr
    (orderTop_laurentQExpansion_discriminant (N := N)).ge

private theorem laurentQExpansion_inv_discriminant_mem_lattice :
    laurentQExpansion N discriminant⁻¹ ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-(N : ℤ)) :=
  TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.mpr
    (orderTop_laurentQExpansion_inv_discriminant (N := N)).ge

private theorem laurentQExpansion_discriminant_coeff (n : ℕ) :
    (laurentQExpansion N discriminant).coeff n = (qExpansion N discriminant).coeff n := by
  rw [laurentQExpansion_of_analyticAt analyticAt_cuspFunction_natCast_discriminant,
    PowerSeries.coeff_coe]
  simp

/-- **The expansion of `Δ⁻¹` begins with `q⁻ᴺ`**: its coefficient of `q⁻ᴺ` at period `N` is `1`. -/
theorem laurentQExpansion_inv_discriminant_coeff_neg :
    (laurentQExpansion N discriminant⁻¹).coeff (-(N : ℤ)) = 1 := by
  have h := TauCeti.LaurentSeries.coeff_mul_of_mem_lattice
    (laurentQExpansion_discriminant_mem_lattice (N := N))
    (laurentQExpansion_inv_discriminant_mem_lattice (N := N))
  rw [add_neg_cancel, laurentQExpansion_discriminant_mul_inv, HahnSeries.coeff_one,
    laurentQExpansion_discriminant_coeff, qExpansion_natCast_discriminant_coeff_self,
    one_mul] at h
  simpa using h.symm

/-- A series in `U_{-1}` with coefficient `1` at `X⁻¹` is `X⁻¹` plus a power series. -/
private theorem sub_single_mem_lattice_zero {L : LaurentSeries ℂ}
    (hL : L ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-1)) (hL1 : L.coeff (-1) = 1) :
    L - single (-1) 1 ∈ TauCeti.LaurentSeries.lattice ℂ ℂ 0 := by
  rw [TauCeti.LaurentSeries.mem_lattice_iff]
  intro n hn
  rw [HahnSeries.coeff_sub]
  rcases lt_or_eq_of_le (show n ≤ -1 by omega) with h | rfl
  · rw [HahnSeries.coeff_single_of_ne h.ne, sub_zero]
    exact (TauCeti.LaurentSeries.mem_lattice_iff.mp hL) n h
  · rw [HahnSeries.coeff_single_same, hL1, sub_self]

/-- For `D ∈ U_c` and `L = X⁻¹ + (power series)`, the coefficient of `Xᶜ` in `D L` is
`D_{c+1} + D_c L_0`. -/
private theorem coeff_mul_of_mem_lattice_of_coeff_neg_one {c : ℤ} {D L : LaurentSeries ℂ}
    (hD : D ∈ TauCeti.LaurentSeries.lattice ℂ ℂ c)
    (hL : L ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-1)) (hL1 : L.coeff (-1) = 1) :
    (D * L).coeff c = D.coeff (c + 1) + D.coeff c * L.coeff 0 := by
  have hR := sub_single_mem_lattice_zero hL hL1
  have e : D * L = D * single (-1) 1 + D * (L - single (-1) 1) := by ring
  have hA : (D * single (-1) (1 : ℂ)).coeff (c + 1 + -1) = D.coeff (c + 1) * 1 :=
    HahnSeries.coeff_mul_single_add
  have hB := TauCeti.LaurentSeries.coeff_mul_of_mem_lattice hD hR
  rw [show c + 1 + -1 = c by ring, mul_one] at hA
  rw [add_zero] at hB
  rw [e, HahnSeries.coeff_add, hA, hB, HahnSeries.coeff_sub,
    HahnSeries.coeff_single_of_ne (by norm_num : (0 : ℤ) ≠ -1), sub_zero]

/-- **The constant term of `Δ⁻¹` at period `1` is `24`.** -/
theorem laurentQExpansion_one_inv_discriminant_coeff_zero :
    (laurentQExpansion 1 discriminant⁻¹).coeff 0 = 24 := by
  have hL : laurentQExpansion 1 discriminant⁻¹ ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-1) := by
    simpa using laurentQExpansion_inv_discriminant_mem_lattice (N := 1)
  have hL1 : (laurentQExpansion 1 discriminant⁻¹).coeff (-1) = 1 := by
    simpa using laurentQExpansion_inv_discriminant_coeff_neg (N := 1)
  have hD : laurentQExpansion 1 discriminant ∈ TauCeti.LaurentSeries.lattice ℂ ℂ 1 := by
    simpa using laurentQExpansion_discriminant_mem_lattice (N := 1)
  have h := coeff_mul_of_mem_lattice_of_coeff_neg_one hD hL hL1
  have hDL : laurentQExpansion 1 discriminant * laurentQExpansion 1 discriminant⁻¹ = 1 := by
    simpa using laurentQExpansion_discriminant_mul_inv (N := 1)
  have h2 := laurentQExpansion_discriminant_coeff (N := 1) 2
  have h1 := laurentQExpansion_discriminant_coeff (N := 1) 1
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2
  rw [hDL, show (1 : ℤ) + 1 = 2 by norm_num, h2, h1, discriminant_qExpansion_coeff_two,
    ModularForm.discriminant_qExpansion_coeff_one, HahnSeries.coeff_one] at h
  norm_num at h
  linear_combination -h

/-- Below `q⁻¹` the expansion of `Δ⁻¹` at period `1` vanishes. -/
private theorem laurentQExpansion_one_inv_discriminant_coeff_of_lt {n : ℤ} (hn : n < -1) :
    (laurentQExpansion 1 discriminant⁻¹).coeff n = 0 := by
  simpa using (TauCeti.LaurentSeries.mem_lattice_iff.mp
    (laurentQExpansion_inv_discriminant_mem_lattice (N := 1))) n (by simpa using hn)

/-- **The principal part of `Δ⁻¹`** at period `1` is `q⁻¹ + 24`. -/
theorem principalPart_inv_discriminant :
    principalPart 1 discriminant⁻¹ = Finsupp.single 1 1 + Finsupp.single 0 24 := by
  ext n
  rw [principalPart_apply]
  rcases n with _ | _ | n
  · simpa using laurentQExpansion_one_inv_discriminant_coeff_zero
  · simpa using laurentQExpansion_inv_discriminant_coeff_neg (N := 1)
  · rw [laurentQExpansion_one_inv_discriminant_coeff_of_lt (by omega)]
    simp

/-- **The principal map of the weak forms of weight `-12` on `SL(2, ℤ)` sends `Δ⁻¹` to
`q⁻¹ + 24`.** -/
theorem weakFormPrincipalMap_inv_discriminant :
    weakFormPrincipalMap ⊤ (-12)
        ⟨discriminant⁻¹, (mem_weakFormCarrier_iff _ _ _).mpr isWeakForm_inv_discriminant⟩ =
      Finsupp.single 1 1 + Finsupp.single 0 24 := by
  rw [← principalPart_inv_discriminant]
  ext n
  rw [weakFormPrincipalMap_apply, principalPart_apply, Subgroup.strictLevel_top, Nat.cast_one]

/-- **The principal part of `E₄ Δ⁻¹`** at period `1` is `q⁻¹ + 264`, from `E₄ = 1 + 240 q + ⋯`. -/
theorem principalPart_E₄_mul_inv_discriminant :
    principalPart 1 (E₄ * discriminant⁻¹) = Finsupp.single 1 1 + Finsupp.single 0 264 := by
  have hE : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hmer : MeromorphicAt (cuspFunction 1 discriminant⁻¹) 0 := by
    simpa using meromorphicAt_cuspFunction_inv
      (analyticAt_cuspFunction_natCast_discriminant (N := 1)).meromorphicAt
  have hL : laurentQExpansion 1 discriminant⁻¹ ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-1) := by
    simpa using laurentQExpansion_inv_discriminant_mem_lattice (N := 1)
  have hL1 : (laurentQExpansion 1 discriminant⁻¹).coeff (-1) = 1 := by
    simpa using laurentQExpansion_inv_discriminant_coeff_neg (N := 1)
  have hP := TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero (qExpansion 1 E₄)
  have hP0 : (qExpansion 1 E₄).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have hprod : laurentQExpansion 1 (E₄ * discriminant⁻¹) =
      (qExpansion 1 E₄ : LaurentSeries ℂ) * laurentQExpansion 1 discriminant⁻¹ := by
    rw [laurentQExpansion_mul hE.meromorphicAt hmer, laurentQExpansion_of_analyticAt hE]
  ext n
  rw [principalPart_apply, hprod]
  rcases n with _ | _ | n
  · have h := coeff_mul_of_mem_lattice_of_coeff_neg_one hP hL hL1
    rw [zero_add, laurentQExpansion_one_inv_discriminant_coeff_zero, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe] at h
    simp only [Nat.cast_zero, neg_zero, h]
    simp [hP0, E₄_qExpansion_coeff_one]
    norm_num
  · have h := TauCeti.LaurentSeries.coeff_mul_of_mem_lattice hP hL
    rw [zero_add, hL1, mul_one, PowerSeries.coeff_coe] at h
    simp [h, hP0]
  · have h := (TauCeti.LaurentSeries.mem_lattice_iff.mp
      (TauCeti.LaurentSeries.mul_mem_lattice hP hL)) (-((n + 2 : ℕ) : ℤ)) (by omega)
    rw [h]
    simp

end TauCeti.ModularForm
