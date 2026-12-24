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
import TauCeti.RingTheory.HahnSeries.Multiplication
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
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

For every `m`, the expansion of `Δ⁻ᵐ = (Δ⁻¹)ᵐ` at period `N` begins with `q⁻ᵐᴺ`, so its principal
part at period `1` is supported in degrees `-m, …, 0`, with leading coefficient `1`. With
`τ(3) = 252` the coefficient of `q` in `Δ⁻¹` is `324`, and the principal part of `Δ⁻²` is
`q⁻² + 48 q⁻¹ + 1224`, the value of the principal map of the weak forms of weight `-24`.

The principal coefficients of every `Δ⁻ᵐ` are given by a finite formula. Write `Δ = q U` with
`U = (qExpansion 1 Δ).divXPowOrder = 1 - 24 q + 252 q² + ⋯`. Then `Δ⁻ᵐ = q⁻ᵐ U⁻ᵐ`, so the
coefficient of `q⁻ʲ` is the coefficient of `q^(m - j)` in `U⁻ᵐ`. It depends only on
`τ(1), …, τ(m - j + 1)` (the truncation results `PowerSeries.trunc_inv_eq_of_trunc_eq` and
`PowerSeries.trunc_pow_eq_of_trunc_eq`), and the coefficients of `U⁻¹` follow the triangular
recurrence `PowerSeries.coeff_inv` coming from `Δ · Δ⁻¹ = 1`. From
`U⁻¹ = 1 + 24 q + 324 q² + ⋯`, the negative part of `Δ⁻³` is `q⁻³ + 72 q⁻² + 2700 q⁻¹`. With
`τ(4) = -1472`, which `TauCeti.ModularForm.discriminant_qExpansion_coeff_four` derives from the
Hecke recurrence, the recurrence gives the coefficient `3200` of `q²` in `Δ⁻¹`, and the constant
term of `Δ⁻³`, which needs exactly `τ(1), …, τ(4)`, is `70080`.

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
* `TauCeti.ModularForm.laurentQExpansion_inv_discriminant_pow_coeff_of_lt`,
  `TauCeti.ModularForm.laurentQExpansion_inv_discriminant_pow_coeff_neg`,
  `TauCeti.ModularForm.orderTop_laurentQExpansion_inv_discriminant_pow`: `Δ⁻ᵐ` begins with
  `q⁻ᵐᴺ`.
* `TauCeti.ModularForm.principalPart_inv_discriminant_pow_of_lt`,
  `TauCeti.ModularForm.principalPart_inv_discriminant_pow_self`: its principal part is finite, with
  leading coefficient `1`.
* `TauCeti.ModularForm.laurentQExpansion_one_inv_discriminant_coeff_one`: the coefficient `324`.
* `TauCeti.ModularForm.principalPart_inv_discriminant_sq`,
  `TauCeti.ModularForm.weakFormPrincipalMap_inv_discriminant_sq`: the principal part
  `q⁻² + 48 q⁻¹ + 1224` of `Δ⁻²`.
* `TauCeti.ModularForm.laurentQExpansion_one_inv_discriminant_pow_eq`,
  `TauCeti.ModularForm.principalPart_inv_discriminant_pow_eq_coeff`,
  `TauCeti.ModularForm.principalPart_inv_discriminant_pow_eq_of_trunc_eq`: `Δ⁻ᵐ = q⁻ᵐ U⁻ᵐ`, the
  principal coefficients as coefficients of `U⁻ᵐ`, and their dependence on finitely many `τ(n)`.
* `TauCeti.ModularForm.principalPart_inv_discriminant_cube`: the negative part
  `q⁻³ + 72 q⁻² + 2700 q⁻¹` of `Δ⁻³`.
* `TauCeti.ModularForm.laurentQExpansion_one_inv_discriminant_coeff_two`: the coefficient `3200`.
* `TauCeti.ModularForm.principalPart_inv_discriminant_cube_zero`,
  `TauCeti.ModularForm.principalPart_inv_discriminant_cube_eq`,
  `TauCeti.ModularForm.weakFormPrincipalMap_inv_discriminant_cube`: the constant term `70080` and
  the principal part `q⁻³ + 72 q⁻² + 2700 q⁻¹ + 70080` of `Δ⁻³`.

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

/-! ### Powers of `Δ⁻¹` -/

private theorem meromorphicAt_cuspFunction_inv_discriminant :
    MeromorphicAt (cuspFunction N discriminant⁻¹) 0 :=
  meromorphicAt_cuspFunction_inv analyticAt_cuspFunction_natCast_discriminant.meromorphicAt

private theorem laurentQExpansion_inv_discriminant_pow_mem_lattice (m : ℕ) :
    laurentQExpansion N discriminant⁻¹ ^ m ∈
      TauCeti.LaurentSeries.lattice ℂ ℂ ((m : ℤ) * -(N : ℤ)) := by
  induction m with
  | zero =>
    simpa using TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero (1 : PowerSeries ℂ)
  | succ m ih =>
    rw [pow_succ,
      show ((m + 1 : ℕ) : ℤ) * -(N : ℤ) = (m : ℤ) * -(N : ℤ) + -(N : ℤ) by push_cast; ring]
    exact TauCeti.LaurentSeries.mul_mem_lattice ih laurentQExpansion_inv_discriminant_mem_lattice

/-- **The expansion of `Δ⁻ᵐ` begins with `q⁻ᵐᴺ`**: at period `N` its coefficients below `q⁻ᵐᴺ`
vanish. -/
theorem laurentQExpansion_inv_discriminant_pow_coeff_of_lt (m : ℕ) {n : ℤ}
    (hn : n < (m : ℤ) * -(N : ℤ)) : (laurentQExpansion N (discriminant⁻¹ ^ m)).coeff n = 0 := by
  rw [laurentQExpansion_pow meromorphicAt_cuspFunction_inv_discriminant]
  exact (TauCeti.LaurentSeries.mem_lattice_iff.mp
    (laurentQExpansion_inv_discriminant_pow_mem_lattice m)) n hn

/-- **The leading coefficient of `Δ⁻ᵐ` is `1`**: its coefficient of `q⁻ᵐᴺ` at period `N` is `1`. -/
theorem laurentQExpansion_inv_discriminant_pow_coeff_neg (m : ℕ) :
    (laurentQExpansion N (discriminant⁻¹ ^ m)).coeff ((m : ℤ) * -(N : ℤ)) = 1 := by
  rw [laurentQExpansion_pow meromorphicAt_cuspFunction_inv_discriminant]
  induction m with
  | zero => simp [HahnSeries.coeff_one]
  | succ m ih =>
    have h := TauCeti.LaurentSeries.coeff_mul_of_mem_lattice
      (laurentQExpansion_inv_discriminant_pow_mem_lattice (N := N) m)
      (laurentQExpansion_inv_discriminant_mem_lattice (N := N))
    rw [show ((m + 1 : ℕ) : ℤ) * -(N : ℤ) = (m : ℤ) * -(N : ℤ) + -(N : ℤ) by push_cast; ring,
      pow_succ, h, ih, laurentQExpansion_inv_discriminant_coeff_neg, one_mul]

/-- **`Δ⁻ᵐ` has a pole of order `m N` at period `N`.** -/
theorem orderTop_laurentQExpansion_inv_discriminant_pow (m : ℕ) :
    (laurentQExpansion N (discriminant⁻¹ ^ m)).orderTop = ((m : ℤ) * -(N : ℤ) : ℤ) := by
  rw [laurentQExpansion_pow meromorphicAt_cuspFunction_inv_discriminant,
    HahnSeries.orderTop_pow, orderTop_laurentQExpansion_inv_discriminant,
    ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- **The principal part of `Δ⁻ᵐ` is finite**: at period `1` it vanishes in degrees below `q⁻ᵐ`. -/
theorem principalPart_inv_discriminant_pow_of_lt {m n : ℕ} (h : m < n) :
    principalPart 1 (discriminant⁻¹ ^ m) n = 0 := by
  rw [principalPart_apply]
  simpa using laurentQExpansion_inv_discriminant_pow_coeff_of_lt (N := 1) m (n := -(n : ℤ))
    (by push_cast; omega)

/-- The leading principal coefficient of `Δ⁻ᵐ` at period `1` is `1`. -/
theorem principalPart_inv_discriminant_pow_self (m : ℕ) :
    principalPart 1 (discriminant⁻¹ ^ m) m = 1 := by
  rw [principalPart_apply]
  simpa using laurentQExpansion_inv_discriminant_pow_coeff_neg (N := 1) m

/-- `Δ⁻¹ - q⁻¹ - 24` vanishes to order `1` at period `1`. -/
private theorem sub_sub_mem_lattice_one :
    laurentQExpansion 1 discriminant⁻¹ - single (-1) 1 - single 0 24 ∈
      TauCeti.LaurentSeries.lattice ℂ ℂ 1 := by
  rw [TauCeti.LaurentSeries.mem_lattice_iff]
  intro n hn
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub]
  rcases lt_trichotomy n (-1) with h | rfl | h
  · rw [HahnSeries.coeff_single_of_ne h.ne, HahnSeries.coeff_single_of_ne (by omega),
      laurentQExpansion_one_inv_discriminant_coeff_of_lt h, sub_zero, sub_zero]
  · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by norm_num), sub_zero]
    simpa using sub_eq_zero.mpr (laurentQExpansion_inv_discriminant_coeff_neg (N := 1))
  · obtain rfl : n = 0 := by omega
    rw [HahnSeries.coeff_single_of_ne (by norm_num), HahnSeries.coeff_single_same,
      laurentQExpansion_one_inv_discriminant_coeff_zero]
    ring

/-- **The coefficient of `q` in `Δ⁻¹` at period `1` is `324`**, from `τ(2) = -24` and
`τ(3) = 252`. -/
theorem laurentQExpansion_one_inv_discriminant_coeff_one :
    (laurentQExpansion 1 discriminant⁻¹).coeff 1 = 324 := by
  set L := laurentQExpansion 1 discriminant⁻¹ with hLdef
  set D := laurentQExpansion 1 discriminant
  have hD : D ∈ TauCeti.LaurentSeries.lattice ℂ ℂ 1 := by
    simpa using laurentQExpansion_discriminant_mem_lattice (N := 1)
  have hT := sub_sub_mem_lattice_one
  rw [← hLdef] at hT
  have e : D * L = D * single (-1) 1 + D * single 0 24 + D * (L - single (-1) 1 - single 0 24) := by
    ring
  have hDL : D * L = 1 := by simpa using laurentQExpansion_discriminant_mul_inv (N := 1)
  have hA : (D * single (-1) (1 : ℂ)).coeff (3 + -1) = D.coeff 3 * 1 :=
    HahnSeries.coeff_mul_single_add
  have hB : (D * single 0 (24 : ℂ)).coeff (2 + 0) = D.coeff 2 * 24 :=
    HahnSeries.coeff_mul_single_add
  have hC := TauCeti.LaurentSeries.coeff_mul_of_mem_lattice hD hT
  have h1 := laurentQExpansion_discriminant_coeff (N := 1) 1
  have h2 := laurentQExpansion_discriminant_coeff (N := 1) 2
  have h3 := laurentQExpansion_discriminant_coeff (N := 1) 3
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  have hcoeff := congrArg (fun x : LaurentSeries ℂ ↦ x.coeff 2) e
  simp only [hDL, HahnSeries.coeff_add, HahnSeries.coeff_one] at hcoeff
  rw [show (3 : ℤ) + -1 = 2 by norm_num, mul_one] at hA
  rw [add_zero] at hB
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at hC
  rw [hA, hB, hC, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    HahnSeries.coeff_single_of_ne (by norm_num : (1 : ℤ) ≠ -1),
    HahnSeries.coeff_single_of_ne (by norm_num : (1 : ℤ) ≠ 0), h1, h2, h3,
    ModularForm.discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two,
    discriminant_qExpansion_coeff_three] at hcoeff
  norm_num at hcoeff
  linear_combination -hcoeff

/-- `Δ⁻¹ - q⁻¹ - 24 - 324 q` vanishes to order `2` at period `1`. -/
private theorem sub_sub_sub_mem_lattice_two :
    laurentQExpansion 1 discriminant⁻¹ - single (-1) 1 - single 0 24 - single 1 324 ∈
      TauCeti.LaurentSeries.lattice ℂ ℂ 2 := by
  have hT := sub_sub_mem_lattice_one
  rw [TauCeti.LaurentSeries.mem_lattice_iff]
  intro n hn
  rcases lt_or_eq_of_le (show n ≤ 1 by omega) with h | rfl
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne h.ne, sub_zero]
    exact (TauCeti.LaurentSeries.mem_lattice_iff.mp hT) n h
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
      HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by norm_num),
      HahnSeries.coeff_single_of_ne (by norm_num),
      laurentQExpansion_one_inv_discriminant_coeff_one]
    ring

/-- **The principal part of `Δ⁻²`** at period `1` is `q⁻² + 48 q⁻¹ + 1224`. -/
theorem principalPart_inv_discriminant_sq :
    principalPart 1 (discriminant⁻¹ ^ 2) =
      Finsupp.single 2 1 + Finsupp.single 1 48 + Finsupp.single 0 1224 := by
  set L := laurentQExpansion 1 discriminant⁻¹ with hLdef
  set S := L - single (-1) 1 - single 0 24 - single 1 324 with hSdef
  have hS : S ∈ TauCeti.LaurentSeries.lattice ℂ ℂ 2 := sub_sub_sub_mem_lattice_two
  set A : LaurentSeries ℂ := single (-1) 1 + single 0 24 + single 1 324
  have hA : A ∈ TauCeti.LaurentSeries.lattice ℂ ℂ (-1) := by
    refine add_mem (add_mem ?_ ?_) ?_ <;>
      exact TauCeti.LaurentSeries.single_mem_lattice (by norm_num) _
  have hLAS : L = A + S := by simp only [hSdef, A]; ring
  have hsq : laurentQExpansion 1 (discriminant⁻¹ ^ 2) = A * A + (A * S + S * A + S * S) := by
    have hm1 : MeromorphicAt (cuspFunction 1 discriminant⁻¹) 0 := by
      simpa using meromorphicAt_cuspFunction_inv_discriminant (N := 1)
    rw [laurentQExpansion_pow hm1, ← hLdef, hLAS]
    ring
  have hrest : A * S + S * A + S * S ∈ TauCeti.LaurentSeries.lattice ℂ ℂ 1 := by
    have h1 := TauCeti.LaurentSeries.mul_mem_lattice hA hS
    have h2 := TauCeti.LaurentSeries.mul_mem_lattice hS hA
    have h3 := TauCeti.LaurentSeries.mul_mem_lattice hS hS
    norm_num at h1 h2 h3
    exact add_mem (add_mem h1 h2) (TauCeti.LaurentSeries.lattice_antitone (by norm_num) h3)
  ext n
  rw [principalPart_apply, hsq, HahnSeries.coeff_add,
    (TauCeti.LaurentSeries.mem_lattice_iff.mp hrest) (-(n : ℤ)) (by omega), add_zero]
  rcases n with _ | _ | _ | n
  · simp only [A, add_mul, mul_add, single_mul_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single]
    norm_num
  · simp only [A, add_mul, mul_add, single_mul_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single]
    norm_num
  · simp only [A, add_mul, mul_add, single_mul_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single]
    norm_num
  · rw [(TauCeti.LaurentSeries.mem_lattice_iff.mp (TauCeti.LaurentSeries.mul_mem_lattice hA hA))
      _ (by push_cast; omega)]
    simp

/-- **The principal map of the weak forms of weight `-24` on `SL(2, ℤ)` sends `Δ⁻²` to
`q⁻² + 48 q⁻¹ + 1224`.** -/
theorem weakFormPrincipalMap_inv_discriminant_sq :
    weakFormPrincipalMap ⊤ ((2 : ℕ) * -12)
        ⟨discriminant⁻¹ ^ 2, (mem_weakFormCarrier_iff _ _ _).mpr
          (isWeakForm_inv_discriminant.pow 2)⟩ =
      Finsupp.single 2 1 + Finsupp.single 1 48 + Finsupp.single 0 1224 := by
  rw [← principalPart_inv_discriminant_sq]
  ext n
  rw [weakFormPrincipalMap_apply, principalPart_apply, Subgroup.strictLevel_top, Nat.cast_one]

/-! ### A finite formula for the principal parts of `Δ⁻ᵐ` -/

/-- The expansion of `Δ` at period `1` has order `1`. -/
private theorem order_qExpansion_one_discriminant : (qExpansion 1 discriminant).order = 1 := by
  simpa using qExpansion_natCast_discriminant_order (N := 1)

/-- **`Δ = q U`**, where `U = (qExpansion 1 Δ).divXPowOrder = 1 - 24 q + 252 q² + ⋯` has
coefficients `τ(n + 1)`. -/
theorem X_mul_divXPowOrder_qExpansion_discriminant :
    PowerSeries.X * (qExpansion 1 discriminant).divXPowOrder = qExpansion 1 discriminant := by
  simpa [order_qExpansion_one_discriminant] using
    PowerSeries.X_pow_order_mul_divXPowOrder (f := qExpansion 1 discriminant)

/-- The series `U` has constant coefficient `τ(1) = 1`. -/
theorem constantCoeff_divXPowOrder_qExpansion_discriminant :
    PowerSeries.constantCoeff (qExpansion 1 discriminant).divXPowOrder = 1 := by
  rw [PowerSeries.constantCoeff_divXPowOrder, order_qExpansion_one_discriminant]
  simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- **`Δ⁻¹ = q⁻¹ U⁻¹`** at period `1`. The coefficients of `U⁻¹` are given by the triangular
recurrence of `PowerSeries.coeff_inv`, which is `Δ · Δ⁻¹ = 1`. -/
theorem laurentQExpansion_one_inv_discriminant_eq :
    laurentQExpansion 1 discriminant⁻¹ =
      single (-1) 1 * (((qExpansion 1 discriminant).divXPowOrder⁻¹ : PowerSeries ℂ) :
        LaurentSeries ℂ) := by
  set U := (qExpansion 1 discriminant).divXPowOrder
  have hU : PowerSeries.constantCoeff U ≠ 0 := by
    rw [constantCoeff_divXPowOrder_qExpansion_discriminant]
    exact one_ne_zero
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa using analyticAt_cuspFunction_natCast_discriminant (N := 1)
  have hD : laurentQExpansion 1 discriminant = single 1 1 * (U : LaurentSeries ℂ) := by
    rw [laurentQExpansion_of_analyticAt hΔ, ← X_mul_divXPowOrder_qExpansion_discriminant, map_mul,
      HahnSeries.ofPowerSeries_X]
  have hinv : ((U : LaurentSeries ℂ))⁻¹ = ((U⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, PowerSeries.mul_inv_cancel U hU, map_one]
  rw [laurentQExpansion_inv hΔ.meromorphicAt, hD, mul_inv, inv_single, inv_one, hinv]

/-- **`Δ⁻ᵐ = q⁻ᵐ U⁻ᵐ`** at period `1`. -/
theorem laurentQExpansion_one_inv_discriminant_pow_eq (m : ℕ) :
    laurentQExpansion 1 (discriminant⁻¹ ^ m) =
      single (-(m : ℤ)) 1 * (((qExpansion 1 discriminant).divXPowOrder⁻¹ ^ m : PowerSeries ℂ) :
        LaurentSeries ℂ) := by
  have hm1 : MeromorphicAt (cuspFunction 1 discriminant⁻¹) 0 := by
    simpa using meromorphicAt_cuspFunction_inv_discriminant (N := 1)
  rw [laurentQExpansion_pow hm1, laurentQExpansion_one_inv_discriminant_eq, mul_pow, single_pow,
    one_pow, map_pow, smul_neg, nsmul_one]

/-- **The principal coefficients of `Δ⁻ᵐ`**: at period `1`, the coefficient of `q⁻ʲ`, `j ≤ m`, is
the coefficient of `q^(m - j)` in `U⁻ᵐ`. -/
theorem principalPart_inv_discriminant_pow_eq_coeff {m j : ℕ} (hj : j ≤ m) :
    principalPart 1 (discriminant⁻¹ ^ m) j =
      PowerSeries.coeff (m - j) ((qExpansion 1 discriminant).divXPowOrder⁻¹ ^ m) := by
  rw [principalPart_apply, laurentQExpansion_one_inv_discriminant_pow_eq]
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ))
    (x := (((qExpansion 1 discriminant).divXPowOrder⁻¹ ^ m : PowerSeries ℂ) : LaurentSeries ℂ))
    (a := ((m - j : ℕ) : ℤ)) (b := -(m : ℤ))
  rw [show ((m - j : ℕ) : ℤ) + -(m : ℤ) = -(j : ℤ) by omega, one_mul, PowerSeries.coeff_coe] at h
  rw [h]
  simp

/-- **Truncation.** The coefficient of `q⁻ʲ` in the principal part of `Δ⁻ᵐ` only depends on the
truncation of `U` below `q^(m - j + 1)`, that is on `τ(1), …, τ(m - j + 1)`. -/
theorem principalPart_inv_discriminant_pow_eq_of_trunc_eq {m j : ℕ} (hj : j ≤ m)
    {V : PowerSeries ℂ}
    (hV : PowerSeries.trunc (m - j + 1) V =
      PowerSeries.trunc (m - j + 1) (qExpansion 1 discriminant).divXPowOrder) :
    principalPart 1 (discriminant⁻¹ ^ m) j = PowerSeries.coeff (m - j) (V⁻¹ ^ m) := by
  rw [principalPart_inv_discriminant_pow_eq_coeff hj]
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m - j))
    (PowerSeries.trunc_pow_eq_of_trunc_eq (PowerSeries.trunc_inv_eq_of_trunc_eq hV) m)
  simp only [PowerSeries.coeff_trunc, show m - j < m - j + 1 by omega, ite_true] at h
  exact h.symm

/-- The coefficients of `U⁻¹` are the coefficients of `q Δ⁻¹`. -/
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

/-- `U⁻¹ = 1 + 24 q + 324 q² + ⋯`, from the coefficients of `Δ⁻¹`. -/
private theorem trunc_divXPowOrder_inv :
    PowerSeries.trunc 3 ((qExpansion 1 discriminant).divXPowOrder⁻¹) =
      PowerSeries.trunc 3 (PowerSeries.mk fun n ↦
        if n = 0 then (1 : ℂ) else if n = 1 then 24 else if n = 2 then 324 else 0) := by
  rw [PowerSeries.trunc_eq_trunc_iff]
  intro n hn
  rw [coeff_divXPowOrder_inv, PowerSeries.coeff_mk]
  interval_cases n
  · simpa using laurentQExpansion_inv_discriminant_coeff_neg (N := 1)
  · simpa using laurentQExpansion_one_inv_discriminant_coeff_zero
  · simpa using laurentQExpansion_one_inv_discriminant_coeff_one

/-- **The negative part of `Δ⁻³`** at period `1`: its principal coefficients of `q⁻³`, `q⁻²`,
`q⁻¹` are `1`, `72` and `2700`. -/
theorem principalPart_inv_discriminant_cube :
    principalPart 1 (discriminant⁻¹ ^ 3) 3 = 1 ∧ principalPart 1 (discriminant⁻¹ ^ 3) 2 = 72 ∧
      principalPart 1 (discriminant⁻¹ ^ 3) 1 = 2700 := by
  set W : PowerSeries ℂ := PowerSeries.mk fun n ↦
    if n = 0 then (1 : ℂ) else if n = 1 then 24 else if n = 2 then 324 else 0
  have hW (k : ℕ) (hk : k < 3) :
      PowerSeries.coeff k ((qExpansion 1 discriminant).divXPowOrder⁻¹ ^ 3) =
        PowerSeries.coeff k (W ^ 3) := by
    have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff k)
      (PowerSeries.trunc_pow_eq_of_trunc_eq trunc_divXPowOrder_inv 3)
    simpa only [PowerSeries.coeff_trunc, hk, ite_true] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [principalPart_inv_discriminant_pow_eq_coeff le_rfl, hW _ (by norm_num)]
    simp [W, pow_succ, PowerSeries.coeff_mul]
  · rw [principalPart_inv_discriminant_pow_eq_coeff (by norm_num), hW _ (by norm_num)]
    simp [W, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    norm_num
  · rw [principalPart_inv_discriminant_pow_eq_coeff (by norm_num), hW _ (by norm_num)]
    simp [W, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    norm_num

/-! ### The constant term of `Δ⁻³` -/

/-- The coefficients of `U` are `τ(n + 1)`. -/
private theorem coeff_divXPowOrder_qExpansion_discriminant (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 discriminant).divXPowOrder =
      (qExpansion 1 discriminant).coeff (n + 1) := by
  rw [PowerSeries.coeff_divXPowOrder, order_qExpansion_one_discriminant]
  rfl

/-- The coefficients of `U⁻¹` below `q³` are `1, 24, 324`. -/
private theorem coeff_divXPowOrder_inv_of_lt {k : ℕ} (hk : k < 3) :
    PowerSeries.coeff k ((qExpansion 1 discriminant).divXPowOrder⁻¹) =
      if k = 0 then 1 else if k = 1 then 24 else if k = 2 then 324 else 0 := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) trunc_divXPowOrder_inv
  simpa only [PowerSeries.coeff_trunc, hk, ite_true, PowerSeries.coeff_mk] using h

/-- **The coefficient of `q³` in `U⁻¹` is `3200`**, from the recurrence `U U⁻¹ = 1` and
`τ(4) = -1472`. Equivalently, the coefficient of `q²` in `Δ⁻¹` is `3200`. -/
private theorem coeff_three_divXPowOrder_inv :
    PowerSeries.coeff 3 ((qExpansion 1 discriminant).divXPowOrder⁻¹) = 3200 := by
  have hU : PowerSeries.constantCoeff (qExpansion 1 discriminant).divXPowOrder ≠ 0 := by
    rw [constantCoeff_divXPowOrder_qExpansion_discriminant]
    exact one_ne_zero
  have h := congrArg (PowerSeries.coeff 3)
    (PowerSeries.mul_inv_cancel (qExpansion 1 discriminant).divXPowOrder hU)
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_one, zero_add, Nat.reduceAdd] at h
  simp only [coeff_divXPowOrder_qExpansion_discriminant,
    coeff_divXPowOrder_inv_of_lt (show (0 : ℕ) < 3 by norm_num),
    coeff_divXPowOrder_inv_of_lt (show (1 : ℕ) < 3 by norm_num),
    coeff_divXPowOrder_inv_of_lt (show (2 : ℕ) < 3 by norm_num)] at h
  norm_num [ModularForm.discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two,
    discriminant_qExpansion_coeff_three, discriminant_qExpansion_coeff_four] at h
  linear_combination h

/-- **The coefficient of `q²` in `Δ⁻¹` at period `1` is `3200`.** -/
theorem laurentQExpansion_one_inv_discriminant_coeff_two :
    (laurentQExpansion 1 discriminant⁻¹).coeff 2 = 3200 := by
  simpa using (coeff_divXPowOrder_inv 3).symm.trans coeff_three_divXPowOrder_inv

/-- **The constant term of `Δ⁻³`** at period `1` is `70080`. It needs exactly `τ(1), …, τ(4)`:
by `principalPart_inv_discriminant_pow_eq_of_trunc_eq` it is the coefficient of `q³` in `U⁻³`,
which only depends on `trunc 4 U`. -/
theorem principalPart_inv_discriminant_cube_zero :
    principalPart 1 (discriminant⁻¹ ^ 3) 0 = 70080 := by
  set W : PowerSeries ℂ := PowerSeries.mk fun n ↦
    if n = 0 then (1 : ℂ) else if n = 1 then 24 else if n = 2 then 324 else if n = 3 then 3200
      else 0
  have htr : PowerSeries.trunc 4 ((qExpansion 1 discriminant).divXPowOrder⁻¹) =
      PowerSeries.trunc 4 W := by
    rw [PowerSeries.trunc_eq_trunc_iff]
    intro n hn
    interval_cases n
    · rw [coeff_divXPowOrder_inv_of_lt (by norm_num)]
      simp [W]
    · rw [coeff_divXPowOrder_inv_of_lt (by norm_num)]
      simp [W]
    · rw [coeff_divXPowOrder_inv_of_lt (by norm_num)]
      simp [W]
    · rw [coeff_three_divXPowOrder_inv]
      simp [W]
  have hW : PowerSeries.coeff 3 ((qExpansion 1 discriminant).divXPowOrder⁻¹ ^ 3) =
      PowerSeries.coeff 3 (W ^ 3) := by
    have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff 3)
      (PowerSeries.trunc_pow_eq_of_trunc_eq htr 3)
    simpa only [PowerSeries.coeff_trunc, show (3 : ℕ) < 4 by norm_num, ite_true] using h
  rw [principalPart_inv_discriminant_pow_eq_coeff (by norm_num), hW]
  simp [W, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  norm_num

/-- **The principal part of `Δ⁻³`** at period `1` is `q⁻³ + 72 q⁻² + 2700 q⁻¹ + 70080`. -/
theorem principalPart_inv_discriminant_cube_eq :
    principalPart 1 (discriminant⁻¹ ^ 3) = Finsupp.single 3 1 + Finsupp.single 2 72 +
      Finsupp.single 1 2700 + Finsupp.single 0 70080 := by
  obtain ⟨h3, h2, h1⟩ := principalPart_inv_discriminant_cube
  ext n
  rcases n with _ | _ | _ | _ | n
  · simpa using principalPart_inv_discriminant_cube_zero
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · rw [principalPart_inv_discriminant_pow_of_lt (by omega)]
    simp

/-- **The principal map of the weak forms of weight `-36` on `SL(2, ℤ)` sends `Δ⁻³` to
`q⁻³ + 72 q⁻² + 2700 q⁻¹ + 70080`.** -/
theorem weakFormPrincipalMap_inv_discriminant_cube :
    weakFormPrincipalMap ⊤ ((3 : ℕ) * -12)
        ⟨discriminant⁻¹ ^ 3, (mem_weakFormCarrier_iff _ _ _).mpr
          (isWeakForm_inv_discriminant.pow 3)⟩ =
      Finsupp.single 3 1 + Finsupp.single 2 72 + Finsupp.single 1 2700 +
        Finsupp.single 0 70080 := by
  rw [← principalPart_inv_discriminant_cube_eq]
  ext n
  rw [weakFormPrincipalMap_apply, principalPart_apply, Subgroup.strictLevel_top, Nat.cast_one]

end TauCeti.ModularForm
