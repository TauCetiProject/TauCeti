/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.SelbergSieve.RemainderMass
public import TauCeti.NumberTheory.SelbergSieve.UnitWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Level of distribution of a sieve family

A family `F : ℝ → BoundingSieve` of bounding sieves has *level of distribution* `θ`
(`TauCeti.HasSieveLevel F θ`) when `θ > 0`, the approximate mass `(F x).totalMass` is nonnegative
for every `x ≥ 2`, and for every logarithmic saving `A > 0` there exist `B > 0`, `C > 0`, and
`x₀ ≥ 2` such that
`(F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A`
for all `x ≥ x₀`.

The order of quantifiers is essential: the family `F` and level `θ` are fixed before `A` is chosen,
and `B`, `C`, `x₀` may depend on `F`, `θ`, and `A` but not on `x`. Because
`BoundingSieve.remainderMass` sums absolute remainders `|(F x).rem d|` over positive divisors
`d < D` of `(F x).prodPrimes` without assuming `(F x).rem 1 = 0`, the predicate retains the
mass-normalization error at `d = 1` and allows no signed cancellation between remainders.

## Main definitions

* `TauCeti.HasSieveLevel F θ`: the level-of-distribution predicate for a family
  `F : ℝ → BoundingSieve` at exponent `θ : ℝ`.

## Main results

* `BoundingSieve.remainderMass_le_ceil_sub_one_mul` and
  `BoundingSieve.remainderMass_le_mul_of_abs_rem_le`: bounding the truncated remainder mass from
  uniform bounds on individual divisor remainders.
* `BoundingSieve.abs_rem_unitWeight_Ioc_le`: on any shifted integer interval `(n, n + ⌊x⌋]`, the
  unit-weight sieve with approximate mass `x ≥ 0` has `|R_d| ≤ 1` for every `d : ℕ`.
* `TauCeti.hasSieveLevel_iff`, `TauCeti.hasSieveLevel_iff_eventually`, and
  `TauCeti.hasSieveLevel_iff_exists_isBigO`: characterizations via explicit quantifiers,
  eventual inequalities, and `Asymptotics.IsBigO`.
* `TauCeti.HasSieveLevel.mono`: monotonicity down to any strictly positive `η ≤ θ`.
* `TauCeti.HasSieveLevel.bound_of_lt` and `TauCeti.HasSieveLevel.isBigO_rpow_of_lt`: at any
  strictly smaller exponent `η < θ`, the logarithmic cutoff loss `(Real.log x) ^ B` disappears.
* `TauCeti.HasSieveLevel.exists_errSum_le` and `TauCeti.HasSieveLevel.exists_errSum_rpow_le`:
  uniform error-sum bounds for bounded truncated sieve coefficients.
* `TauCeti.HasSieveLevel.of_remainderMass_le`,
  `TauCeti.HasSieveLevel.of_dvd_prodPrimes_of_abs_rem_le`, `TauCeti.hasSieveLevel_congr_eventually`,
  `TauCeti.hasSieveLevel_of_rem_eq_zero`, and
  `TauCeti.not_hasSieveLevel_of_eventually_pos_rem_one`: comparison, congruence, exact families,
  and the `d = 1` normalization obstruction.
* `TauCeti.hasSieveLevel_of_remainderMass_le_rpow`, `TauCeti.hasSieveLevel_one_of_abs_rem_le`,
  `TauCeti.hasSieveLevel_of_power_saving`, and `TauCeti.hasSieveLevel_unitWeight_Ioc_one`:
  polynomial and power-saving remainder criteria, together with level `1` for shifted unit-weight
  interval sieves.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 12, Section 12.1 and Section 12.2:
  level of distribution of a sieve family and the remainder sum `R(x, y)`.
-/

public section

open Filter Finset
open scoped Asymptotics

namespace BoundingSieve

/-- The truncated remainder mass vanishes when every divisor below the cutoff has zero remainder. -/
theorem remainderMass_eq_zero_of_rem_eq_zero (s : BoundingSieve) (D : ℝ)
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → s.rem d = 0) :
    s.remainderMass D = 0 := by
  rw [remainderMass_def]
  refine sum_eq_zero fun d hd ↦ ?_
  obtain ⟨hd, hdD⟩ := mem_filter.1 hd
  rw [hrem d (Nat.dvd_of_mem_divisors hd) hdD, abs_zero]

/-- If every divisor remainder strictly below `D` has modulus at most `K`, then the truncated
remainder mass is at most `(⌈D⌉₊ - 1) * K`. No sign hypothesis on `D` or `K` is needed. -/
theorem remainderMass_le_ceil_sub_one_mul (s : BoundingSieve) {D K : ℝ}
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |s.rem d| ≤ K) :
    s.remainderMass D ≤ ((⌈D⌉₊ - 1 : ℕ) : ℝ) * K := by
  by_cases hD : D ≤ 1
  · have hceil : ⌈D⌉₊ ≤ 1 := Nat.ceil_le.2 (by simpa using hD)
    rw [s.remainderMass_eq_zero_of_le_one hD, Nat.sub_eq_zero_of_le hceil, Nat.cast_zero, zero_mul]
  · push Not at hD
    have hK : 0 ≤ K := (abs_nonneg _).trans (hrem 1 (one_dvd _) (by simpa using hD))
    have hsub : s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) ⊆ Finset.Ico 1 ⌈D⌉₊ := by
      intro d hd
      obtain ⟨hd, hdD⟩ := mem_filter.1 hd
      exact mem_Ico.2 ⟨Nat.pos_of_mem_divisors hd, Nat.lt_ceil.2 hdD⟩
    rw [remainderMass_def]
    calc
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |s.rem d|
          ≤ ∑ _d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), K :=
            sum_le_sum fun d hd ↦ by
              obtain ⟨hd, hdD⟩ := mem_filter.1 hd
              exact hrem d (Nat.dvd_of_mem_divisors hd) hdD
      _ = (#(s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)) : ℝ) * K := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (#(Finset.Ico 1 ⌈D⌉₊) : ℝ) * K :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hsub)) hK
      _ = ((⌈D⌉₊ - 1 : ℕ) : ℝ) * K := by rw [Nat.card_Ico]

/-- If `0 ≤ D`, `0 ≤ K`, and `|s.rem d| ≤ K` for every divisor `d < D` of `s.prodPrimes`, then
`s.remainderMass D ≤ K * D`. -/
theorem remainderMass_le_mul_of_abs_rem_le (s : BoundingSieve) {D K : ℝ} (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |s.rem d| ≤ K) :
    s.remainderMass D ≤ K * D := by
  have hceil : ((⌈D⌉₊ - 1 : ℕ) : ℝ) ≤ D := by
    rcases Nat.eq_zero_or_pos ⌈D⌉₊ with h0 | hpos
    · simpa [h0] using hD
    · rw [Nat.cast_sub hpos, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hD]
  exact (s.remainderMass_le_ceil_sub_one_mul hrem).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hceil hK)

/-- The number of multiples of `d > 0` in the interval `(n, n + m]` is `(n + m) / d - n / d`. -/
private theorem card_filter_Ioc_dvd (n m : ℕ) {d : ℕ} (hd : 0 < d) :
    #((Finset.Ioc n (n + m)).filter (d ∣ ·)) = (n + m) / d - n / d := by
  rw [← Nat.card_Ioc]
  symm
  refine card_bij (fun k _ ↦ k * d) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ mul_right_cancel₀ hd.ne' h)
    fun a ha ↦ ?_
  · obtain ⟨hnk, hkm⟩ := mem_Ioc.1 hk
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨(Nat.div_lt_iff_lt_mul hd).1 hnk,
      (Nat.le_div_iff_mul_le hd).1 hkm⟩, dvd_mul_left d k⟩
  · obtain ⟨haI, ⟨k, rfl⟩⟩ := mem_filter.1 ha
    obtain ⟨hnl, hlu⟩ := mem_Ioc.1 haI
    rw [mul_comm] at hnl hlu
    exact ⟨k, mem_Ioc.2 ⟨(Nat.div_lt_iff_lt_mul hd).2 hnl,
      (Nat.le_div_iff_mul_le hd).2 hlu⟩, mul_comm k d⟩

/-- On a shifted integer interval `(n, n + ⌊x⌋]` with `0 ≤ x`, the unit-weight sieve with
approximate mass `x` has remainder at most `1` in absolute value for every `d : ℕ`. -/
theorem abs_rem_unitWeight_Ioc_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {P : ℕ} (hP : Squarefree P)
    (d : ℕ) :
    |(unitWeight (Finset.Ioc n (n + ⌊x⌋₊)) P hP x).rem d| ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [rem_unitWeight, Nat.cast_zero, div_zero, sub_zero]
    have hempty : (Finset.Ioc n (n + ⌊x⌋₊)).filter (0 ∣ ·) = ∅ :=
      filter_eq_empty_iff.2 fun m hm h0 ↦ by
        obtain ⟨hnm, _⟩ := mem_Ioc.1 hm
        have := zero_dvd_iff.1 h0
        omega
    rw [hempty]
    simp
  · have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd0
    rw [rem_unitWeight, card_filter_Ioc_dvd n ⌊x⌋₊ hd0]
    have hdiv : (n + ⌊x⌋₊) / d - n / d = ⌊x⌋₊ / d + if d ≤ n % d + ⌊x⌋₊ % d then 1 else 0 := by
      rw [Nat.add_div hd0, add_assoc, Nat.add_sub_cancel_left]
    have hlow : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / d := by
      rw [le_div_iff₀ hdR]
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d) (Nat.floor_le hx)
    have hhigh : x / d < ((⌊x⌋₊ / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hdR]
      have hnat : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / d + 1) * d := by
        have := Nat.div_add_mod ⌊x⌋₊ d
        have := Nat.mod_lt ⌊x⌋₊ hd0
        nlinarith
      calc
        x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (((⌊x⌋₊ / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (((⌊x⌋₊ / d : ℕ) : ℝ) + 1) * d := by push_cast; rfl
    rw [hdiv]
    split_ifs
    · push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [add_zero]
      exact abs_le.2 ⟨by linarith, by linarith⟩

end BoundingSieve

namespace TauCeti

variable {F G : ℝ → BoundingSieve} {θ η : ℝ}

/-- **Level of distribution of a sieve family.** A family `F : ℝ → BoundingSieve` has level of
distribution `θ` if `0 < θ`, `(F x).totalMass ≥ 0` for every `x ≥ 2`, and for every logarithmic
saving `A > 0` there exist `B > 0`, `C > 0`, and `x₀ ≥ 2` such that
`(F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A`
for all `x ≥ x₀`. -/
structure HasSieveLevel (F : ℝ → BoundingSieve) (θ : ℝ) : Prop where
  /-- The level of distribution exponent is strictly positive. -/
  pos : 0 < θ
  /-- The approximate mass is nonnegative for all `x ≥ 2`. -/
  totalMass_nonneg : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass
  /-- Uniform logarithmic saving for the truncated remainder mass. -/
  bound : ∀ A : ℝ, 0 < A →
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀,
      (F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A

/-- Characterization of `HasSieveLevel` as the explicit quantified family estimate together with
its positivity conditions. -/
theorem hasSieveLevel_iff :
    HasSieveLevel F θ ↔
      0 < θ ∧ (∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass) ∧
        ∀ A : ℝ, 0 < A →
          ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀,
            (F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A :=
  ⟨fun h ↦ ⟨h.pos, h.totalMass_nonneg, h.bound⟩, fun ⟨hθ, hX, hb⟩ ↦ ⟨hθ, hX, hb⟩⟩

/-- No family has a nonpositive level of distribution. -/
theorem not_hasSieveLevel_of_nonpos (hθ : θ ≤ 0) : ¬HasSieveLevel F θ :=
  fun h ↦ not_lt_of_ge hθ h.pos

/-- Monotonicity of the level of distribution: any strictly positive `η ≤ θ` is also a level of
distribution. -/
theorem HasSieveLevel.mono (h : HasSieveLevel F θ) (hη : 0 < η) (hηθ : η ≤ θ) :
    HasSieveLevel F η where
  pos := hη
  totalMass_nonneg := h.totalMass_nonneg
  bound A hA := by
    obtain ⟨B, hB, C, hC, x₀, hx₀, hb⟩ := h.bound A hA
    refine ⟨B, hB, C, hC, x₀, hx₀, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hcut : x ^ η / Real.log x ^ B ≤ x ^ θ / Real.log x ^ B :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 hηθ)
        (Real.rpow_nonneg hlog.le B)
    exact ((F x).remainderMass_mono hcut).trans (hb x hx)

/-- The remainder-mass bound of a sieve family with level `θ` extends to every real exponent
`A : ℝ`, not only `A > 0`. -/
theorem HasSieveLevel.bound_of_real (h : HasSieveLevel F θ) (A : ℝ) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀,
      (F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A := by
  obtain ⟨B, hB, C, hC, x₀, hx₀, hb⟩ := h.bound (max A 1) (by positivity)
  refine ⟨B, hB, C, hC, max x₀ (Real.exp 1), hx₀.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx₀' : x₀ ≤ x := (le_max_left _ _).trans hx
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hx)
  have hpow : Real.log x ^ A ≤ Real.log x ^ max A 1 :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  exact (hb x hx₀').trans <|
    div_le_div_of_nonneg_left (mul_nonneg hC.le (h.totalMass_nonneg x (hx₀.trans hx₀')))
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) A) hpow

/-- Eventual formulation of `HasSieveLevel`, dropping the positivity side-conditions on `B`, `C`,
and the explicit threshold `x₀ ≥ 2`. -/
theorem hasSieveLevel_iff_eventually :
    HasSieveLevel F θ ↔
      0 < θ ∧ (∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass) ∧
        ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ᶠ x : ℝ in atTop,
          (F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A := by
  refine ⟨fun h ↦ ⟨h.pos, h.totalMass_nonneg, fun A hA ↦ ?_⟩, fun ⟨hθ, hX, hb⟩ ↦ ⟨hθ, hX, ?_⟩⟩
  · obtain ⟨B, _, C, _, x₀, _, hb⟩ := h.bound A hA
    exact ⟨B, C, eventually_atTop.2 ⟨x₀, hb⟩⟩
  · intro A hA
    obtain ⟨B, C, hev⟩ := hb A hA
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 hev
    set x₀ : ℝ := max x₁ (Real.exp 1)
    have hx₀ : 2 ≤ x₀ := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (le_max_right _ _)
    refine ⟨max B 1, by positivity, max C 1, by positivity, x₀, hx₀, fun x hx ↦ ?_⟩
    have hx₁' : x₁ ≤ x := (le_max_left _ _).trans hx
    have hlog1 : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hx)
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hcut : x ^ θ / Real.log x ^ max B 1 ≤ x ^ θ / Real.log x ^ B :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) θ)
        (Real.rpow_pos_of_pos hlog0 B)
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
    have hrhs : C * (F x).totalMass / Real.log x ^ A ≤
        max C 1 * (F x).totalMass / Real.log x ^ A := by
      gcongr
      · exact hX x (hx₀.trans hx)
      · exact le_max_left _ _
    exact ((F x).remainderMass_mono hcut).trans ((hx₁ x hx₁').trans hrhs)

/-- Characterization of `HasSieveLevel` through Mathlib's `Asymptotics.IsBigO`. -/
theorem hasSieveLevel_iff_exists_isBigO :
    HasSieveLevel F θ ↔
      0 < θ ∧ (∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass) ∧
        ∀ A : ℝ, 0 < A → ∃ B > (0 : ℝ),
          (fun x : ℝ ↦ (F x).remainderMass (x ^ θ / Real.log x ^ B)) =O[atTop]
            fun x : ℝ ↦ (F x).totalMass / Real.log x ^ A := by
  refine ⟨fun h ↦ ⟨h.pos, h.totalMass_nonneg, fun A hA ↦ ?_⟩, fun ⟨hθ, hX, hb⟩ ↦ ?_⟩
  · obtain ⟨B, hB, C, _, x₀, hx₀, hbd⟩ := h.bound A hA
    refine ⟨B, hB, Asymptotics.IsBigO.of_bound C (eventually_atTop.2 ⟨x₀, fun x hx ↦ ?_⟩)⟩
    have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg ((F x).remainderMass_nonneg _),
      Real.norm_of_nonneg (div_nonneg (h.totalMass_nonneg x (hx₀.trans hx))
        (Real.rpow_nonneg hlog0.le A)), mul_div_assoc']
    exact hbd x hx
  · rw [hasSieveLevel_iff_eventually]
    refine ⟨hθ, hX, fun A hA ↦ ?_⟩
    obtain ⟨B, _, hO⟩ := hb A hA
    obtain ⟨C, hC⟩ := hO.bound
    refine ⟨B, C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg ((F x).remainderMass_nonneg _),
      Real.norm_of_nonneg (div_nonneg (hX x hx2) (Real.rpow_nonneg hlog0.le A)),
      mul_div_assoc'] at hx
    exact hx

/-! ### Eliminating the logarithmic cutoff loss at strictly smaller exponents -/

/-- For every real `B` and every `δ > 0`, eventually `Real.log x ^ B ≤ x ^ δ`. -/
private theorem eventually_log_rpow_le_rpow (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ B ≤ x ^ δ := by
  have ho := (isLittleO_log_rpow_rpow_atTop B hδ).bound (c := 1) zero_lt_one
  filter_upwards [ho, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le B),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) δ), one_mul] at hx
  exact hx

/-- At any exponent `η < θ`, a sieve family of level `θ` satisfies the remainder-mass bound at the
pure power cutoff `x ^ η` with no logarithmic cutoff loss `(Real.log x) ^ B`. -/
theorem HasSieveLevel.bound_of_lt (h : HasSieveLevel F θ) {η : ℝ} (hηθ : η < θ) (A : ℝ) :
    ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀,
      (F x).remainderMass (x ^ η) ≤ C * (F x).totalMass / Real.log x ^ A := by
  obtain ⟨B, _, C, hC, x₁, hx₁, hb⟩ := h.bound_of_real A
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.1 (eventually_log_rpow_le_rpow B (sub_pos.2 hηθ))
  refine ⟨C, hC, max x₁ x₂, hx₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx₁' : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hcut : x ^ η ≤ x ^ θ / Real.log x ^ B := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0 B)]
    calc
      x ^ η * Real.log x ^ B ≤ x ^ η * x ^ (θ - η) :=
        mul_le_mul_of_nonneg_left (hx₂ x ((le_max_right _ _).trans hx)) (Real.rpow_nonneg hx0.le η)
      _ = x ^ θ := by rw [← Real.rpow_add hx0, add_sub_cancel]
  exact ((F x).remainderMass_mono hcut).trans (hb x hx₁')

/-- Asymptotic `IsBigO` form of `HasSieveLevel.bound_of_lt`. -/
theorem HasSieveLevel.isBigO_rpow_of_lt (h : HasSieveLevel F θ) {η : ℝ} (hηθ : η < θ) (A : ℝ) :
    (fun x : ℝ ↦ (F x).remainderMass (x ^ η)) =O[atTop]
      fun x : ℝ ↦ (F x).totalMass / Real.log x ^ A := by
  obtain ⟨C, _, x₀, hx₀, hb⟩ := h.bound_of_lt hηθ A
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.2 ⟨x₀, fun x hx ↦ ?_⟩)
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg ((F x).remainderMass_nonneg _),
    Real.norm_of_nonneg (div_nonneg (h.totalMass_nonneg x (hx₀.trans hx))
      (Real.rpow_nonneg hlog0.le A)), mul_div_assoc']
  exact hb x hx

/-- A remainder-mass estimate at the log-free cutoff `x ^ θ` implies level of distribution `θ`. -/
theorem hasSieveLevel_of_bound_rpow (hθ : 0 < θ)
    (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hb : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      (F x).remainderMass (x ^ θ) ≤ C * (F x).totalMass / Real.log x ^ A) :
    HasSieveLevel F θ := by
  rw [hasSieveLevel_iff_eventually]
  refine ⟨hθ, hX, fun A hA ↦ ?_⟩
  obtain ⟨C, hev⟩ := hb A hA
  refine ⟨0, C, ?_⟩
  filter_upwards [hev] with x hx
  simpa only [Real.rpow_zero, div_one] using hx

/-! ### Error-sum bounds for bounded truncated sieve weights -/

/-- Under level of distribution `θ`, any family of sieve weights bounded by `L ≥ 0` and vanishing
above `x ^ θ / Real.log x ^ B` has error sum `≤ L * C * X_F(x) / Real.log x ^ A`. -/
theorem HasSieveLevel.exists_errSum_le (h : HasSieveLevel F θ) (A : ℝ) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀, ∀ (c : ℕ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ d, d ∣ (F x).prodPrimes → x ^ θ / Real.log x ^ B ≤ d → c d = 0) →
      (∀ d, d ∣ (F x).prodPrimes → (d : ℝ) < x ^ θ / Real.log x ^ B → |c d| ≤ L) →
      (F x).errSum c ≤ L * C * (F x).totalMass / Real.log x ^ A := by
  obtain ⟨B, hB, C, hC, x₀, hx₀, hb⟩ := h.bound_of_real A
  refine ⟨B, hB, C, hC, x₀, hx₀, fun x hx c L hL hsupp hc ↦ ?_⟩
  calc
    (F x).errSum c ≤ L * (F x).remainderMass (x ^ θ / Real.log x ^ B) :=
      (F x).errSum_le_mul_remainderMass hsupp hc
    _ ≤ L * (C * (F x).totalMass / Real.log x ^ A) := mul_le_mul_of_nonneg_left (hb x hx) hL
    _ = L * C * (F x).totalMass / Real.log x ^ A := by ring

/-- At any exponent `η < θ`, bounded sieve weights supported strictly below `x ^ η` have error
sum `≤ L * C * X_F(x) / Real.log x ^ A` with no logarithmic cutoff loss. -/
theorem HasSieveLevel.exists_errSum_rpow_le (h : HasSieveLevel F θ) {η : ℝ} (hηθ : η < θ)
    (A : ℝ) :
    ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀, ∀ (c : ℕ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ d, d ∣ (F x).prodPrimes → x ^ η ≤ d → c d = 0) →
      (∀ d, d ∣ (F x).prodPrimes → (d : ℝ) < x ^ η → |c d| ≤ L) →
      (F x).errSum c ≤ L * C * (F x).totalMass / Real.log x ^ A := by
  obtain ⟨C, hC, x₀, hx₀, hb⟩ := h.bound_of_lt hηθ A
  refine ⟨C, hC, x₀, hx₀, fun x hx c L hL hsupp hc ↦ ?_⟩
  calc
    (F x).errSum c ≤ L * (F x).remainderMass (x ^ η) := (F x).errSum_le_mul_remainderMass hsupp hc
    _ ≤ L * (C * (F x).totalMass / Real.log x ^ A) := mul_le_mul_of_nonneg_left (hb x hx) hL
    _ = L * C * (F x).totalMass / Real.log x ^ A := by ring

/-! ### Comparison, congruence, exact families, and obstructions -/

/-- Level of distribution transfers to any nonnegative-mass family whose remainder masses are
eventually bounded by a constant multiple of `F`'s and whose total masses eventually dominate a
constant multiple of `F`'s. -/
theorem HasSieveLevel.of_remainderMass_le (h : HasSieveLevel F θ)
    (hG : ∀ x : ℝ, 2 ≤ x → 0 ≤ (G x).totalMass) {K M : ℝ}
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ D : ℝ, (G x).remainderMass D ≤ K * (F x).remainderMass D)
    (hmass : ∀ᶠ x : ℝ in atTop, (F x).totalMass ≤ M * (G x).totalMass) :
    HasSieveLevel G θ := by
  rw [hasSieveLevel_iff_eventually]
  refine ⟨h.pos, hG, fun A hA ↦ ?_⟩
  obtain ⟨B, _, C, hC, x₀, hx₀, hb⟩ := h.bound A hA
  refine ⟨B, max K 1 * C * max M 1, ?_⟩
  filter_upwards [hrem, hmass, eventually_ge_atTop x₀] with x hrx hmx hx
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hGX : 0 ≤ (G x).totalMass := hG x (hx₀.trans hx)
  have hK1 : 0 ≤ max K 1 := by positivity
  have hFM : (F x).totalMass ≤ max M 1 * (G x).totalMass :=
    hmx.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hGX)
  calc
    (G x).remainderMass (x ^ θ / Real.log x ^ B)
        ≤ K * (F x).remainderMass (x ^ θ / Real.log x ^ B) := hrx _
    _ ≤ max K 1 * (F x).remainderMass (x ^ θ / Real.log x ^ B) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) ((F x).remainderMass_nonneg _)
    _ ≤ max K 1 * (C * (F x).totalMass / Real.log x ^ A) :=
          mul_le_mul_of_nonneg_left (hb x hx) hK1
    _ ≤ max K 1 * (C * (max M 1 * (G x).totalMass) / Real.log x ^ A) := by
          gcongr
    _ = max K 1 * C * max M 1 * (G x).totalMass / Real.log x ^ A := by ring

/-- Pointwise comparison with divisor-product restriction: if eventually `(G x).prodPrimes` divides
`(F x).prodPrimes`, `|(G x).rem d| ≤ K * |(F x).rem d|` on divisors of `(G x).prodPrimes`, and
`(F x).totalMass ≤ M * (G x).totalMass`, then `G` inherits level `θ` from `F`. -/
theorem HasSieveLevel.of_dvd_prodPrimes_of_abs_rem_le (h : HasSieveLevel F θ)
    (hG : ∀ x : ℝ, 2 ≤ x → 0 ≤ (G x).totalMass) {K M : ℝ}
    (hdvd : ∀ᶠ x : ℝ in atTop, (G x).prodPrimes ∣ (F x).prodPrimes)
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ d, d ∣ (G x).prodPrimes → |(G x).rem d| ≤ K * |(F x).rem d|)
    (hmass : ∀ᶠ x : ℝ in atTop, (F x).totalMass ≤ M * (G x).totalMass) :
    HasSieveLevel G θ := by
  refine h.of_remainderMass_le hG (K := max K 0) (M := M) ?_ hmass
  filter_upwards [hdvd, hrem] with x hdx hrx D
  rw [BoundingSieve.remainderMass_def, BoundingSieve.remainderMass_def, mul_sum]
  have hsub : (G x).prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) ⊆
      (F x).prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) :=
    filter_subset_filter _ (Nat.divisors_subset_of_dvd (F x).prodPrimes_ne_zero hdx)
  refine (sum_le_sum fun d hd ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (le_max_right K 0) (abs_nonneg _))
  obtain ⟨hd, _⟩ := mem_filter.1 hd
  exact (hrx d (Nat.dvd_of_mem_divisors hd)).trans
    (mul_le_mul_of_nonneg_right (le_max_left K 0) (abs_nonneg _))

/-- Eventual congruence of `prodPrimes`, `totalMass`, and divisor remainders preserves the level
of distribution among families with nonnegative approximate mass on `[2, ∞)`. -/
theorem hasSieveLevel_congr_eventually (hF : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hG : ∀ x : ℝ, 2 ≤ x → 0 ≤ (G x).totalMass)
    (hP : ∀ᶠ x : ℝ in atTop, (F x).prodPrimes = (G x).prodPrimes)
    (hX : ∀ᶠ x : ℝ in atTop, (F x).totalMass = (G x).totalMass)
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ d, d ∣ (F x).prodPrimes → (F x).rem d = (G x).rem d) :
    HasSieveLevel F θ ↔ HasSieveLevel G θ := by
  have heq : ∀ᶠ x : ℝ in atTop, ∀ D : ℝ, (F x).remainderMass D = (G x).remainderMass D := by
    filter_upwards [hP, hrem] with x hPx hrx D
    exact (F x).remainderMass_congr hPx hrx D
  refine ⟨fun h ↦ h.of_remainderMass_le hG (K := 1) (M := 1) ?_ ?_,
    fun h ↦ h.of_remainderMass_le hF (K := 1) (M := 1) ?_ ?_⟩
  · filter_upwards [heq] with x hx D; rw [hx D, one_mul]
  · filter_upwards [hX] with x hx; rw [hx, one_mul]
  · filter_upwards [heq] with x hx D; rw [hx D, one_mul]
  · filter_upwards [hX] with x hx; rw [hx, one_mul]

/-- A nonnegative-mass sieve family whose divisor remainders eventually vanish has every strictly
positive level of distribution. -/
theorem hasSieveLevel_of_eventually_rem_eq_zero (hθ : 0 < θ)
    (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ d, d ∣ (F x).prodPrimes → (F x).rem d = 0) :
    HasSieveLevel F θ := by
  rw [hasSieveLevel_iff_eventually]
  refine ⟨hθ, hX, fun A _ ↦ ⟨1, 1, ?_⟩⟩
  filter_upwards [hrem, eventually_ge_atTop (2 : ℝ)] with x hrx hx2
  rw [(F x).remainderMass_eq_zero_of_rem_eq_zero _ fun d hd _ ↦ hrx d hd]
  exact div_nonneg (by linarith [hX x hx2]) (Real.rpow_nonneg (Real.log_pos (by linarith)).le A)

/-- A nonnegative-mass sieve family with every divisor remainder zero on `[2, ∞)` has every
strictly positive level of distribution. -/
theorem hasSieveLevel_of_rem_eq_zero (hθ : 0 < θ)
    (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hrem : ∀ x : ℝ, 2 ≤ x → ∀ d, d ∣ (F x).prodPrimes → (F x).rem d = 0) :
    HasSieveLevel F θ :=
  hasSieveLevel_of_eventually_rem_eq_zero hθ hX (eventually_atTop.2 ⟨2, hrem⟩)

/-- For `θ > 0` and any real `B`, eventually `1 < x ^ θ / Real.log x ^ B`. -/
private theorem eventually_one_lt_rpow_div_log_rpow {θ : ℝ} (hθ : 0 < θ) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, (1 : ℝ) < x ^ θ / Real.log x ^ B := by
  filter_upwards [eventually_log_rpow_le_rpow B (half_pos hθ),
    eventually_gt_atTop (1 : ℝ)] with x hlog hx1
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlog0 : 0 < Real.log x ^ B := Real.rpow_pos_of_pos (Real.log_pos hx1) B
  rw [one_lt_div hlog0]
  have hxθ : 1 < x ^ (θ / 2) := Real.one_lt_rpow hx1 (half_pos hθ)
  calc
    Real.log x ^ B ≤ x ^ (θ / 2) := hlog
    _ < x ^ (θ / 2) * x ^ (θ / 2) := lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hxpos _) hxθ
    _ = x ^ θ := by rw [← Real.rpow_add hxpos, add_halves]

/-- **Mass-normalization obstruction at `d = 1`.** If `|(F x).rem 1|` is eventually bounded below
by `c > 0` while `(F x).totalMass` grows at most polylogarithmically (`≤ M * (Real.log x) ^ k`),
then `F` has no positive level of distribution. -/
theorem not_hasSieveLevel_of_eventually_pos_rem_one {c M k : ℝ} (hc : 0 < c)
    (hrem1 : ∀ᶠ x : ℝ in atTop, c ≤ |(F x).rem 1|)
    (hmass : ∀ᶠ x : ℝ in atTop, (F x).totalMass ≤ M * Real.log x ^ k) (θ : ℝ) :
    ¬HasSieveLevel F θ := by
  intro h
  obtain ⟨B, _, C, hC, x₀, hx₀, hb⟩ := h.bound_of_real (k + 1)
  have hlarge : ∀ᶠ x : ℝ in atTop, C * max M 1 / c < Real.log x := by
    filter_upwards [eventually_gt_atTop (Real.exp (C * max M 1 / c))] with _ hx
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hx)).2 hx
  have hev : ∀ᶠ _ : ℝ in atTop, False := by
    filter_upwards [hrem1, hmass, eventually_one_lt_rpow_div_log_rpow h.pos B, hlarge,
      eventually_ge_atTop x₀] with x hr1 hm h1 hlog hx
    have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
    have h1' : c ≤ C * (max M 1 * Real.log x ^ k) / Real.log x ^ (k + 1) := by
      calc
        c ≤ |(F x).rem 1| := hr1
        _ ≤ (F x).remainderMass (x ^ θ / Real.log x ^ B) :=
              (F x).abs_rem_le_remainderMass (one_dvd _) (by simpa using h1)
        _ ≤ C * (F x).totalMass / Real.log x ^ (k + 1) := hb x hx
        _ ≤ C * (max M 1 * Real.log x ^ k) / Real.log x ^ (k + 1) := by
              gcongr
              exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left M 1)
                (Real.rpow_nonneg hlog0.le k))
    have hsimp : C * (max M 1 * Real.log x ^ k) / Real.log x ^ (k + 1) =
        C * max M 1 / Real.log x := by
      rw [Real.rpow_add hlog0, Real.rpow_one]
      have hpow0 : Real.log x ^ k ≠ 0 := (Real.rpow_pos_of_pos hlog0 k).ne'
      field_simp [hpow0, hlog0.ne']
    rw [hsimp, le_div_iff₀ hlog0] at h1'
    have := (div_lt_iff₀ hc).1 hlog
    linarith
  exact hev.exists.elim fun _ hfalse ↦ hfalse

/-! ### Polynomial and power-saving criteria, and the shifted interval sieve -/

/-- **Polynomial remainder-mass criterion.** If `(F x).totalMass` is nonnegative on `[2, ∞)` and
eventually at least `c * x ^ β` (`c, β > 0`), and eventually `(F x).remainderMass D ≤ K * D ^ γ`
for all `D > 1` (`γ > 0`), then `F` has level of distribution `β / γ`. -/
theorem hasSieveLevel_of_remainderMass_le_rpow {c β K γ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hγ : 0 < γ) (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hmass : ∀ᶠ x : ℝ in atTop, c * x ^ β ≤ (F x).totalMass)
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ D : ℝ, 1 < D → (F x).remainderMass D ≤ K * D ^ γ) :
    HasSieveLevel F (β / γ) := by
  rw [hasSieveLevel_iff_eventually]
  refine ⟨div_pos hβ hγ, hX, fun A _ ↦ ⟨A / γ, max K 1 / c, ?_⟩⟩
  filter_upwards [hmass, hrem, eventually_ge_atTop (2 : ℝ)] with x hmx hrx hx2
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  set D : ℝ := x ^ (β / γ) / Real.log x ^ (A / γ)
  by_cases hD : D ≤ 1
  · rw [(F x).remainderMass_eq_zero_of_le_one hD]
    exact div_nonneg (mul_nonneg (by positivity) (hX x hx2)) (Real.rpow_nonneg hlog0.le A)
  · push Not at hD
    have hDpow : D ^ γ = x ^ β / Real.log x ^ A := by
      rw [Real.div_rpow (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hlog0.le _),
        ← Real.rpow_mul hx0.le, ← Real.rpow_mul hlog0.le,
        div_mul_cancel₀ β hγ.ne', div_mul_cancel₀ A hγ.ne']
    calc
      (F x).remainderMass D ≤ K * D ^ γ := hrx D hD
      _ ≤ max K 1 * D ^ γ := mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)
      _ = max K 1 / c * (c * x ^ β) / Real.log x ^ A := by rw [hDpow]; field_simp [hc.ne']
      _ ≤ max K 1 / c * (F x).totalMass / Real.log x ^ A := by gcongr

/-- **Uniform individual remainder criterion.** If `(F x).totalMass` is nonnegative on `[2, ∞)` and
eventually at least `c * x` (`c > 0`), and all divisor remainders are eventually bounded by `K`,
then `F` has level of distribution `1`. -/
theorem hasSieveLevel_one_of_abs_rem_le {c K : ℝ} (hc : 0 < c)
    (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hmass : ∀ᶠ x : ℝ in atTop, c * x ≤ (F x).totalMass)
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ d, d ∣ (F x).prodPrimes → |(F x).rem d| ≤ K) :
    HasSieveLevel F 1 := by
  have h1 : (1 : ℝ) = 1 / 1 := by norm_num
  rw [h1]
  refine hasSieveLevel_of_remainderMass_le_rpow (c := c) (β := 1) (K := max K 0) (γ := 1)
    hc zero_lt_one zero_lt_one hX ?_ ?_
  · filter_upwards [hmass] with x hx; simpa using hx
  · filter_upwards [hrem] with x hx D hD
    simpa only [Real.rpow_one] using (F x).remainderMass_le_mul_of_abs_rem_le (by linarith)
      (le_max_right K 0) fun d hd _ ↦ (hx d hd).trans (le_max_left K 0)

/-- **Power-saving remainder criterion.** If `(F x).totalMass` is nonnegative on `[2, ∞)` and
eventually at least `c * x ^ β` (`c > 0`), and eventually
`(F x).remainderMass D ≤ K * (F x).totalMass ^ τ * D ^ γ` for `D > 1` with `τ < 1`, then `F` has
level of distribution `θ` for every `θ > 0` with `θ * γ < β * (1 - τ)`. -/
theorem hasSieveLevel_of_power_saving {c β K τ γ : ℝ} (hc : 0 < c) (hτ : τ < 1)
    (hθ0 : 0 < θ) (hθ : θ * γ < β * (1 - τ))
    (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hmass : ∀ᶠ x : ℝ in atTop, c * x ^ β ≤ (F x).totalMass)
    (hrem : ∀ᶠ x : ℝ in atTop, ∀ D : ℝ, 1 < D →
      (F x).remainderMass D ≤ K * (F x).totalMass ^ τ * D ^ γ) :
    HasSieveLevel F θ := by
  have hδ : 0 < β * (1 - τ) - θ * γ := sub_pos.2 hθ
  refine hasSieveLevel_of_bound_rpow hθ0 hX fun A _ ↦ ⟨max K 1 * c ^ (τ - 1), ?_⟩
  filter_upwards [hmass, hrem, eventually_log_rpow_le_rpow A hδ, eventually_ge_atTop (2 : ℝ)] with
    x hmx hrx hlog hx2
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hcx : 0 < c * x ^ β := mul_pos hc (Real.rpow_pos_of_pos hx0 β)
  have hXpos : 0 < (F x).totalMass := hcx.trans_le hmx
  have hD : 1 < x ^ θ := Real.one_lt_rpow (by linarith) hθ0
  have hXτ : (F x).totalMass ^ (τ - 1) ≤ c ^ (τ - 1) * x ^ (-(β * (1 - τ))) := by
    calc
      (F x).totalMass ^ (τ - 1) ≤ (c * x ^ β) ^ (τ - 1) :=
        Real.rpow_le_rpow_of_nonpos hcx hmx (sub_nonpos.2 hτ.le)
      _ = c ^ (τ - 1) * x ^ (-(β * (1 - τ))) := by
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx0.le β), ← Real.rpow_mul hx0.le]
        congr 2; ring
  have hsplit : (F x).totalMass ^ τ = (F x).totalMass * (F x).totalMass ^ (τ - 1) := by
    conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
    rw [Real.rpow_add hXpos, Real.rpow_one]
  calc
    (F x).remainderMass (x ^ θ) ≤ K * (F x).totalMass ^ τ * (x ^ θ) ^ γ := hrx (x ^ θ) hD
    _ ≤ max K 1 * (F x).totalMass ^ τ * (x ^ θ) ^ γ := by gcongr; exact le_max_left K 1
    _ = max K 1 * (F x).totalMass * ((F x).totalMass ^ (τ - 1) * x ^ (θ * γ)) := by
          rw [hsplit, ← Real.rpow_mul hx0.le]; ring
    _ ≤ max K 1 * (F x).totalMass *
          (c ^ (τ - 1) * x ^ (-(β * (1 - τ))) * x ^ (θ * γ)) := by gcongr
    _ = max K 1 * c ^ (τ - 1) * (F x).totalMass / x ^ (β * (1 - τ) - θ * γ) := by
          rw [mul_assoc (c ^ (τ - 1)), ← Real.rpow_add hx0,
            show -(β * (1 - τ)) + θ * γ = -(β * (1 - τ) - θ * γ) by ring, Real.rpow_neg hx0.le,
            div_eq_mul_inv]; ring
    _ ≤ max K 1 * c ^ (τ - 1) * (F x).totalMass / Real.log x ^ A := by
          gcongr

/-- **Classical level of distribution `1` for shifted integer intervals.** For any shift function
`n : ℝ → ℕ` and squarefree sifting products `P : ℝ → ℕ`, the unit-weight sieve on
`(n(x), n(x) + ⌊x⌋]` with approximate mass `x` has level of distribution `1`. -/
theorem hasSieveLevel_unitWeight_Ioc_one (n : ℝ → ℕ) (P : ℝ → ℕ) (hP : ∀ x, Squarefree (P x)) :
    HasSieveLevel (fun x ↦ BoundingSieve.unitWeight (Finset.Ioc (n x) (n x + ⌊x⌋₊))
      (P x) (hP x) x) 1 :=
  hasSieveLevel_one_of_abs_rem_le (c := 1) (K := 1) zero_lt_one
    (fun x hx ↦ by simp only [BoundingSieve.unitWeight_totalMass]; linarith)
    (eventually_atTop.2 ⟨2, fun x _ ↦ by
      simp only [BoundingSieve.unitWeight_totalMass, one_mul]
      rfl⟩)
    (eventually_atTop.2 ⟨2, fun x hx d _ ↦
      BoundingSieve.abs_rem_unitWeight_Ioc_le (n x) (by linarith) (hP x) d⟩)

/-! ### Checks and sharpness counterexamples -/

section Examples

/-- Exact nonnegative-mass family (`X = 1`, `R_1 = 0`) has level of distribution `1`. -/
example :
    HasSieveLevel (fun _ ↦ BoundingSieve.unitWeight {1} 1 squarefree_one 1) 1 :=
  hasSieveLevel_of_rem_eq_zero zero_lt_one
    (fun _ _ ↦ by simp only [BoundingSieve.unitWeight_totalMass]; exact zero_le_one)
    fun _ _ d hd ↦ by
      rw [BoundingSieve.unitWeight_prodPrimes] at hd
      obtain rfl : d = 1 := Nat.dvd_one.1 hd
      rw [BoundingSieve.rem_unitWeight]
      simp

/-- `θ = 0` fails the positive-level predicate even for an exact family. -/
example :
    ¬HasSieveLevel (fun _ ↦ BoundingSieve.unitWeight {1} 1 squarefree_one 1) 0 :=
  not_hasSieveLevel_of_nonpos le_rfl

/-- A family with `X = 1` and `|R_1| = 1` has no level of distribution at any `θ : ℝ`. -/
example (θ : ℝ) :
    ¬HasSieveLevel (fun _ ↦ BoundingSieve.unitWeight ∅ 1 squarefree_one 1) θ :=
  not_hasSieveLevel_of_eventually_pos_rem_one (c := 1) (M := 1) (k := 0) zero_lt_one
    (Eventually.of_forall fun _ ↦ by rw [BoundingSieve.rem_unitWeight]; simp)
    (Eventually.of_forall fun _ ↦ by simp) θ

/-- The empty exact family (`X = 0`, `R_1 = 0`) has every strictly positive level. -/
example {θ : ℝ} (hθ : 0 < θ) :
    HasSieveLevel (fun _ ↦ BoundingSieve.unitWeight ∅ 1 squarefree_one 0) θ :=
  hasSieveLevel_of_rem_eq_zero hθ
    (fun _ _ ↦ by simp only [BoundingSieve.unitWeight_totalMass]; exact le_rfl)
    fun _ _ d hd ↦ by
      rw [BoundingSieve.unitWeight_prodPrimes] at hd
      obtain rfl : d = 1 := Nat.dvd_one.1 hd
      rw [BoundingSieve.rem_unitWeight]
      simp

/-- Sharpness of `∀ x ≥ 2, 0 ≤ (F x).totalMass`: a single negative approximate mass at `x = 2`
violates `HasSieveLevel` even when the family is identically exact for `x ≥ 3`. -/
example :
    ¬HasSieveLevel
      (fun x ↦ if x = 2 then BoundingSieve.unitWeight ∅ 1 squarefree_one (-1)
        else BoundingSieve.unitWeight ∅ 1 squarefree_one 0) 1 := by
  intro h
  have h2 := h.totalMass_nonneg 2 le_rfl
  simp at h2
  linarith

/-- Single-prime sieve at `p = ⌊x⌋₊ - 1` whenever `5 ≤ x` and `⌊x⌋₊ - 1` is prime (with `X = x`,
`rem 1 = 0`, and `rem p = x * (1 - 1 / p)`), and the empty exact sieve otherwise. -/
private noncomputable def primeSpike (x : ℝ) : BoundingSieve :=
  if hx : 5 ≤ x ∧ (⌊x⌋₊ - 1).Prime then
    { support := {⌊x⌋₊ - 1}
      prodPrimes := ⌊x⌋₊ - 1
      prodPrimes_squarefree := hx.right.squarefree
      weights := fun _ ↦ x
      weights_nonneg := fun _ ↦ by linarith [hx.left]
      totalMass := x
      nu := BoundingSieve.reciprocalNu
      nu_mult := BoundingSieve.isMultiplicative_reciprocalNu
      nu_pos_of_prime := fun _ hp _ ↦ BoundingSieve.reciprocalNu_pos_iff.2 hp.ne_zero
      nu_lt_one_of_prime := fun _ hp _ ↦ BoundingSieve.reciprocalNu_lt_one_iff.2 hp.ne_one }
  else BoundingSieve.unitWeight ∅ 1 squarefree_one 0

/-- `primeSpike` has level of distribution `1`: for `x ≥ exp 4`, the cutoff `x / log x ≤ x / 4`
lies below `⌊x⌋₊ - 1`, leaving only `d = 1` where `rem 1 = 0`. -/
private theorem hasSieveLevel_primeSpike : HasSieveLevel primeSpike 1 := by
  rw [hasSieveLevel_iff_eventually]
  refine ⟨zero_lt_one, fun x _ ↦ ?_, fun A _ ↦ ⟨1, 1, ?_⟩⟩
  · by_cases hx : 5 ≤ x ∧ (⌊x⌋₊ - 1).Prime <;> simp [primeSpike, hx]
    linarith [hx.left]
  · refine eventually_atTop.2 ⟨max 5 (Real.exp 4), fun x hx ↦ ?_⟩
    have hx5 : 5 ≤ x := (le_max_left _ _).trans hx
    have hlog4 : 4 ≤ Real.log x :=
      (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hx)
    have hzero : (primeSpike x).remainderMass (x ^ (1 : ℝ) / Real.log x ^ (1 : ℝ)) = 0 := by
      refine (primeSpike x).remainderMass_eq_zero_of_rem_eq_zero _ fun d hd hdD ↦ ?_
      by_cases hp : 5 ≤ x ∧ (⌊x⌋₊ - 1).Prime
      · have hd' : d ∣ ⌊x⌋₊ - 1 := by simpa [primeSpike, hp] using hd
        rcases hp.right.eq_one_or_self_of_dvd d hd' with rfl | rfl
        · simp [primeSpike, hp, BoundingSieve.rem, BoundingSieve.multSum]
        · rw [Real.rpow_one, Real.rpow_one] at hdD
          have hdiv : x / Real.log x ≤ x / 4 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog4
          have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 (by linarith)
          have hlt : x - 2 < ((⌊x⌋₊ - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hfl, Nat.cast_one]
            linarith [Nat.lt_floor_add_one x]
          linarith
      · have hd1 : d = 1 := Nat.dvd_one.1 (by simpa [primeSpike, hp] using hd)
        subst hd1
        simp only [primeSpike, dite_eq_right hp, BoundingSieve.rem_unitWeight]
        simp
    rw [hzero]
    have hmass : 0 ≤ (primeSpike x).totalMass := by
      by_cases hp : 5 ≤ x ∧ (⌊x⌋₊ - 1).Prime <;> simp [primeSpike, hp]
      linarith [hp.left]
    exact div_nonneg (by linarith) (Real.rpow_nonneg (by linarith) A)

/-- Sharpness of `η < θ` in `HasSieveLevel.bound_of_lt`: `primeSpike` has level of distribution
`1`, yet fails the log-free remainder bound at `η = 1` and `A = 1`. -/
example :
    HasSieveLevel primeSpike 1 ∧
      ¬∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀,
        (primeSpike x).remainderMass (x ^ (1 : ℝ)) ≤
          C * (primeSpike x).totalMass / Real.log x ^ (1 : ℝ) := by
  refine ⟨hasSieveLevel_primeSpike, ?_⟩
  rintro ⟨C, hC, x₀, _, hb⟩
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes ⌈max x₀ (max 5 (Real.exp (2 * C + 1)))⌉₊
  set x : ℝ := (p : ℝ) + 1
  have hmax : max x₀ (max 5 (Real.exp (2 * C + 1))) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hpge)
  have hx₀ : x₀ ≤ x := ((le_max_left _ _).trans hmax).trans (by linarith)
  have hx5 : 5 ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans hmax)).trans (by linarith)
  have hlogC : 2 * C + 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).2
      (((le_max_right _ _).trans ((le_max_right _ _).trans hmax)).trans (by linarith))
  have hfl : ⌊x⌋₊ - 1 = p := by
    have : ⌊x⌋₊ = p + 1 := by
      rw [show x = ((p + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    omega
  have hcond : 5 ≤ x ∧ (⌊x⌋₊ - 1).Prime := ⟨hx5, hfl ▸ hp⟩
  have hremp : x / 2 ≤ |(primeSpike x).rem p| := by
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have heq : (primeSpike x).rem p = x * (1 - (p : ℝ)⁻¹) := by
      simp [primeSpike, hcond, hp, hfl, BoundingSieve.rem, BoundingSieve.multSum]; ring
    rw [heq, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
  have hbd := hb x hx₀
  simp only [Real.rpow_one] at hbd
  have htot : (primeSpike x).totalMass = x := by simp [primeSpike, hcond]
  have hdvd : p ∣ (primeSpike x).prodPrimes := by simp [primeSpike, hcond, hp, hfl]
  have hle := hremp.trans (((primeSpike x).abs_rem_le_remainderMass hdvd (by linarith)).trans hbd)
  rw [htot, le_div_iff₀ (by linarith)] at hle
  nlinarith

end Examples

end TauCeti
