/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscriminant
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# The root discriminant bound for the cyclotomic tower

Let `K` be a number field of discriminant `-d`, such as the imaginary quadratic field `ℚ(√-d)`
(`discr_quadraticAlgebra`), and `E` its cyclotomic extension of level `q₁`. The root
discriminant of `K` is at most `√d` (`TauCeti.NumberField.rootDiscr_le_sqrt_abs_discr`), so
`rd_E ≤ q₁ √d` (`rootDiscr_le_mul_sqrt`) and `1 ≤ rd_E ≤ q₁ d` (`rootDiscr_mem_Icc`), the
bounds needed when comparing the scale of an auxiliary prime level to the weights and principal
level. Stating them for every model of `K` lets them apply to `ℚ(√-d)` realized inside `ℂ` as
well as to `QuadraticAlgebra`. The uniform cutoff `eventually_rootDiscr_mem_Icc_cutoff` uses
`isLittleO_rpow_exp_atTop` to place the root discriminant below the auxiliary scale.

The latter estimate is `New.rootDiscr_mem_Icc` in lsernau/grh-lean,
`New/Reduction/Data/AdmissibleData.lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter NumberField Real

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters)

/-- The quadratic field `ℚ(√-d)` has discriminant `-d`, as `-d ≡ 1 (mod 4)`. -/
theorem discr_quadraticAlgebra :
    discr (QuadraticAlgebra ℚ (Int.cast (-(P.d : ℤ))) 0) = -(P.d : ℤ) := by
  have : NeZero P.d := ⟨P.prime_d.ne_zero⟩
  have hsf : Squarefree (-(P.d : ℤ)) :=
    Int.squarefree_natAbs.mp (by simpa using P.prime_d.squarefree)
  have hd4 : (-(P.d : ℤ)) % 4 = 1 := by
    have := P.d_mod_eight
    omega
  exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4

section

variable (s : ℕ) {K : Type*} (E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsCyclotomicExtension {P.q₁ s} K E]

/-- Over a number field of discriminant `-d`, such as `ℚ(√-d)`, the cyclotomic extension of level
`q₁(s)` has root discriminant at most `q₁(s) √d`. -/
theorem rootDiscr_le_mul_sqrt (hK : discr K = -(P.d : ℤ)) :
    rootDiscr E ≤ P.q₁ s * √(P.d : ℝ) := by
  have hrd : rootDiscr K ≤ √(P.d : ℝ) := by
    simpa only [hK, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using
      TauCeti.NumberField.rootDiscr_le_sqrt_abs_discr K
  refine (IsCyclotomicExtension.rootDiscr_mem_Icc K E (P.q₁_pos s)).2.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hrd (Nat.cast_nonneg _)

/-- **The root discriminant of `K(ζ_{q₁(s)})`** lies between `1` and `q₁(s) · d` when `K` has
discriminant `-d`. -/
theorem rootDiscr_mem_Icc (hK : discr K = -(P.d : ℤ)) :
    rootDiscr E ∈ Set.Icc 1 ((P.q₁ s : ℝ) * P.d) := by
  have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast P.prime_d.one_lt.le
  refine ⟨TauCeti.NumberField.one_le_rootDiscr E, (P.rootDiscr_le_mul_sqrt s E hK).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hd)) (Nat.cast_nonneg _)

end

/-- At sufficiently large cutoffs `x`, the root discriminant of a `q₁(s)`-cyclotomic
extension of a field of discriminant `-d` is between `1` and the scale `b`, provided `q₂(s)`
is polynomially bounded in `x` and `b` is at least `exp (x ^ ε)` for `0 < ε`. -/
theorem eventually_rootDiscr_mem_Icc_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ (s b : ℕ) {K : Type*} (E : Type*)
      [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
      [IsCyclotomicExtension {P.q₁ s} K E], discr K = -(P.d : ℤ) →
      P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) →
      exp ((x : ℝ) ^ ε) ≤ b → rootDiscr E ∈ Set.Icc 1 (b : ℝ) := by
  let k : ℕ := 33 * (P.q₀ * P.d)
  have htop := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdecay := (isLittleO_rpow_exp_atTop ((k : ℝ) / ε)).eventuallyLE
  filter_upwards [htop.eventually hdecay] with x hx s b K E _ _ _ _ _ _ hK hs hb
  have hxn : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  have hexponent : ε * ((k : ℝ) / ε) = k := by field_simp
  have hle : (x : ℝ) ^ k ≤ exp ((x : ℝ) ^ ε) := by
    simpa only [Function.comp_apply, ← rpow_mul hxn, hexponent, rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hxn k),
      Real.norm_of_nonneg (exp_pos _).le] using hx
  have hs' : (P.q₁ s : ℝ) * P.d ≤ (x : ℝ) ^ k := by
    have hq₂ : 0 < P.q₂ s := by
      rw [P.q₂_def]
      exact pow_pos (Nat.mul_pos P.q₀_pos P.prime_d.pos) _
    exact_mod_cast (Nat.le_of_dvd hq₂ (P.q₁_mul_d_dvd_q₂ s)).trans hs
  have hd := P.rootDiscr_mem_Icc s E hK
  exact ⟨hd.1, hd.2.trans (hs'.trans (hle.trans hb))⟩

end TauCeti.OneSidedBound.Parameters
