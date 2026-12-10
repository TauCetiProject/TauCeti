/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ScaleConstant
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Root discriminant normalization of the cyclotomic different

Let `K` be a number field with `|d_K| = d` and `E/K` the cyclotomic extension of level
`q₁(s) = q₀ · towerDeg s` of the parameters. The tower degree adds no new prime divisors to `q₀`,
and the level is coprime to `d`, so `rd(E) = rd(K) · towerDeg s · rd(ℚ(μ_{q₀}))`
(`rootDiscr_eq_rootDiscr_mul_towerDeg_mul`); for quadratic `K` this is
`towerDeg s · √d · rd(ℚ(μ_{q₀}))` (`rootDiscr_eq_towerDeg_mul`). Since `1 ≤ rd(K) ≤ √d`, the
scale `towerDeg s · √d` has logarithm within the constant of the parameters of `log rd(E)`
(`abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le`). At an infinite place, the different
expression `u · Φ′_{q₁(s)}(ζ) · b` has that scale up to the same constant, so its logarithm
differs from that of the root discriminant by at most twice the constant, at every tower level
(`abs_log_apply_different_sub_log_rootDiscr_le`, and
`abs_log_apply_different_sub_log_rootDiscr_le_of_apply_eq` from the sizes of `u` and `b` at the
place alone). The expression need not generate the different ideal.

This is `New.Parameters.abs_log_deltaE_sub_log_rootDiscr_le` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean at `72fead1`. Adapted from
Tau Ceti PR #48353 by sqrt-of-2.
-/

public section

open Module NumberField NumberField.IsCMField Polynomial Real
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- For `E/K` cyclotomic of level `q₁(s)` over a number field with `|d_K| = d`, the root
discriminant of `E` is `rd(K) · towerDeg s` times the root discriminant of `ℚ(μ_{q₀})`. -/
theorem rootDiscr_eq_rootDiscr_mul_towerDeg_mul (P : Parameters) (s : ℕ) (K E : Type*)
    [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    [IsCyclotomicExtension {P.q₁ s} K E] (hd : (discr K).natAbs = P.d) :
    rootDiscr E = rootDiscr K * towerDeg s * rootDiscr (CyclotomicField P.q₀ ℚ) := by
  have hcop : (discr K).natAbs.Coprime (P.q₁ s) := hd ▸ (P.coprime_q₁_d s).symm
  have : NeZero P.q₀ := ⟨P.q₀_ne_zero⟩
  have : NeZero (towerDeg s) := ⟨(towerDeg_pos s).ne'⟩
  have : NeZero (P.q₀ : ℚ) := ⟨Nat.cast_ne_zero.mpr P.q₀_ne_zero⟩
  have : NeZero ((P.q₀ * towerDeg s : ℕ) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (mul_ne_zero P.q₀_ne_zero (towerDeg_pos s).ne')⟩
  have : IsCyclotomicExtension {P.q₀} ℚ (CyclotomicField P.q₀ ℚ) :=
    CyclotomicField.isCyclotomicExtension P.q₀ ℚ
  have : IsCyclotomicExtension {P.q₀ * towerDeg s} ℚ (CyclotomicField (P.q₀ * towerDeg s) ℚ) :=
    CyclotomicField.isCyclotomicExtension (P.q₀ * towerDeg s) ℚ
  rw [IsCyclotomicExtension.rootDiscr_eq_mul_of_coprime_level K E (P.q₁ s) hcop, P.q₁_def,
    IsCyclotomicExtension.Rat.rootDiscr_mul_level_of_primeFactors_subset
      (CyclotomicField P.q₀ ℚ) (CyclotomicField (P.q₀ * towerDeg s) ℚ)
      (P.primeFactors_towerDeg_subset s)]
  ring

/-- For `E/K` cyclotomic of level `q₁(s)` over a quadratic field with `|d_K| = d`, the root
discriminant of `E` is `towerDeg s · √d` times the root discriminant of `ℚ(μ_{q₀})`. -/
theorem rootDiscr_eq_towerDeg_mul (P : Parameters) (s : ℕ) (K E : Type*) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] [IsCyclotomicExtension {P.q₁ s} K E]
    (hK : finrank ℚ K = 2) (hd : (discr K).natAbs = P.d) :
    rootDiscr E = (towerDeg s : ℝ) * √(P.d : ℝ) * rootDiscr (CyclotomicField P.q₀ ℚ) := by
  rw [P.rootDiscr_eq_rootDiscr_mul_towerDeg_mul s K E hd,
    TauCeti.NumberField.rootDiscr_eq_sqrt_natAbs_discr K hK, hd]
  ring

/-- For `E/K` cyclotomic of level `q₁(s)` over a number field with `|d_K| = d`, the logarithm of
the scale `towerDeg s · √d` is within the constant of the parameters of `log rd(E)`. -/
theorem abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le (P : Parameters) (s : ℕ) (K : Type*)
    {E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    [IsCyclotomicExtension {P.q₁ s} K E] (hd : (discr K).natAbs = P.d) (vacuumBound : ℝ≥0) :
    |log ((towerDeg s : ℝ) * √(P.d : ℝ)) - log (rootDiscr E)| ≤
      P.constantBound vacuumBound := by
  let F := CyclotomicField P.q₀ ℚ
  have : NeZero (P.q₀ : ℚ) := ⟨Nat.cast_ne_zero.mpr P.q₀_ne_zero⟩
  have : NeZero P.q₀ := ⟨P.q₀_ne_zero⟩
  have : IsCyclotomicExtension {P.q₀} ℚ F := CyclotomicField.isCyclotomicExtension P.q₀ ℚ
  have hF := TauCeti.NumberField.one_le_rootDiscr F
  have hK := TauCeti.NumberField.one_le_rootDiscr K
  have hKd : log (rootDiscr K) ≤ log √(P.d : ℝ) := log_le_log (by linarith)
    (hd ▸ TauCeti.NumberField.rootDiscr_le_sqrt_natAbs_discr K)
  have hFq : log (rootDiscr F) ≤ P.q₀ :=
    (log_le_log (by linarith) (IsCyclotomicExtension.Rat.rootDiscr_le _ F)).trans
      (log_le_self (Nat.cast_nonneg _))
  have hq : (P.q₀ : ℝ) ≤ P.constantBound vacuumBound := (le_max_right _ _).trans
    ((le_max_right (64 : ℝ) _).trans (P.max_le_constantBound vacuumBound))
  have hd0 : (0 : ℝ) < P.d := by exact_mod_cast P.prime_d.pos
  have hlogd : log √(P.d : ℝ) ≤ P.constantBound vacuumBound := by
    rw [log_sqrt hd0.le]
    linarith [P.log_d_le_constantBound vacuumBound, log_nonneg (show (1 : ℝ) ≤ P.d by
      exact_mod_cast P.prime_d.one_lt.le)]
  have hT : (0 : ℝ) < towerDeg s := by exact_mod_cast towerDeg_pos s
  have hsplit : log ((towerDeg s : ℝ) * √(P.d : ℝ)) - log (rootDiscr E) =
      log √(P.d : ℝ) - log (rootDiscr K) - log (rootDiscr F) := by
    rw [P.rootDiscr_eq_rootDiscr_mul_towerDeg_mul s K E hd, log_mul hT.ne' (by positivity),
      log_mul (by positivity) (by linarith), log_mul (by linarith) hT.ne']
    ring
  rw [hsplit, abs_le]
  constructor <;> linarith [log_nonneg hF, log_nonneg hK]

/-- At an infinite place `v` where `v u = 1` and `v b = √d`, the logarithmic size of the
different expression `u · Φ′_{q₁(s)}(ζ) · b` differs from the logarithmic root discriminant by
at most twice the constant of the parameters, at every tower level. -/
theorem abs_log_apply_different_sub_log_rootDiscr_le_of_apply_eq (P : Parameters) (s : ℕ)
    (K : Type*) {E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    [IsCyclotomicExtension {P.q₁ s} K E] (hd : (discr K).natAbs = P.d)
    (vacuumBound : ℝ≥0) (v : InfinitePlace E) {ζ u b : E} (hζ : IsPrimitiveRoot ζ (P.q₁ s))
    (hu : v u = 1) (hb : v b = √(P.d : ℝ)) :
    |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) - log (rootDiscr E)| ≤
      2 * P.constantBound vacuumBound := by
  obtain ⟨A, hA, heq, hlogA⟩ := TauCeti.exists_pos_norm_eval_derivative_cyclotomic_mul
    (n := P.q₀) (m := towerDeg s) (mul_ne_zero P.q₀_ne_zero (towerDeg_pos s).ne')
    (P.primeFactors_towerDeg_subset s) (P.q₁_def s ▸ hζ.map_of_injective v.embedding.injective)
  have hder : v ((cyclotomic (P.q₁ s) E).derivative.eval ζ) =
      ‖(cyclotomic (P.q₁ s) ℂ).derivative.eval (v.embedding ζ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, ← eval_map_apply, ← derivative_map, map_cyclotomic]
  have hscale : (towerDeg s : ℝ) * √(P.d : ℝ) ≠ 0 := by
    have := towerDeg_pos s
    have := P.prime_d.pos
    positivity
  have hplace : |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) -
      log ((towerDeg s : ℝ) * √(P.d : ℝ))| ≤ P.constantBound vacuumBound := by
    have hv : v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b) =
        A * ((towerDeg s : ℝ) * √(P.d : ℝ)) := by
      rw [map_mul, map_mul, hu, hb, hder, P.q₁_def, heq]
      ring
    rw [hv, log_mul hA.ne' hscale, add_sub_cancel_right]
    exact hlogA.trans (P.sum_abs_log_norm_eval_cyclotomic_derivative_le_constantBound vacuumBound)
  have hcore := P.abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le s K hd vacuumBound (E := E)
  calc
    _ ≤ _ := abs_sub_le _ (log ((towerDeg s : ℝ) * √(P.d : ℝ))) _
    _ ≤ _ := by linarith

/-- **The size of the different at the infinite places, compared with the root discriminant**:
for `u` with `u · conj u = 1` and `b² = -d` in the CM field `E`, at every infinite place the
logarithmic size of `u · Φ′_{q₁(s)}(ζ) · b` differs from the logarithmic root discriminant by at
most twice the constant of the parameters, at every tower level. -/
theorem abs_log_apply_different_sub_log_rootDiscr_le (P : Parameters) (s : ℕ) (K : Type*)
    {E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [IsCMField E]
    [Algebra K E] [IsCyclotomicExtension {P.q₁ s} K E] (hd : (discr K).natAbs = P.d)
    (vacuumBound : ℝ≥0) (v : InfinitePlace E) {ζ u b : E}
    (hζ : IsPrimitiveRoot ζ (P.q₁ s)) (hu : u * complexConj E u = 1)
    (hb : b ^ 2 = -(P.d : E)) :
    |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) - log (rootDiscr E)| ≤
      2 * P.constantBound vacuumBound := by
  have hplace := P.abs_log_apply_different_sub_le_constantBound s v hζ hu hb vacuumBound
  have hcore := P.abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le s K hd vacuumBound (E := E)
  calc
    _ ≤ _ := abs_sub_le _ (log ((towerDeg s : ℝ) * √(P.d : ℝ))) _
    _ ≤ _ := by linarith

end TauCeti.OneSidedBound.Parameters
