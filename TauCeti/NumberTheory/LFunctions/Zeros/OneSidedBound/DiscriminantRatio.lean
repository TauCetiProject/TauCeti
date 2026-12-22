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
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Root discriminant normalization of the cyclotomic different

Let `K` be a number field whose discriminant is coprime to the level `q₁(s) = q₀ · towerDeg s`
of the parameters and whose root discriminant is at most `√d`, for instance `|d_K| = d`, and let
`E/K` be the cyclotomic extension of level `q₁(s)`. The tower degree adds no new prime divisors
to `q₀`, so `rd(E) = rd(K) · towerDeg s · rd(ℚ(μ_{q₀}))`
(`rootDiscr_eq_rootDiscr_mul_towerDeg_mul`, in `OneSidedBound/RootDiscriminant`). Since
`1 ≤ rd(K) ≤ √d`, the scale `towerDeg s · √d` has logarithm within the constant of the parameters
of `log rd(E)` (`abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le`). At an infinite place, the
different expression `u · Φ′_{q₁(s)}(ζ) · b` has that scale up to the same constant, so its
logarithm differs from that of the root discriminant by at most twice the constant, at every
tower level (`abs_log_apply_different_sub_log_rootDiscr_le` for a CM field with `|d_K| = d`, and
`abs_log_apply_different_sub_log_rootDiscr_le_of_apply_eq` from the two estimates on `K` and the
sizes of `u` and `b` at the place alone). The expression need not generate the different ideal.

This is `New.Parameters.abs_log_deltaE_sub_log_rootDiscr_le` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean at `72fead1`. Adapted from
Tau Ceti PR #48353 by sqrt-of-2.
-/

public section

open Module NumberField NumberField.IsCMField Polynomial Real
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- For `E/K` cyclotomic of level `q₁(s)` over a number field whose discriminant is coprime to
the level and whose root discriminant is at most `√d`, the logarithm of the scale
`towerDeg s · √d` is within the constant of the parameters of `log rd(E)`. -/
theorem abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le (P : Parameters) (s : ℕ) (K : Type*)
    {E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    [IsCyclotomicExtension {P.q₁ s} K E] (hcop : (discr K).natAbs.Coprime (P.q₁ s))
    (hrd : rootDiscr K ≤ √(P.d : ℝ)) (vacuumBound : ℝ≥0) :
    |log ((towerDeg s : ℝ) * √(P.d : ℝ)) - log (rootDiscr E)| ≤
      P.constantBound vacuumBound := by
  let F := CyclotomicField P.q₀ ℚ
  have : NeZero P.q₀ := ⟨P.q₀_ne_zero⟩
  have : IsCyclotomicExtension {P.q₀} ℚ F := CyclotomicField.isCyclotomicExtension P.q₀ ℚ
  have hF := TauCeti.NumberField.one_le_rootDiscr F
  have hK := TauCeti.NumberField.one_le_rootDiscr K
  have hKd : log (rootDiscr K) ≤ log √(P.d : ℝ) := log_le_log (by linarith) hrd
  have hFq : log (rootDiscr F) ≤ P.q₀ :=
    (log_le_log (by linarith) (IsCyclotomicExtension.Rat.rootDiscr_le _ F)).trans
      (log_le_self (Nat.cast_nonneg _))
  have hq := P.q₀_le_constantBound vacuumBound
  have hd1 : (1 : ℝ) ≤ P.d := by exact_mod_cast P.prime_d.one_lt.le
  have hlogd : log √(P.d : ℝ) ≤ P.constantBound vacuumBound := by
    rw [log_sqrt (by linarith)]
    linarith [P.log_d_le_constantBound vacuumBound, log_nonneg hd1]
  have hT : (0 : ℝ) < towerDeg s := by exact_mod_cast towerDeg_pos s
  have hsplit : log ((towerDeg s : ℝ) * √(P.d : ℝ)) - log (rootDiscr E) =
      log √(P.d : ℝ) - log (rootDiscr K) - log (rootDiscr F) := by
    rw [P.rootDiscr_eq_rootDiscr_mul_towerDeg_mul s E hcop, log_mul hT.ne' (by positivity),
      log_mul (by positivity) (by linarith), log_mul (by linarith) hT.ne']
    ring
  rw [hsplit, abs_le]
  constructor <;> linarith [log_nonneg hF, log_nonneg hK]

/-- Let `K` have discriminant coprime to the level and root discriminant at most `√d`. At an
infinite place `v` where `v u = 1` and `v b = √d`, the logarithmic size of the different
expression `u · Φ′_{q₁(s)}(ζ) · b` differs from the logarithmic root discriminant by at most
twice the constant of the parameters, at every tower level. -/
theorem abs_log_apply_different_sub_log_rootDiscr_le_of_apply_eq (P : Parameters) (s : ℕ)
    (K : Type*) {E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    [IsCyclotomicExtension {P.q₁ s} K E] (hcop : (discr K).natAbs.Coprime (P.q₁ s))
    (hrd : rootDiscr K ≤ √(P.d : ℝ)) (vacuumBound : ℝ≥0) (v : InfinitePlace E)
    {ζ u b : E} (hζ : IsPrimitiveRoot ζ (P.q₁ s)) (hu : v u = 1) (hb : v b = √(P.d : ℝ)) :
    |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) - log (rootDiscr E)| ≤
      2 * P.constantBound vacuumBound := by
  have hplace :=
    P.abs_log_apply_different_sub_le_constantBound_of_apply_eq s v hζ hu hb vacuumBound
  have hcore := P.abs_log_towerDeg_mul_sqrt_sub_log_rootDiscr_le s K hcop hrd vacuumBound (E := E)
  calc
    _ ≤ _ := abs_sub_le _ (log ((towerDeg s : ℝ) * √(P.d : ℝ))) _
    _ ≤ _ := by linarith

/-- **The size of the different at the infinite places, compared with the root discriminant**:
over a base field `K` with `|d_K| = d`, for `u` with `u · conj u = 1` and `b² = -d` in the CM
field `E`, at every infinite place the
logarithmic size of `u · Φ′_{q₁(s)}(ζ) · b` differs from the logarithmic root discriminant by at
most twice the constant of the parameters, at every tower level. -/
theorem abs_log_apply_different_sub_log_rootDiscr_le (P : Parameters) (s : ℕ) (K : Type*)
    {E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [IsCMField E]
    [Algebra K E] [IsCyclotomicExtension {P.q₁ s} K E] (hd : (discr K).natAbs = P.d)
    (vacuumBound : ℝ≥0) (v : InfinitePlace E) {ζ u b : E}
    (hζ : IsPrimitiveRoot ζ (P.q₁ s)) (hu : u * complexConj E u = 1)
    (hb : b ^ 2 = -(P.d : E)) :
    |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) - log (rootDiscr E)| ≤
      2 * P.constantBound vacuumBound :=
  P.abs_log_apply_different_sub_log_rootDiscr_le_of_apply_eq s K
    (hd ▸ (P.coprime_q₁_d s).symm) (hd ▸ TauCeti.NumberField.rootDiscr_le_sqrt_natAbs_discr K)
    vacuumBound v hζ (v.apply_eq_one_of_mul_complexConj_eq_one hu)
    (v.apply_eq_sqrt_of_sq_eq_neg_natCast hb)

end TauCeti.OneSidedBound.Parameters
