/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Translates of Dirichlet L-functions as Dirichlet series

For a Dirichlet character `ψ` modulo `Q` and `w : ℂ`, the arithmetic function
`DirichletCharacter.twistCoeff ψ w` has the value `ψ(n) n^w` at `n ≥ 1`, and `0` at `0`. For
every `z`, its L-series at `z` is the L-series of `ψ` at `z - w`
(`TauCeti.LSeries.LSeries_mul_natCast_cpow`), so for `Q ≠ 0` and `Re (z - w) > 1` it sums to the
Dirichlet L-function `LFunction ψ (z - w)`. Like `ψ`, it is supported on the integers coprime to
`Q`, and it takes the value `1` at `1`.

## Main definitions

* `DirichletCharacter.twistCoeff ψ w`: the arithmetic function `n ↦ ψ(n) n^w` for `n ≥ 1`, with
  the value `0` at `0`.

## Main results

* `DirichletCharacter.support_twistCoeff_subset`: `twistCoeff ψ w` is supported on the integers
  coprime to `Q`.
* `DirichletCharacter.LSeries_twistCoeff`, `DirichletCharacter.LSeriesSummable_twistCoeff_iff`:
  its L-series at `z` is the L-series of `ψ` at `z - w`.
* `DirichletCharacter.LSeriesHasSum_twistCoeff`: for `Q ≠ 0` and `Re (z - w) > 1`, its L-series
  at `z` sums to `LFunction ψ (z - w)`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapters 6 and 11, for Dirichlet
  characters and Dirichlet series.
-/

public section

open scoped LSeries.notation

namespace DirichletCharacter

variable {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (w : ℂ)

/-- The arithmetic function with value `ψ(n) n^w` at `n ≥ 1` (and `0` at `0`): the coefficients of
the L-series of `ψ` at `s - w`, as a function of `s`. -/
noncomputable def twistCoeff : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ ψ n * (n : ℂ) ^ w

/-- The value of `ψ.twistCoeff w` at `n ≠ 0` is `ψ(n) n^w`. -/
theorem twistCoeff_apply {n : ℕ} (hn : n ≠ 0) : ψ.twistCoeff w n = ψ n * (n : ℂ) ^ w :=
  TauCeti.toArithmeticFunction_apply _ hn

/-- The value of `ψ.twistCoeff w` at `1` is `1`. -/
@[simp]
theorem twistCoeff_apply_one : ψ.twistCoeff w 1 = 1 := by
  rw [twistCoeff_apply ψ w one_ne_zero, Nat.cast_one, map_one, Nat.cast_one, Complex.one_cpow,
    mul_one]

/-- Like `ψ`, the coefficients `ψ(n) n^w` vanish at the integers not coprime to `Q`. -/
theorem support_twistCoeff_subset : Function.support (ψ.twistCoeff w) ⊆ {n | n.Coprime Q} := by
  intro n h
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
  rw [Function.mem_support, twistCoeff_apply ψ w hn] at h
  by_contra hc
  exact h (by rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n Q).mp hc), zero_mul])

/-- The L-series of `twistCoeff ψ w` at `z` is the L-series of `ψ` at `z - w`. -/
theorem LSeries_twistCoeff (z : ℂ) : LSeries ↗(ψ.twistCoeff w) z = LSeries ↗ψ (z - w) := by
  rw [twistCoeff, LSeries_congr (fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn) z,
    TauCeti.LSeries.LSeries_mul_natCast_cpow]

/-- The L-series of `twistCoeff ψ w` converges absolutely at `z` exactly when the L-series of `ψ`
converges absolutely at `z - w`. -/
theorem LSeriesSummable_twistCoeff_iff {z : ℂ} :
    LSeriesSummable ↗(ψ.twistCoeff w) z ↔ LSeriesSummable ↗ψ (z - w) := by
  rw [twistCoeff, LSeriesSummable_congr z fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn,
    TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_iff]

/-- For `Q ≠ 0` and `Re (z - w) > 1`, the L-series of `twistCoeff ψ w` at `z` sums to the Dirichlet
L-function `LFunction ψ (z - w)`. -/
theorem LSeriesHasSum_twistCoeff [NeZero Q] {z : ℂ} (hz : 1 < (z - w).re) :
    LSeriesHasSum ↗(ψ.twistCoeff w) z (LFunction ψ (z - w)) := by
  rw [twistCoeff, LSeriesHasSum_congr z _ fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn,
    TauCeti.LSeries.LSeriesHasSum_mul_natCast_cpow_iff, LFunction_eq_LSeries ψ hz]
  exact (ψ.LSeriesSummable_of_one_lt_re hz).LSeriesHasSum

end DirichletCharacter
