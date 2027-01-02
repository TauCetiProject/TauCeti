/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Order.Northcott.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Order.Northcott.Perturbation

/-!
# Finite changes of Dirichlet coefficients

Applications of Tauberian theorems can discard finitely many coefficients without changing
the normalized limit of the positive-index summatory function. This uses the constant-shift
principle in Delange, Généralisation du théorème de Ikehara, p. 213 and §5.2.1.

## Main results

* `tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq`: coefficients that agree cofinitely
  have the same limit of the summatory function divided by `X ^ a * Real.log X ^ k`.
* `tendsto_summatory_div_rpow_mul_log_pow_ite_lt_iff`: the case of a change below a cutoff `N`,
  stated as an equivalence.

Both assume `0 < a`, or `a = 0` and `0 < k`. For `a = 0` and `k = 0` the normalization is `1`,
and changing one positive-index coefficient by `δ` shifts the limit by `δ`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.LSeries

/-- Finite changes of coefficients preserve the limit of the positive-index summatory function
divided by `X ^ a * Real.log X ^ k`, where `k : ℕ` and either `0 < a` or `a = 0` and `0 < k`.
The limiting constant may be zero. This is the power-log specialization of
`TauCeti.tendsto_summatory_div_of_eventuallyEq`. -/
theorem tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq {c d : ℕ → ℝ} {a C : ℝ} {k : ℕ}
    (ha : 0 < a ∨ (a = 0 ∧ 0 < k)) (hcd : c =ᶠ[cofinite] d)
    (hc : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else d n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have hD : Tendsto (fun X : ℝ ↦ X ^ a * Real.log X ^ k) atTop atTop := by
    rcases ha with ha | ⟨rfl, hk⟩
    · have hp := tendsto_rpow_atTop ha
      have hlog : 1 ≤ᶠ[atTop] fun X : ℝ ↦ Real.log X ^ k :=
        (Real.tendsto_log_atTop.eventually_ge_atTop 1).mono fun _ h ↦ one_le_pow₀ h
      refine tendsto_atTop_mono' atTop ?_ hp
      filter_upwards [hp.eventually_ge_atTop 0, hlog] with X hX hlogX
      exact le_mul_of_one_le_right hX hlogX
    · have hlogPow : Tendsto (fun X : ℝ ↦ Real.log X ^ k) atTop atTop :=
        (tendsto_pow_atTop (α := ℝ) hk.ne').comp Real.tendsto_log_atTop
      simpa only [Real.rpow_zero, one_mul] using hlogPow
  exact tendsto_summatory_div_of_eventuallyEq (fun n : ℕ ↦ n) (tendsto_inv_atTop_zero.comp hD)
    (hcd.mono fun n h ↦ by rw [h]) hc

/-- For any cutoff `N : ℕ`, replacing the coefficients `g n` with `n < N` by arbitrary values
`f n` does not change whether the positive-index summatory function divided by
`X ^ a * Real.log X ^ k` tends to `C`, where either `0 < a` or `a = 0` and `0 < k`. -/
theorem tendsto_summatory_div_rpow_mul_log_pow_ite_lt_iff {f g : ℕ → ℝ} {a C : ℝ} {k : ℕ}
    (ha : 0 < a ∨ (a = 0 ∧ 0 < k)) (N : ℕ) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else if n < N then f n else g n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) ↔
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else g n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have heq : (fun n ↦ if n < N then f n else g n) =ᶠ[cofinite] g := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [not_lt.mpr hn]
  exact ⟨tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq ha heq,
    tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq ha heq.symm⟩

end TauCeti.LSeries
