/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Finset

/-!
# Moments of a sum of squares

If real random variables `Xₖ` satisfy moment bounds `𝔼 Xₖ ^ (2m) ≤ C Aₖ ^ m`, then
`𝔼 (∑ k, Xₖ ^ 2) ^ m ≤ C (∑ k, Aₖ) ^ m`. This is Jensen's inequality for `t ↦ t ^ m` with
weights `Aₖ / ∑ k, Aₖ`. It combines coordinatewise moment bounds into a bound for the norm of a
vector, as in Khintchine's inequality for vectors of an inner product space.

## Main declarations

* `TauCeti.integral_sum_sq_pow_le`: the combined moment bound.
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounds `𝔼 Xₖ ^ (2m) ≤ C Aₖ ^ m` on real random variables combine into
`𝔼 (∑ k, Xₖ ^ 2) ^ m ≤ C (∑ k, Aₖ) ^ m`. This is Jensen's inequality for `t ↦ t ^ m` with
weights `Aₖ / ∑ k, Aₖ`. -/
theorem integral_sum_sq_pow_le {κ : Type*} [Fintype κ]
    {X : κ → Ω → ℝ} {A : κ → ℝ} {C : ℝ} {m : ℕ} (hm : m ≠ 0) (hA : ∀ k, 0 ≤ A k)
    (hint : ∀ k, Integrable (fun ω ↦ X k ω ^ (2 * m)) μ)
    (hmom : ∀ k, ∫ ω, X k ω ^ (2 * m) ∂μ ≤ C * A k ^ m) :
    ∫ ω, (∑ k, X k ω ^ 2) ^ m ∂μ ≤ C * (∑ k, A k) ^ m := by
  -- Where `A k = 0`, the moment bound forces `X k = 0` almost everywhere.
  have hX : ∀ᵐ ω ∂μ, ∀ k, A k = 0 → X k ω = 0 := by
    have hnn (k : κ) : 0 ≤ fun ω ↦ X k ω ^ (2 * m) := fun ω ↦ (even_two_mul m).pow_nonneg _
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : A k = 0
    · have h0 : ∫ ω, X k ω ^ (2 * m) ∂μ = 0 :=
        le_antisymm (by simpa [hk, zero_pow hm] using hmom k) (integral_nonneg (hnn k))
      filter_upwards [(integral_eq_zero_iff_of_nonneg (hnn k) (hint k)).1 h0] with ω hω _
      exact pow_eq_zero_iff (by omega) |>.1 hω
    · exact ae_of_all _ fun ω h ↦ absurd h hk
  set T := ∑ k, A k
  rcases (sum_nonneg fun k _ ↦ hA k : 0 ≤ T).eq_or_lt with hT | hT
  · have hA0 (k : κ) : A k = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ hA k).1 hT.symm k (mem_univ k)
    rw [show T = 0 from hT.symm, zero_pow hm, mul_zero]
    refine (integral_congr_ae (g := 0) (hX.mono fun ω hω ↦ ?_)).le.trans (by simp)
    simp [hω _ (hA0 _), zero_pow hm]
  have hT0 : T ≠ 0 := hT.ne'
  -- The terms with `A k = 0` vanish on both sides, so they need no special treatment below.
  have hw (k : κ) (ω : Ω) (hω : ∀ k, A k = 0 → X k ω = 0) :
      A k / T * (T / A k * X k ω ^ 2) = X k ω ^ 2 := by
    rcases (hA k).eq_or_lt with h | h
    · simp [hω k h.symm]
    · field_simp
  have hpt (ω : Ω) (hω : ∀ k, A k = 0 → X k ω = 0) :
      (∑ k, X k ω ^ 2) ^ m ≤ ∑ k, A k / T * ((T / A k) ^ m * X k ω ^ (2 * m)) := by
    have := Real.pow_arith_mean_le_arith_mean_pow univ (fun k ↦ A k / T)
      (fun k ↦ T / A k * X k ω ^ 2) (fun k _ ↦ div_nonneg (hA k) hT.le)
      (by rw [← sum_div, div_self hT0]) (fun k _ ↦ by have := hA k; positivity) m
    simpa only [hw _ _ hω, mul_pow, pow_mul] using this
  calc ∫ ω, (∑ k, X k ω ^ 2) ^ m ∂μ
      ≤ ∫ ω, ∑ k, A k / T * ((T / A k) ^ m * X k ω ^ (2 * m)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
          (integrable_finsetSum _ fun k _ ↦ ((hint k).const_mul _).const_mul _) (hX.mono hpt)
    _ = ∑ k, A k / T * ((T / A k) ^ m * ∫ ω, X k ω ^ (2 * m) ∂μ) := by
        rw [integral_finsetSum _ fun k _ ↦ ((hint k).const_mul _).const_mul _]
        simp only [integral_const_mul]
    _ ≤ ∑ k, A k / T * ((T / A k) ^ m * (C * A k ^ m)) := by
        gcongr with k
        · exact div_nonneg (hA k) hT.le
        · exact pow_nonneg (div_nonneg hT.le (hA k)) m
        · exact hmom k
    _ = ∑ k, A k / T * (C * T ^ m) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rcases (hA k).eq_or_lt with h | h
        · simp [← h]
        · rw [div_pow]
          field_simp
    _ = C * T ^ m := by rw [← sum_mul, ← sum_div, div_self hT0, one_mul]

end TauCeti
