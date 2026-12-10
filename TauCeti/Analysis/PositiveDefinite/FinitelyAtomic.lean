/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.CircleMoment
import TauCeti.Analysis.Bochner.Herglotz
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Positive-definite sequences with a singular Toeplitz section

By Herglotz's theorem a positive-definite sequence `φ : ℤ → ℂ` is the moment sequence
`φ k = ∫ zᵏ dμ(z)` of a finite measure `μ` on the unit circle. If its Toeplitz section of size
`n + 1` is not positive definite, then some set of at most `n` points carries `μ`, so `μ` is a
finite sum of point masses: `φ k = ∑_{z ∈ s} w z zᵏ` for every `k : ℤ`, with at most `n` distinct
points `z` and positive weights `w z`. The Toeplitz section of size `m` of `φ` then has rank
`min m |s|`, so the ranks grow by one with the size until they reach the number of atoms, and stay
there.

## Main results

* `TauCeti.exists_finset_of_not_posDef_toeplitzSection`: a positive-definite sequence with a
  singular Toeplitz section of size `n + 1` is the moment sequence of at most `n` positive point
  masses on the circle, and the rank of its section of size `m` is `min m |s|`.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ComplexOrder

namespace TauCeti

/-- **Singular Toeplitz sections and finitely many atoms.** If `φ : ℤ → ℂ` is positive definite
and its Toeplitz section of size `n + 1` is not positive definite, then there are a set `s` of at
most `n` points of the circle and weights `w` positive on `s` with `φ k = ∑_{z ∈ s} w z zᵏ` for
every `k : ℤ`; moreover the section of every size `m` has rank `min m |s|`. -/
theorem exists_finset_of_not_posDef_toeplitzSection {φ : ℤ → ℂ} (hφ : IsPositiveDefiniteSub φ)
    {n : ℕ} (hn : ¬(toeplitzSection φ (n + 1)).PosDef) :
    ∃ (s : Finset Circle) (w : Circle → ℝ), s.card ≤ n ∧ (∀ z ∈ s, 0 < w z) ∧
      (∀ k : ℤ, φ k = ∑ z ∈ s, (w z : ℂ) * (z : ℂ) ^ k) ∧
      ∀ m : ℕ, (toeplitzSection φ m).rank = min m s.card := by
  classical
  obtain ⟨μ, hfin, hμ⟩ := exists_isFiniteMeasure_integral_zpow_eq φ hφ
  have hφμ : φ = circleMoment μ := funext fun k ↦ (hμ k).trans (circleMoment_def μ k).symm
  -- the section of size `n + 1` of the moments of `μ` is singular, so fewer than `n + 1` points
  -- carry `μ`
  obtain ⟨t, ht, htn⟩ := not_forall₂.mp <|
    (posDef_toeplitzSection_circleMoment_iff μ (n + 1)).not.mp (hφμ ▸ hn)
  -- keep the points of positive mass, with their masses as weights
  set s := t.filter fun z ↦ 0 < μ.real {z}
  have hrep (k : ℤ) : φ k = ∑ z ∈ s, (μ.real {z} : ℂ) * (z : ℂ) ^ k := by
    have hint : IntegrableOn (fun z : Circle ↦ (z : ℂ) ^ k) t μ :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop (disch := simp))
        (.of_compactSpace _)).integrableOn
    have hμt : ∫ z : Circle, (z : ℂ) ^ k ∂μ = ∫ z in t, (z : ℂ) ^ k ∂μ := by
      rw [restrict_eq_self_of_ae_mem (ae_iff.mpr ht)]
    rw [hμ, hμt, setIntegral_finset t hint, Finset.sum_filter_of_ne fun z _ hz ↦
      (measureReal_nonneg).lt_of_ne' fun h0 ↦ hz (by simp [h0])]
    simp [Complex.real_smul]
  have hw (z : Circle) (hz : z ∈ s) : 0 < μ.real {z} := (Finset.mem_filter.mp hz).2
  refine ⟨s, fun z ↦ μ.real {z},
    (Finset.card_filter_le _ _).trans (Nat.lt_succ_iff.mp (not_le.mp htn)), hw, hrep, fun m ↦ ?_⟩
  rw [funext hrep]
  exact rank_toeplitzSection_sum_mul_zpow hw m

end TauCeti
