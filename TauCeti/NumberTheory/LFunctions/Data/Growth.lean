/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.Comparison
public import TauCeti.NumberTheory.LSeries.CoefficientGrowth
import TauCeti.NumberTheory.LSeries.Continuity

/-!
# Average coefficient growth of analytic L-function cards

`HasAverageCoefficientGrowth` requires `∑_{1 ≤ k ≤ n} ‖a(k)‖ = O(n ^ t)` for
every `t > 1`, the usual `O(n ^ (1 + ε))` bound. This is an average absolute bound,
not cancellation of coefficient sums or a pointwise Ramanujan bound. It is
independent of the coefficient at zero and is equivalent to the abscissa of
absolute convergence being at most one. Thus it supplies absolute convergence
on the half-plane used by `HasDirichletAgreement`, without imposing any
continuation or functional equation. Using `LSeriesSummable.isBounded_image_LSeries`,
`HasAverageCoefficientGrowth.isBounded_image_LSeries` gives boundedness of the L-series image
of each closed half-plane `Re s ≥ 1 + δ` with `δ > 0`.

Duality and `EqOffZero` preserve this predicate. Uniformly bounded positive-index
coefficients provide a sufficient criterion, as for zeta and Dirichlet characters, and so does a
coefficientwise norm bound by a card that already has average growth
(`HasAverageCoefficientGrowth.of_norm_coeff_le_norm_coeff`), as for ideal weights bounded by the
ideal counts of the Dedekind zeta function.
-/

public section

open Asymptotics Filter Finset
open scoped Topology

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-- The absolute coefficient sums have growth `O(n ^ (1 + ε))` for every `ε > 0`.
No condition is imposed on the coefficient at zero. -/
def HasAverageCoefficientGrowth (d : AnalyticLFunctionData) : Prop :=
  ∀ t : ℝ, 1 < t →
    (fun n ↦ ∑ k ∈ Icc 1 n, ‖d.coeff k‖) =O[atTop] fun n ↦ (n : ℝ) ^ t

variable {d e : AnalyticLFunctionData}

/-- The defining bound on positive-index absolute coefficient sums. -/
theorem hasAverageCoefficientGrowth_def :
    d.HasAverageCoefficientGrowth ↔ ∀ t : ℝ, 1 < t →
      (fun n ↦ ∑ k ∈ Icc 1 n, ‖d.coeff k‖) =O[atTop] fun n ↦ (n : ℝ) ^ t := (Iff.rfl)

/-- Average absolute coefficient growth is exactly an upper bound of one on the
abscissa of absolute convergence. -/
theorem hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le :
    d.HasAverageCoefficientGrowth ↔ LSeries.abscissaOfAbsConv d.coeff ≤ 1 := by
  exact (TauCeti.LSeries.abscissaOfAbsConv_le_iff_sum_norm_isBigO zero_le_one).symm

/-- The growth bound supplies the absolute convergence required on `Re s > 1`. -/
theorem HasAverageCoefficientGrowth.LSeriesSummable (h : d.HasAverageCoefficientGrowth)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable d.coeff s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le.mp h).trans_lt (by exact_mod_cast hs))

/-- Under average coefficient growth, the image of the closed half-plane `σ ≤ Re s` under
the L-series is bounded for every real `σ > 1`. -/
theorem HasAverageCoefficientGrowth.isBounded_image_LSeries (h : d.HasAverageCoefficientGrowth)
    {σ : ℝ} (hσ : 1 < σ) :
    Bornology.IsBounded (LSeries d.coeff '' {s : ℂ | σ ≤ s.re}) := by
  have hsum : _root_.LSeriesSummable d.coeff (σ : ℂ) :=
    h.LSeriesSummable (by exact_mod_cast hσ)
  simpa only [Complex.ofReal_re] using hsum.isBounded_image_LSeries

/-- Coefficient growth is unchanged by conjugating the card. -/
theorem HasAverageCoefficientGrowth.dual (h : d.HasAverageCoefficientGrowth) :
    d.dual.HasAverageCoefficientGrowth := by
  intro t ht
  simpa only [dual_coeff, Complex.norm_conj] using h t ht

@[simp]
theorem hasAverageCoefficientGrowth_dual_iff :
    d.dual.HasAverageCoefficientGrowth ↔ d.HasAverageCoefficientGrowth :=
  ⟨fun h ↦ by simpa using h.dual, HasAverageCoefficientGrowth.dual⟩

/-- Comparison away from coefficient zero preserves the average growth bound. -/
theorem EqOffZero.hasAverageCoefficientGrowth (h : d.EqOffZero e)
    (hd : d.HasAverageCoefficientGrowth) : e.HasAverageCoefficientGrowth := by
  intro t ht
  have heq : (fun n ↦ ∑ k ∈ Icc 1 n, ‖d.coeff k‖) =
      (fun n ↦ ∑ k ∈ Icc 1 n, ‖e.coeff k‖) := by
    funext n
    apply sum_congr rfl
    intro k hk
    rw [h.coeff_eq k (by have := (mem_Icc.mp hk).1; omega)]
  rw [← heq]
  exact hd t ht

/-- Average growth is an invariant of cards compared by `EqOffZero`. -/
theorem EqOffZero.hasAverageCoefficientGrowth_iff (h : d.EqOffZero e) :
    d.HasAverageCoefficientGrowth ↔ e.HasAverageCoefficientGrowth :=
  ⟨h.hasAverageCoefficientGrowth, h.symm.hasAverageCoefficientGrowth⟩

/-- A uniform bound on the positive-index coefficients implies average growth.
The unused coefficient at zero need not obey this bound. -/
theorem hasAverageCoefficientGrowth_of_norm_coeff_le (h : ∃ C : ℝ,
    ∀ n : ℕ, n ≠ 0 → ‖d.coeff n‖ ≤ C) : d.HasAverageCoefficientGrowth :=
  hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le.mpr
    (LSeries.abscissaOfAbsConv_le_of_le_const h)

/-- Average growth passes to a card whose positive-index coefficients are dominated in norm by
those of a card with average growth. The coefficients at zero are not compared. -/
theorem HasAverageCoefficientGrowth.of_norm_coeff_le_norm_coeff
    (he : e.HasAverageCoefficientGrowth) (h : ∀ n : ℕ, n ≠ 0 → ‖d.coeff n‖ ≤ ‖e.coeff n‖) :
    d.HasAverageCoefficientGrowth := by
  intro t ht
  refine (isBigO_of_le _ fun n ↦ ?_).trans (he t ht)
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact sum_le_sum fun k hk ↦ h k (by have := (mem_Icc.mp hk).1; omega)

end TauCeti.LFunctions.AnalyticLFunctionData
