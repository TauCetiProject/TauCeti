/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Conditional
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition

/-!
# Conditional differences as scalar matrices

The conditional differences of a terminal function include its initial conditional
expectation. On finite discrete sample spaces with a finite measure they act almost everywhere
by the real matrices `TauCeti.diffCoeff`, independently of the Banach fibre
(`TauCeti.ae_sum_diffCoeff_smul_eq`). The associated difference operator has an `L^∞` bound
with constant `2` (`TauCeti.eLpNorm_sum_diffCoeff_smul_top_le`). The conditional differences
and their relation to martingale increments are developed in
`TauCeti.Probability.Martingale.Difference.Conditional`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {K : Type*} {mK : MeasurableSpace K} {ν : Measure K}
  {F : Filtration ℕ mK}

/-- The matrix of the `j`-th conditional difference: `diffCoeff ν F j x y` is the value at `x` of
the `j`-th conditional difference of the point mass at `y`. -/
noncomputable def diffCoeff (ν : Measure K)
    (F : Filtration ℕ mK) (j : ℕ) (x y : K) : ℝ :=
  condDiff ν F (Set.indicator {y} (fun _ ↦ (1 : ℝ))) j x

/-- Unfolding lemma for `TauCeti.diffCoeff`. -/
theorem diffCoeff_def (j : ℕ) (x y : K) :
    diffCoeff ν F j x y = condDiff ν F (Set.indicator {y} (fun _ ↦ (1 : ℝ))) j x :=
  (rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The conditional differences are scalar matrices.** On a finite discrete space, the
conditional differences for a finite measure act on functions with values in every Banach space
by the matrices `diffCoeff ν F j`, for all `j` simultaneously almost everywhere. -/
theorem ae_sum_diffCoeff_smul_eq [DiscreteMeasurableSpace K] [Fintype K]
    [IsFiniteMeasure ν] (g : ℕ → K → E) :
    ∀ᵐ x ∂ν, ∀ j, ∑ y, diffCoeff ν F j x y • g j y = condDiff ν F (g j) j x := by
  classical
  rw [ae_all_iff]
  intro j
  filter_upwards [condExp_ae_eq_sum_smul ν (F j) (g j),
    condExp_ae_eq_sum_smul ν (F (j - 1)) (g j)] with x h₁ h₂
  simp only [diffCoeff_def, condDiff_def, h₁, h₂]
  split_ifs
  · simp
  · simp [sub_smul, Finset.sum_sub_distrib]

/-- **The difference matrix at the exponent `∞`.** For every Banach space `X`, the matrix of
`u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)` maps `L^∞(ν; X)` to `L^∞(ν ⊗ count; X)` with
constant `2`: every Banach space has martingale cotype `∞` with constant `2`. -/
theorem eLpNorm_sum_diffCoeff_smul_top_le [DiscreteMeasurableSpace K] [Fintype K]
    [IsFiniteMeasure ν] (n : ℕ) (u : K → E) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) ∞
      (ν.prod Measure.count) ≤ 2 * eLpNorm u ∞ ν := by
  have hcond : ∀ᵐ x ∂ν, ∀ j, ‖ν[u | F j] x‖ₑ ≤ eLpNorm u ∞ ν := by
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_le_eLpNormEssSup (f := ν[u | F j]) (μ := ν)] with x hx
    rw [← eLpNorm_exponent_top (.of_discrete : AEStronglyMeasurable ν[u | F j] ν)] at hx
    exact hx.trans (eLpNorm_condExp_le_eLpNorm u le_top)
  have hdiff : ∀ᵐ x ∂ν, ∀ j, ‖condDiff ν F u j x‖ₑ ≤ 2 * eLpNorm u ∞ ν := by
    filter_upwards [hcond] with x hx j
    cases j with
    | zero =>
      simpa only [condDiff_zero, two_mul] using
        (hx 0).trans (le_self_add : eLpNorm u ∞ ν ≤ eLpNorm u ∞ ν + eLpNorm u ∞ ν)
    | succ j =>
      rw [condDiff_succ, two_mul]
      exact eNorm_sub_le.trans (add_le_add (hx (j + 1)) (hx j))
  rw [eLpNorm_exponent_top (by fun_prop)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u),
    Measure.quasiMeasurePreserving_fst.ae hdiff] with z hz hz'
  rw [hz z.2]
  exact hz' z.2

end TauCeti
