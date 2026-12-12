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
by the real matrices `TauCeti.diffCoeff`, independently of the Banach fibre. For a martingale, the
conditional differences of `f n` recover its increments almost everywhere for `j ≤ n`,
including the initial value at `j = 0`.
-/

public section

open MeasureTheory Finset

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
  have hproj (i : ℕ) : ∀ᵐ x ∂ν, ∀ y : K,
      ν[fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ) | F i] x y =
        ν[Set.indicator {y} (fun _ ↦ (1 : ℝ)) | F i] x := by
    rw [ae_all_iff]
    intro y
    have hind : (fun z : K ↦ (Pi.single z (1 : ℝ) : K → ℝ) y) =
        Set.indicator {y} (fun _ ↦ (1 : ℝ)) := by
      funext z
      simp [Pi.single_apply, Set.indicator, eq_comm]
    have h := (ContinuousLinearMap.proj y : (K → ℝ) →L[ℝ] ℝ).comp_condExp_comm
      (m := F i) (μ := ν) (f := fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ))
      Integrable.of_finite
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, hind] at h
    filter_upwards [h] with x hx using hx
  rw [ae_all_iff]
  intro j
  filter_upwards [condExp_ae_eq_sum_smul ν (F j) (g j),
    condExp_ae_eq_sum_smul ν (F (j - 1)) (g j), hproj j, hproj (j - 1)]
    with x h₁ h₂ h₃ h₄
  simp only [diffCoeff_def, condDiff_def, h₁, h₂]
  simp_rw [h₃, h₄]
  split_ifs
  · simp
  · simp [sub_smul, Finset.sum_sub_distrib]

end TauCeti
