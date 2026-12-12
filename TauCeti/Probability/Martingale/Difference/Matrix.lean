/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition

/-!
# Conditional differences as scalar matrices

The conditional differences of a terminal function include its initial conditional
expectation. On finite discrete measure spaces they act almost everywhere by the real
matrices `TauCeti.diffCoeff`, independently of the Banach fibre. For a martingale, the
conditional differences of its terminal value recover its increments almost everywhere.
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {K : Type*} {mK : MeasurableSpace K} {ν : Measure K}
  {F : Filtration ℕ mK}

/-- The `j`-th conditional difference of a function `g`: `E₀ g` for `j = 0` and
`E_j g - E_{j-1} g` for `j ≥ 1`, where `E_j` is the conditional expectation given `F j`. -/
noncomputable def condDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure K) (F : Filtration ℕ mK) (g : K → E) (j : ℕ) (x : K) : E :=
  ν[g | F j] x - if j = 0 then 0 else ν[g | F (j - 1)] x

section condDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unfolding lemma for `TauCeti.condDiff`. -/
theorem condDiff_def (g : K → E) (j : ℕ) (x : K) :
    condDiff ν F g j x = ν[g | F j] x - if j = 0 then 0 else ν[g | F (j - 1)] x :=
  (rfl)

/-- The initial conditional difference is `E₀ g`. -/
@[simp]
theorem condDiff_zero (g : K → E) (x : K) : condDiff ν F g 0 x = ν[g | F 0] x := by
  simp [condDiff_def]

/-- The conditional difference of index `j + 1` is `E_{j+1} g - E_j g`. -/
@[simp]
theorem condDiff_succ (g : K → E) (j : ℕ) (x : K) :
    condDiff ν F g (j + 1) x = ν[g | F (j + 1)] x - ν[g | F j] x := by
  simp [condDiff_def]

/-- The conditional differences of `g` are the differences of the martingale `j ↦ E_j g`. -/
theorem condDiff_eq_jumpDiff (g : K → E) (j : ℕ) (x : K) :
    condDiff ν F g j x = jumpDiff (fun i ↦ ν[g | F i]) j x := by
  cases j <;> simp

end condDiff

/-- The matrix of the `j`-th conditional difference: `diffCoeff ν F j x y` is the value at `x` of
the `j`-th conditional difference of the point mass at `y`. -/
noncomputable def diffCoeff [Fintype K] [DecidableEq K] (ν : Measure K)
    (F : Filtration ℕ mK) (j : ℕ) (x y : K) : ℝ :=
  condDiff ν F (fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ)) j x y

/-- Unfolding lemma for `TauCeti.diffCoeff`. -/
theorem diffCoeff_def [Fintype K] [DecidableEq K] (j : ℕ) (x y : K) :
    diffCoeff ν F j x y = condDiff ν F (fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ)) j x y :=
  (rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The conditional differences are scalar matrices.** On a finite discrete space, the
conditional differences act on functions with values in every Banach space by the matrices
`diffCoeff ν F j`, for all `j` simultaneously almost everywhere. -/
theorem ae_sum_diffCoeff_smul_eq [DiscreteMeasurableSpace K] [Fintype K] [DecidableEq K]
    [IsFiniteMeasure ν] (g : ℕ → K → E) :
    ∀ᵐ x ∂ν, ∀ j, ∑ y, diffCoeff ν F j x y • g j y = condDiff ν F (g j) j x := by
  rw [ae_all_iff]
  intro j
  filter_upwards [condExp_ae_eq_sum_smul ν (F j) (g j),
    condExp_ae_eq_sum_smul ν (F (j - 1)) (g j)] with x h₁ h₂
  simp only [diffCoeff_def, condDiff_def, h₁, h₂, Pi.sub_apply]
  split_ifs
  · simp
  · simp [sub_smul, Finset.sum_sub_distrib]

omit [CompleteSpace E] in
/-- For a martingale, the conditional differences of the terminal value are its differences. -/
theorem _root_.MeasureTheory.Martingale.ae_condDiff_eq_jumpDiff {f : ℕ → K → E}
    (hf : Martingale f F ν) {n : ℕ} :
    ∀ᵐ x ∂ν, ∀ j ≤ n, condDiff ν F (f n) j x = jumpDiff f j x := by
  have h : ∀ᵐ x ∂ν, ∀ j, j ≤ n → ν[f n | F j] x = f j x := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ≤ n
    · filter_upwards [hf.condExp_ae_eq hj] with x hx using fun _ ↦ hx
    · exact .of_forall fun _ h ↦ absurd h hj
  filter_upwards [h] with x hx j hj
  cases j with
  | zero => simp [hx 0 hj]
  | succ j => simp [hx (j + 1) hj, hx j (by omega)]

end TauCeti
