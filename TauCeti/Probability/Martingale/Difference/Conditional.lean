/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# Conditional differences

The conditional differences of a function include its initial conditional expectation.
For a martingale, the conditional differences of `f n` agree almost everywhere with
`jumpDiff f j` simultaneously for `j ≤ n`, including the initial value at `j = 0`.
-/

public section

open MeasureTheory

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a martingale, the conditional differences of `f n` agree almost everywhere with
`jumpDiff f j` simultaneously for `j ≤ n`, including the initial value at `j = 0`. -/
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

variable [CompleteSpace E]

/-- For a martingale on a finite space, each difference is its own conditional difference. -/
theorem _root_.MeasureTheory.Martingale.ae_condDiff_jumpDiff_eq [DiscreteMeasurableSpace K]
    [Finite K] [IsFiniteMeasure ν]
    {f : ℕ → K → E} (hf : Martingale f F ν) :
    ∀ᵐ x ∂ν, ∀ j, condDiff ν F (jumpDiff f j) j x = jumpDiff f j x := by
  rw [ae_all_iff]
  intro j
  cases j with
  | zero =>
    have hd : jumpDiff f 0 = f 0 := funext (jumpDiff_zero f)
    have h₀ := condExp_of_stronglyMeasurable (μ := ν) (F.le 0) (hf.stronglyMeasurable 0)
      Integrable.of_finite
    exact .of_forall fun x ↦ by simp [hd, h₀]
  | succ j =>
    have hd : jumpDiff f (j + 1) = f (j + 1) - f j := funext (jumpDiff_succ f j)
    -- `E_{j+1}` fixes `f (j + 1) - f j`.
    have hj := condExp_of_stronglyMeasurable (μ := ν) (F.le (j + 1))
      ((hf.stronglyMeasurable (j + 1)).sub ((hf.stronglyMeasurable j).mono (F.mono j.le_succ)))
      Integrable.of_finite
    -- `E_j (f (j + 1) - f j) = f j - f j = 0`.
    have h₁ := hf.condExp_ae_eq (i := j) (j := j + 1) j.le_succ
    have h₂ : ν[f j | F j] = f j :=
      condExp_of_stronglyMeasurable (F.le _) (hf.stronglyMeasurable _) Integrable.of_finite
    have h₃ := condExp_sub (m := F j) (μ := ν) (Integrable.of_finite (f := f (j + 1)))
      (Integrable.of_finite (f := f j))
    filter_upwards [h₁, h₃] with x hx₁ hx₃
    simp only [condDiff_succ, hd, hj, hx₃, Pi.sub_apply, hx₁, h₂, sub_self, sub_zero]

end TauCeti
