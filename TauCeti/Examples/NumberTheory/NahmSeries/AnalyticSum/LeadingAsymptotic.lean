/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.LeadingAsymptotic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Examples for the leading asymptotics of Nahm sums

* For `A = 1` and `B = 0` the leading constant is `1`, in every rank.
* For the Rogers–Ramanujan sum, `A = 2` and `B = 0` in rank one, the leading constant is
  `φ / √(φ + 2) = 0.8506…`, with the golden ratio `φ`.
* The Rogers–Ramanujan sum is `O(exp (π² / (60 t)))` near `-1`.
-/

public section

namespace TauCeti.Examples

open Asymptotics Filter Matrix
open scoped Real Topology goldenRatio

/-- For the identity matrix and `B = 0` the leading constant is `1`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] :
    nahmLeadingConstant (1 : Matrix ι ι ℝ) 0 = 1 := by
  simp

/-- For the Rogers–Ramanujan sum the leading constant is `φ / √(φ + 2)`. -/
example : nahmLeadingConstant (2 : Matrix (Fin 1) (Fin 1) ℝ) 0 = φ / √(φ + 2) := by
  simp

/-- The Rogers–Ramanujan sum is `O(exp (π² / (60 t)))` on the radial path to `-1`. -/
example (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2) :
    ∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : ℤ, IsCoprime a (2 : ℕ) →
      ‖analyticNahmSum D ((a / (2 : ℕ) : ℝ) + Complex.I * ((t / (2 * π) : ℝ) : ℂ))‖ ≤
        C * Real.exp (π ^ 2 / (60 * t)) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_norm_analyticNahmSum_div_add_le D two_ne_zero
  refine ⟨C, hC.mono fun t ht a ha ↦ (ht a ha).trans_eq ?_⟩
  rw [hA, nahmRogersValue_two, Fintype.card_fin]
  congr 2
  push_cast
  field_simp
  norm_num

end TauCeti.Examples
