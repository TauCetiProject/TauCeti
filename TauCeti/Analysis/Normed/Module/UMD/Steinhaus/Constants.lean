/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Steinhaus.Basic

/-!
# Optimal one-sided Steinhaus martingale constants

`TauCeti.UMD.betaSteinhaus E true p` and `TauCeti.UMD.betaSteinhaus E false p` are the
least upper and lower bounds for independent uniform unit-circle randomization on finite
probability filtrations. A finite optimal constant is attained, so bounds stated using
admissible constants can be applied at the optimum without an epsilon loss.

Each one-sided constant is at most the deterministic complex UMD constant at the same
finite exponent at least one. They vanish on the zero space. The infimum and attainment
argument follows the existing real-sign API in
`TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The least finite upper (`true`) or lower (`false`) Steinhaus bound on finite probability
filtrations, with value infinity when there is no finite admissible bound. -/
def betaSteinhaus (upper : Bool) (p : ℝ) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // SteinhausRandomBound E upper p C}, (C.val : ℝ≥0∞)

variable {E} {upper : Bool} {p : ℝ} {C : ℝ≥0}

/-- The infimum defining the optimal Steinhaus constant. -/
theorem betaSteinhaus_def : betaSteinhaus E upper p =
    ⨅ C : {C : ℝ≥0 // SteinhausRandomBound E upper p C}, (C.val : ℝ≥0∞) := (rfl)

/-- Every admissible Steinhaus bound bounds the optimum from above. -/
theorem SteinhausRandomBound.betaSteinhaus_le {C : ℝ≥0∞}
    (h : SteinhausRandomBound E upper p C) : betaSteinhaus E upper p ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  lift C to ℝ≥0 using hC
  rw [betaSteinhaus_def]
  exact iInf_le_of_le ⟨C, h⟩ le_rfl

/-- A lower bound for the optimal constant is precisely a lower bound for all admissible
finite Steinhaus bounds. -/
theorem le_betaSteinhaus_iff {b : ℝ≥0∞} : b ≤ betaSteinhaus E upper p ↔
    ∀ C : ℝ≥0, SteinhausRandomBound E upper p C → b ≤ C := by
  simp only [betaSteinhaus_def, le_iInf_iff, Subtype.forall]

/-- A finite constant is admissible exactly when it is at least the optimal Steinhaus
constant. In particular a finite optimal constant is attained. -/
theorem steinhausRandomBound_iff_betaSteinhaus_le :
    SteinhausRandomBound E upper p C ↔ betaSteinhaus E upper p ≤ C := by
  refine ⟨SteinhausRandomBound.betaSteinhaus_le, fun h ↦ ?_⟩
  rw [betaSteinhaus_def] at h
  have : Nonempty {D : ℝ≥0 // SteinhausRandomBound E upper p D} :=
    ENNReal.iInf_coe_lt_top.mp (h.trans_lt ENNReal.coe_lt_top)
  rw [steinhausRandomBound_iff]
  intro N μ _ F n d hd
  have hplain : eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ ≠ ∞ :=
    (eLpNorm_lt_top_of_finite .of_discrete).ne
  have hrandom : eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ d i x))
      (ENNReal.ofReal p) μ ≠ ∞ := (eLpNorm_lt_top_of_finite .of_discrete).ne
  have ht (D : {D : ℝ≥0 // SteinhausRandomBound E upper p D}) :=
    steinhausRandomBound_iff.mp D.property N μ F n d hd
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
  all_goals
    refine le_trans ?_ (mul_le_mul_left h _)
    rw [ENNReal.iInf_mul (by
      intro htop
      first | exact (hplain htop).elim | exact (hrandom htop).elim)]
    exact le_iInf ht

/-- A finite optimal Steinhaus constant is an admissible bound. -/
theorem steinhausRandomBound_betaSteinhaus_toNNReal (h : betaSteinhaus E upper p ≠ ∞) :
    SteinhausRandomBound E upper p (betaSteinhaus E upper p).toNNReal := by
  rw [steinhausRandomBound_iff_betaSteinhaus_le, ENNReal.coe_toNNReal h]

/-- Finiteness of the optimum is equivalent to existence of a finite Steinhaus bound. -/
theorem betaSteinhaus_ne_top_iff : betaSteinhaus E upper p ≠ ∞ ↔
    ∃ C : ℝ≥0, SteinhausRandomBound E upper p C := by
  rw [betaSteinhaus_def, ← lt_top_iff_ne_top, ENNReal.iInf_coe_lt_top, nonempty_subtype]

/-- The optimal Steinhaus constants vanish on the zero space. -/
@[simp]
theorem betaSteinhaus_of_subsingleton [Subsingleton E] : betaSteinhaus E upper p = 0 := by
  apply le_antisymm _ zero_le
  apply SteinhausRandomBound.betaSteinhaus_le (C := 0)
  rw [steinhausRandomBound_iff]
  intro N μ _ F n d _
  have hz : d = 0 := Subsingleton.elim _ _
  have hm : steinhausMoment p (fun _ : Fin n ↦ (0 : E)) = 0 := steinhausMoment_zero p n
  cases upper <;> simp [hz, hm]

/-- Each optimal Steinhaus constant is at most the deterministic complex UMD constant,
including when that constant is infinite. -/
theorem betaSteinhaus_le_beta (hp : 1 ≤ p) :
    betaSteinhaus E upper p ≤ beta ℂ E (ENNReal.ofReal p) :=
  le_beta_iff.mpr fun _ h ↦ (h.steinhausRandomBound hp upper).betaSteinhaus_le

/-- For `1 ≤ p`, the deterministic complex UMD constant is finite if and only if both
the upper and the lower optimal Steinhaus constants are finite. -/
theorem beta_ne_top_iff_betaSteinhaus_ne_top (hp : 1 ≤ p) :
    beta ℂ E (ENNReal.ofReal p) ≠ ∞ ↔
      betaSteinhaus E true p ≠ ∞ ∧ betaSteinhaus E false p ≠ ∞ := by
  refine ⟨fun h ↦ ⟨ne_top_of_le_ne_top h (betaSteinhaus_le_beta hp),
    ne_top_of_le_ne_top h (betaSteinhaus_le_beta hp)⟩, fun ⟨hu, hl⟩ ↦ ?_⟩
  have hC := (steinhausRandomBound_betaSteinhaus_toNNReal hl).cubeBound
    (steinhausRandomBound_betaSteinhaus_toNNReal hu)
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hC.beta_le

end TauCeti.UMD
