/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic

/-!
# Optimal randomized constants on finite probability filtrations

`TauCeti.UMD.betaRandom E true p` and `TauCeti.UMD.betaRandom E false p` are the least
upper and lower randomized martingale bounds, respectively. Their tests range over finite
probability spaces with arbitrary atom masses, rather than only binary filtrations. A finite
optimal constant is attained. Each constant decreases under finite representability, so the
two one-sided estimates can be transported independently.

The infimum and attainment construction follows the deterministic cube-constant API in
`TauCeti.Analysis.Normed.Module.UMD.Basic`.

The constants are infinity if no finite bound exists and zero at exponent zero or on the zero
space. On a nonzero space they are at least one at every nonzero exponent. No identification
with a one-sided dyadic constant is asserted.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 282–286, and §4.3, pp. 307–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The least finite upper (`true`) or lower (`false`) randomized bound, tested on all finite
probability filtrations with arbitrary atom masses. The value is infinity if no finite bound
exists. -/
def betaRandom (upper : Bool) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // RandomBound E upper p C}, (C.val : ℝ≥0∞)

variable {E} {upper : Bool} {p : ℝ≥0∞} {C : ℝ≥0}

/-- The infimum defining the optimal finite-probability randomized constant. -/
theorem betaRandom_def : betaRandom E upper p =
    ⨅ C : {C : ℝ≥0 // RandomBound E upper p C}, (C.val : ℝ≥0∞) := (rfl)

/-- Each admissible finite randomized bound bounds the optimum from above. -/
theorem RandomBound.betaRandom_le (h : RandomBound E upper p C) :
    betaRandom E upper p ≤ C := by
  rw [betaRandom_def]
  exact iInf_le_of_le ⟨C, h⟩ le_rfl

/-- Lower bounds on the optimal randomized constant are exactly lower bounds on all admissible
finite constants. -/
theorem le_betaRandom_iff {b : ℝ≥0∞} : b ≤ betaRandom E upper p ↔
    ∀ C : ℝ≥0, RandomBound E upper p C → b ≤ C := by
  simp only [betaRandom_def, le_iInf_iff, Subtype.forall]

/-- A finite randomized bound is admissible exactly when it is at least the optimal constant.
In particular, a finite optimal constant is attained. -/
theorem randomBound_iff_betaRandom_le :
    RandomBound E upper p C ↔ betaRandom E upper p ≤ C := by
  refine ⟨RandomBound.betaRandom_le, fun h ↦ ?_⟩
  rw [betaRandom_def] at h
  obtain ⟨D, _⟩ := iInf_lt_iff.mp (h.trans_lt ENNReal.coe_lt_top :
    (⨅ D : {D : ℝ≥0 // RandomBound E upper p D}, (D.val : ℝ≥0∞)) < ∞)
  have : Nonempty {D : ℝ≥0 // RandomBound E upper p D} := ⟨D⟩
  rw [randomBound_iff]
  intro N μ _ F n d hd
  have hplain : eLpNorm (fun ω ↦ ∑ i, d i ω) p μ ≠ ∞ :=
    (eLpNorm_lt_top_of_finite .of_discrete).ne
  have hrandom : rademacherELpNorm d p μ ≠ ∞ := by
    rw [rademacherELpNorm_eq_eLpNorm_prod d p μ (fun _ ↦ .of_discrete)]
    exact (eLpNorm_lt_top_of_finite .of_discrete).ne
  have htest (D : {D : ℝ≥0 // RandomBound E upper p D}) :=
    (randomBound_iff upper p D.val).mp D.property N μ F n d hd
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htest ⊢
  all_goals
    refine le_trans ?_ (mul_le_mul_left h _)
    rw [ENNReal.iInf_mul (by simp_all)]
    exact le_iInf htest

/-- A finite optimal randomized constant is itself admissible. -/
theorem randomBound_betaRandom_toNNReal (h : betaRandom E upper p ≠ ∞) :
    RandomBound E upper p (betaRandom E upper p).toNNReal := by
  rw [randomBound_iff_betaRandom_le, ENNReal.coe_toNNReal h]

/-- Finiteness of the optimum is equivalent to existence of a finite randomized bound. -/
theorem betaRandom_ne_top_iff : betaRandom E upper p ≠ ∞ ↔
    ∃ C : ℝ≥0, RandomBound E upper p C := by
  refine ⟨fun h ↦ ⟨_, randomBound_betaRandom_toNNReal h⟩, ?_⟩
  rintro ⟨C, hC⟩
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hC.betaRandom_le

/-- Both optimal randomized constants are at least one on a nonzero space at every nonzero
exponent. -/
theorem one_le_betaRandom [Nontrivial E] (hp : p ≠ 0) : 1 ≤ betaRandom E upper p :=
  le_betaRandom_iff.mpr fun _ h ↦ h.one_le hp

/-- Both randomized constants vanish at exponent zero. -/
@[simp]
theorem betaRandom_zero : betaRandom E upper 0 = 0 := by
  apply le_antisymm _ zero_le
  apply RandomBound.betaRandom_le (C := 0)
  rw [randomBound_iff]
  intro N μ _ F n d _
  cases upper <;> simp [eLpNorm_exponent_zero (.of_discrete :
    AEStronglyMeasurable (fun ω ↦ ∑ i, d i ω) μ)]

/-- Both randomized constants vanish on the zero space. -/
@[simp]
theorem betaRandom_of_subsingleton [Subsingleton E] : betaRandom E upper p = 0 := by
  apply le_antisymm _ zero_le
  apply RandomBound.betaRandom_le (C := 0)
  rw [randomBound_iff]
  intro N μ _ F n d _
  have : d = 0 := Subsingleton.elim _ _
  cases upper <;> simp [this]

end TauCeti.UMD

namespace TauCeti

open UMD

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Each optimal finite-probability randomized constant decreases under real finite
representability, independently of the other direction of randomization. -/
theorem FinitelyRepresentable.betaRandom_le (h : FinitelyRepresentable ℝ E G)
    (upper : Bool) (p : ℝ≥0∞) : betaRandom E upper p ≤ betaRandom G upper p :=
  le_betaRandom_iff.mpr fun _ hG ↦ (hG.finitelyRepresentable h).betaRandom_le

end TauCeti
