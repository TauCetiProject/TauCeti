/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
public import TauCeti.Probability.Martingale.Randomized.Moment
import TauCeti.Probability.Distributions.Rademacher.Moment

/-!
# Randomized martingale bounds on general filtrations

Each finite-probability randomized bound transfers, with the same constant, to martingales
on a cover whose terminal value belongs to Lᵖ, for `1 ≤ p < ∞`. Only the
initial filtration level needs to be sigma-finite; the ambient measure may be infinite.
The unrandomized quantity is the terminal value minus the initial value. The estimate
also applies directly to finite Lᵖ difference sequences defined by local centering.

The upper and lower bounds transfer separately. No identification of either one-sided
weighted bound with a dyadic bound is used. Finite-range paths factor through finite
probability laws; simple approximation then controls the randomized error by the sum of
the errors of the increments. The shared pointwise-moment transfer is in
`TauCeti.Probability.Martingale.Randomized.Moment`; the localization and finite-law
argument originally follows `TauCeti.Probability.Martingale.TypeCotype.OnCover`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool}
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ}

/-- A finite-probability randomized bound holds, with the same constant and independently
of the opposite bound, for martingales on a cover with terminal value in Lᵖ, `1 ≤ p < ∞`, when the
initial filtration level is sigma-finite. The unrandomized norm excludes the initial value. -/
theorem RandomBound.le_of_martingaleOnCover [SigmaFinite (μ.trim (F.le 0))]
    (h : RandomBound E upper p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    let R := rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ
    let D := eLpNorm (f n - f 0) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal (by finiteness) hp_top).2 hp
  have htest (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (k : ℕ)
      (d : Fin k → Fin N → E) (hd : LpDifferences ν G p d) :
      let R := eLpNorm (fun ω ↦ rademacherMoment p.toReal (fun i ↦ d i ω)) p ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p ν
      (if upper then R else D) ≤ C * (if upper then D else R) := by
    have ht := (randomBound_iff upper p C).mp h N ν G k d hd
    rw [rademacherELpNorm_eq_eLpNorm_rademacherMoment d hp0 hp_top
      (fun _ ↦ .of_discrete)] at ht
    cases upper <;> simpa only [Bool.false_eq_true, ↓reduceIte] using ht
  have ht := hf.le_of_moment_finite_tests (fun _ ↦ rademacherMoment p.toReal)
    (fun _ _ ↦ rademacherMoment_nonneg _ _) (fun _ ↦ rademacherMoment_zero
      (zero_lt_one.trans_le hpr).ne')
    (fun _ x y ↦ (abs_rademacherMoment_sub_le hpr x y).trans
      (rademacherMoment_le_sum_norm (zero_lt_one.trans_le hpr) _)) htest hp hp_top hfn
  have hr := rademacherELpNorm_eq_eLpNorm_rademacherMoment (μ := μ)
    (fun i : Fin n ↦ f (i + 1) - f i) hp0 hp_top
    (fun i ↦ ((hf.stronglyAdapted _).mono (F.le _)).aestronglyMeasurable.sub
      ((hf.stronglyAdapted _).mono (F.le _)).aestronglyMeasurable)
  simpa only [← hr] using ht

/-- Each randomized bound on finite probability filtrations holds with the same constant
for every finite Lᵖ difference sequence on a sigma-finite filtration, `1 ≤ p < ∞`.
The differences need not be globally integrable and the ambient measure may be infinite. -/
theorem RandomBound.le_of_lpDifferences {d : Fin n → Ω → E}
    (h : RandomBound E upper p C) (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    (if upper then rademacherELpNorm d p μ else eLpNorm (fun ω ↦ ∑ i, d i ω) p μ) ≤
      C * (if upper then eLpNorm (fun ω ↦ ∑ i, d i ω) p μ else rademacherELpNorm d p μ) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, hL, -, hdf, hfsum⟩ := hd.exists_martingaleOnCover hp
  have hrandom := rademacherELpNorm_congr_ae
    (fun i : Fin n ↦ f (i + 1) - f i) p μ hdf
  have hplain : eLpNorm (f n - f 0) p μ = eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
    rw [hf0, sub_zero, eLpNorm_congr_ae hfsum]
  simpa only [hrandom, hplain] using h.le_of_martingaleOnCover hf hp hp_top (hL n)

end TauCeti.UMD
