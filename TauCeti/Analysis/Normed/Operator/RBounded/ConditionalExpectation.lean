/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.LpOperator
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Normed.Module.RademacherSum.Embedding
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Stein
import TauCeti.Order.Fin.Clamp
import TauCeti.Probability.Process.Filtration.Comp

/-!
# R-bounds of conditional expectations

If the fibre has a finite upper randomized martingale constant, the relative conditional
expectations of a linearly ordered, sigma-finite filtration form an R-bounded family on
Bochner `Lᵖ`, with bound at most that constant. The finite tests may select levels in any order
and with repetitions.
The scalar field is real; complex Banach fibres are included through their real structure.

The finite-test estimate sorts the selected levels and repeats the last level to obtain
a natural-number filtration. Stein's inequality then applies, and invariance of the random
norm under coordinate permutations restores the original order. Relative conditional
expectation permits nonintegrable `Lᵖ` inputs on infinite measure spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.1.12, pp. 172–173.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.2.23, pp. 298–300 (Stein's inequality).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] {F : Filtration ι m} [SigmaFiniteFiltration μ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- If `C` is an upper randomized martingale bound of the fibre at the exponent `1 ≤ p < ∞`,
applying the conditional expectations at levels `t i` to `f i` increases the real-sign random
`Lᵖ` norm by at most the factor `C`. The levels may be selected in any order and with
repetitions. -/
theorem UMD.RandomBound.lawNorm_relativeCondExpLpCLM_le
    (hC : UMD.RandomBound E true p C) (hp : p ≠ ∞) {n : ℕ}
    (t : Fin n → ι) (f : Fin n → Lp E p μ) :
    lawNorm Probability.rademacherMeasure p
        (fun i ↦ relativeCondExpLpCLM ℝ p (F.le (t i)) (f i)) ≤
      C * lawNorm Probability.rademacherMeasure p f := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    let e := Tuple.sort t
    have ht : Monotone (fun k : ℕ ↦ t (e (Fin.clamp k n))) :=
      (Tuple.monotone_sort t).comp Fin.clamp_monotone
    let G := F.comp ht
    let g (i : Fin (n + 1)) := relativeCondExpLpCLM ℝ p (F.le (t (e i))) (f (e i))
    have hg (i : Fin (n + 1)) :
        IsRelativeCondExp (G.le i.val) μ (f (e i)) (g i) := by
      have hGi : G (i : ℕ) = F (t (e i)) := by
        rw [Filtration.comp_apply, Fin.clamp_val_self]
      dsimp only [g]
      convert
        isRelativeCondExp_relativeCondExpLpCLM (𝕜 := ℝ) (F.le (t (e i))) (f (e i))
        using 1
    have h := hC.rademacherELpNorm_le_of_isRelativeCondExp (F := G)
      Fact.out hp (fun i ↦ Lp.memLp (f (e i))) hg
    rw [← ofReal_rademacherMoment_toLp hp (fun i ↦ Lp.memLp (g i)),
      ← ofReal_rademacherMoment_toLp hp (fun i ↦ Lp.memLp (f (e i)))] at h
    simp only [Lp.toLp_coeFn] at h
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [← lawNorm_rademacherMeasure hp0, ← lawNorm_rademacherMeasure hp0,
      ENNReal.ofReal_toReal hp] at h
    rw [← lawNorm_comp_equiv e f,
      ← lawNorm_comp_equiv e (fun i ↦ relativeCondExpLpCLM ℝ p (F.le (t i)) (f i))]
    exact h

namespace RBounded

/-- The conditional expectations of a linearly ordered sigma-finite filtration have
real-sign family bound at most every admissible upper randomized martingale bound of the
fibre, at every finite exponent `1 ≤ p < ∞`. -/
theorem familyBound_rademacherMeasure_range_relativeCondExpLpCLM_le
    (hC : UMD.RandomBound E true p C) (hp : p ≠ ∞) :
    familyBound Probability.rademacherMeasure p p
      (Set.range fun t ↦ relativeCondExpLpCLM (E := E) (μ := μ) ℝ p (F.le t)) ≤ C := by
  refine familyBound_le_of_forall fun n T hT f ↦ ?_
  choose t ht using hT
  simpa only [ht] using hC.lawNorm_relativeCondExpLpCLM_le (μ := μ) (F := F) hp t f

/-- **R-boundedness of conditional expectations.** The real-sign family bound of the
conditional expectations of a linearly ordered sigma-finite filtration is at most the
optimal upper randomized martingale constant of the fibre. No finiteness assumption on
that constant, or on the ambient measure, is needed. -/
theorem familyBound_rademacherMeasure_range_relativeCondExpLpCLM_le_betaRandom
    (hp : p ≠ ∞) :
    familyBound Probability.rademacherMeasure p p
      (Set.range fun t ↦ relativeCondExpLpCLM (E := E) (μ := μ) ℝ p (F.le t)) ≤
        UMD.betaRandom E true p := by
  rcases eq_or_ne (UMD.betaRandom E true p) ∞ with hC | hC
  · exact hC ▸ le_top
  simpa only [ENNReal.coe_toNNReal hC] using
    familyBound_rademacherMeasure_range_relativeCondExpLpCLM_le
      (μ := μ) (F := F) (UMD.randomBound_betaRandom_toNNReal hC) hp

end RBounded

end TauCeti
