/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareFunction.Basic
public import TauCeti.Probability.Martingale.TypeCotype.OnCover
import TauCeti.Probability.Martingale.Subordination.Simple

/-!
# Hilbert-valued martingale square-function inequalities

For every real exponent `p > 1`, the terminal norm of a Hilbert-valued martingale and
its square function have comparable Lᵖ seminorms, in both directions, with coefficient
`max p (Real.conjExponent p) - 1`. The square function `jumpNorm f n 2` includes the
initial value. The estimates hold for martingales on a cover whose initial filtration
level is sigma-finite, including infinite measures and paths whose levels are not
globally integrable. No Lᵖ membership assumption is needed.

The finite tests follow by applying differential subordination to the martingale and
its Hilbert-sum lift in both orders. The existing finite-approximation theorem for
martingale type and cotype then retains the same coefficient on general filtrations.
The statements use real Hilbert spaces; complex Hilbert spaces are covered by supplying
`InnerProductSpace.rclikeToReal`. At exponent two these bounds give equality on a cover
because the coefficient is one. For ordinary square-integrable martingales, see also
`MeasureTheory.Martingale.eLpNorm_jumpNorm_two` for Parseval's identity. Optimality of
the constants away from exponent two is not asserted here.

## References

* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), Theorem 3.1, pp. 87–88.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5, pp. 344–347.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem hilbert_square_function_finite {S : Type*} [Finite S] [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {F : Filtration ℕ ‹MeasurableSpace S›}
    {f : ℕ → S → H} (hf : Martingale f F μ) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    eLpNorm (jumpNorm f n 2) (.ofReal p) μ ≤
        .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ ∧
      eLpNorm (f n) (.ofReal p) μ ≤
        .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (jumpNorm f n 2) (.ofReal p) μ := by
  have hg := hf.hilbertSquareFunctionLift n
  have hnorm : eLpNorm (hilbertSquareFunctionLift f n n) (.ofReal p) μ =
      eLpNorm (jumpNorm f n 2) (.ofReal p) μ := by
    rw [← eLpNorm_eNorm (p := ENNReal.ofReal p) (μ := μ) _
      ((hg.stronglyMeasurable n).mono (F.le n)).aestronglyMeasurable]
    simp only [eNorm_hilbertSquareFunctionLift_terminal]
  have hzero (ω : S) : ‖hilbertSquareFunctionLift f n 0 ω‖ = ‖f 0 ω‖ := by
    rw [hilbertSquareFunctionLift_zero, PiLp.norm_single]
  have hjump (j : ℕ) (hj : j < n) (ω : S) :
      ‖hilbertSquareFunctionLift f n (j + 1) ω - hilbertSquareFunctionLift f n j ω‖ =
        ‖f (j + 1) ω - f j ω‖ := norm_hilbertSquareFunctionLift_succ_sub f hj ω
  constructor
  · rw [← hnorm]
    exact hf.eLpNorm_le_of_finite_range_differential_subordination hg hp
      (fun _ _ ↦ Set.finite_range _) (fun _ _ ↦ Set.finite_range _)
      (.of_forall fun ω ↦ (hzero ω).le) (fun j hj ↦ .of_forall fun ω ↦ (hjump j hj ω).le)
  · rw [← hnorm]
    exact hg.eLpNorm_le_of_finite_range_differential_subordination hf hp
      (fun _ _ ↦ Set.finite_range _) (fun _ _ ↦ Set.finite_range _)
      (.of_forall fun ω ↦ (hzero ω).ge) (fun j hj ↦ .of_forall fun ω ↦ (hjump j hj ω).ge)

/-- A real Hilbert space has martingale type `2` at every outer exponent `p > 1`,
with coefficient `max p (Real.conjExponent p) - 1`. -/
theorem martingaleTypeBound_hilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℝ} (hp : 1 < p) :
    MartingaleTypeBound H 2 p (max p (Real.conjExponent p) - 1).toNNReal := by
  rw [martingaleTypeBound_iff]
  intro S _ _ μ _ F f hf n
  simpa only [ENNReal.ofNNReal_toNNReal] using (hilbert_square_function_finite hf hp n).2

/-- A real Hilbert space has martingale cotype `2` at every outer exponent `p > 1`,
with coefficient `max p (Real.conjExponent p) - 1`. -/
theorem martingaleCotypeBound_hilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℝ} (hp : 1 < p) :
    MartingaleCotypeBound H 2 p (max p (Real.conjExponent p) - 1).toNNReal := by
  rw [martingaleCotypeBound_iff]
  intro S _ _ μ _ F f hf n
  simpa only [ENNReal.ofNNReal_toNNReal] using (hilbert_square_function_finite hf hp n).1

end TauCeti

namespace TauCeti.MartingaleOnCover

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {F : Filtration ℕ m} [SigmaFinite (μ.trim (F.le 0))] {f : ℕ → Ω → H}

/-- **Hilbert square-function upper estimate.** At every `p > 1`, the Lᵖ seminorm of
the square function, including the initial value, is at most
`max p (Real.conjExponent p) - 1` times that of the terminal value. The measure may be
infinite; no Lᵖ membership assumption is needed. -/
theorem eLpNorm_jumpNorm_two_le (hf : MartingaleOnCover f F μ) {p : ℝ} (hp : 1 < p)
    {n : ℕ} :
    eLpNorm (jumpNorm f n 2) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  by_cases hfn : eLpNorm (f n) (.ofReal p) μ = ∞
  · have hC : ENNReal.ofReal (max p (Real.conjExponent p) - 1) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (sub_pos.2 (hp.trans_le (le_max_left _ _)))).ne'
    simp [hfn, hC]
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) (.ofReal p) μ := by
    have : SigmaFinite (μ.trim (F.le j)) :=
      sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp₁
      ((memLp_iff_eLpNorm_of_ne_zero (ne_of_gt (zero_lt_one.trans_le hp₁))).2
        (lt_top_iff_ne_top.2 hfn))
  simpa only [ENNReal.ofNNReal_toNNReal] using
    (martingaleCotypeBound_hilbert H hp).eLpNorm_jumpNorm_le_of_martingaleOnCover
      (by norm_num) hp.le hf hL

/-- **Hilbert square-function lower estimate.** At every `p > 1`, the terminal Lᵖ
seminorm is at most `max p (Real.conjExponent p) - 1` times the Lᵖ seminorm of the
square function, including the initial value. The measure may be infinite and the path
need not be globally integrable. -/
theorem eLpNorm_le_jumpNorm_two (hf : MartingaleOnCover f F μ) {p : ℝ} (hp : 1 < p)
    {n : ℕ} :
    eLpNorm (f n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (jumpNorm f n 2) (.ofReal p) μ := by
  by_cases hJ : eLpNorm (jumpNorm f n 2) (.ofReal p) μ = ∞
  · have hC : ENNReal.ofReal (max p (Real.conjExponent p) - 1) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (sub_pos.2 (hp.trans_le (le_max_left _ _)))).ne'
    simp [hJ, hC]
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hJL : MemLp (jumpNorm f n 2) (.ofReal p) μ :=
    (memLp_iff_eLpNorm_of_ne_zero (ne_of_gt (zero_lt_one.trans_le hp₁))).2
      (lt_top_iff_ne_top.2 hJ)
  have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) (.ofReal p) μ := by
    induction j with
    | zero =>
      exact hJL.mono'_eNorm (hm 0) (.of_forall fun ω ↦ by
        simpa only [jumpTerm_zero] using
          (jumpTerm_le_jumpMax f (Nat.zero_le n) ω).trans
            (jumpMax_le_jumpNorm f n (s := 2) (by norm_num) ω))
    | succ j ih =>
      have hd : MemLp (f (j + 1) - f j) (.ofReal p) μ :=
        hJL.mono'_eNorm ((hm _).sub (hm _)) (.of_forall fun ω ↦ by
          simpa only [jumpTerm_succ, Pi.sub_apply] using
            (jumpTerm_le_jumpMax f hj ω).trans
              (jumpMax_le_jumpNorm f n (s := 2) (by norm_num) ω))
      simpa only [add_sub_cancel] using (ih (Nat.le_of_succ_le hj)).add hd
  simpa only [ENNReal.ofNNReal_toNNReal] using
    (martingaleTypeBound_hilbert H hp).eLpNorm_le_of_martingaleOnCover
      (by norm_num) hp.le hf hL

end TauCeti.MartingaleOnCover
