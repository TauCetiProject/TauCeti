/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.OneSplitApproximation

/-!
# Transferring finite one-split transform bounds

A uniform scalar-transform estimate on finite one-split martingales extends, with the same
constant, to martingales on a cover with terminal value in `Lᵖ`, for `1 ≤ p < ∞`, whose initial
conditioning level is σ-finite. The finite tests use arbitrary atom masses and multipliers
that are constant after the initial step.
Their initial multiplier may be constant separately on each initial atom.

`TauCeti.MartingaleOnCover.eLpNorm_scalarTransform_le_of_oneSplit` performs this passage for
`1 ≤ p < ∞`, including the initial value and predictable scalar coefficients. It uses joint
approximation of the path and its transform, so the estimate retains its constant in the limit.
This separates the analytic limit passage from the finite probability estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §§3.6 and 4.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- A common terminal `Lᵖ` bound for finite one-split martingales, with arbitrary atom masses,
passes to every martingale on a cover whose terminal value `f n` lies in `Lᵖ`, for `1 ≤ p < ∞`,
and every predictable multiplier bounded by `B`.
The finite paths are extended by zero off a measurable set of finite measure; constancy and
the terminal integral identities express their martingale property on each partition atom.
In addition, the initial conditioning level of the original filtration must be σ-finite. -/
theorem eLpNorm_scalarTransform_le_of_oneSplit
    {ℱ : Filtration ℕ m} {f : ℕ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    [SigmaFinite (μ.trim (ℱ.le 0))] {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hL : MemLp (f n) p μ) {v : ℕ → Ω → 𝕜}
    (hv0 : StronglyMeasurable[ℱ 0] (v 0))
    (hv : ∀ j < n, StronglyMeasurable[ℱ j] (v (j + 1))) {B C : ℝ≥0}
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ B)
    (hbound : ∀ (s : Set Ω) (N : ℕ) (P : ℕ → Finset (Set Ω))
      (g : ℕ → Ω → E) (w : ℕ → Ω → 𝕜),
      MeasurableSet s → μ s < ∞ → OneSplitPartitions s N P →
      (∀ j, ∀ ω ∉ s, g j ω = 0 ∧ w j ω = 0) →
      (∀ j ≤ N, ∀ ω, ‖w j ω‖ₑ ≤ B) →
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g j ω = x) ∧
        ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ) →
      (∀ A ∈ P 0, ∃ c : 𝕜, ∀ ω ∈ A, w 0 ω = c) →
      (∀ j < N, ∃ c : 𝕜, ∀ ω ∈ s, w (j + 1) ω = c) →
      eLpNorm (scalarTransform w g N) p μ ≤ C * eLpNorm (g N) p μ) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  have hlevels (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (ℱ.le j)) :=
      sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hL
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt (a := 1 + (C : ℝ≥0∞))
    (by simp) (ENNReal.coe_pos.2 hε).ne'
  obtain ⟨s, N, P, g, w, t, hs, hμs, hP, -, htN, hoff, hwB, hgP, hw0, hw,
    herr, -, -⟩ := hf.exists_oneSplitPartitions_eLpNorm_scalarTransform_sub_lt
      hp hp' hlevels hv0 hv hB hδ.ne'
  have hg := (herr (Fin.last n)).1
  have hT := (herr (Fin.last n)).2
  simp only [Fin.val_last, htN] at hg hT
  have htest := hbound s N P g w (ℱ.le 0 _ hs) hμs hP hoff hwB hgP hw0 hw
  calc
    eLpNorm (scalarTransform v f n) p μ =
        eLpNorm ((scalarTransform v f n - scalarTransform w g N) +
          scalarTransform w g N) p μ := by rw [sub_add_cancel]
    _ ≤ eLpNorm (scalarTransform v f n - scalarTransform w g N) p μ +
          eLpNorm (scalarTransform w g N) p μ := eLpNorm_add_le hp
    _ ≤ δ + C * eLpNorm (g N) p μ := add_le_add hT.le htest
    _ ≤ δ + C * (eLpNorm (f n) p μ + δ) := by
      gcongr
      have htri := eLpNorm_sub_le (f := f n) (g := f n - g N) (μ := μ) hp
      simp only [sub_sub_cancel] at htri
      exact htri.trans (add_le_add_right hg.le _)
    _ = C * eLpNorm (f n) p μ + δ * (1 + C) := by ring
    _ ≤ C * eLpNorm (f n) p μ + ε := add_le_add_right hδε.le _

end TauCeti.MartingaleOnCover
