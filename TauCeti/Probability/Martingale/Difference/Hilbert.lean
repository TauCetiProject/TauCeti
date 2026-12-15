/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Holder

/-!
# Orthogonality of Hilbert-valued martingale differences

A martingale indexed by any preorder has increments with integrable inner product against every
essentially bounded, almost everywhere strongly measurable coefficient at the earlier time.
That inner product has integral zero
(`MeasureTheory.Martingale.integrable_inner_increment_and_integral_eq_zero`). This uses
`TauCeti.IsRelativeCondExp.integral_inner_sub_eq_zero` and requires sigma-finiteness of the
measure trimmed to that conditioning level.

For a square-integrable martingale with values in a Hilbert space over `𝕜` each difference
`f (j + 1) - f j` has vanishing conditional expectation given `ℱ j`, so it is orthogonal to the
`ℱ j`-measurable level `f j` (`MeasureTheory.eLpNorm_add_sq_eq_of_condExp_eq_zero`). Summing the
resulting Pythagorean identities gives the Hilbert-valued form of the orthogonality of martingale
differences: the second moment of the terminal value is the second moment of the initial value
plus the second moments of the differences. The real-valued finite-sum identity is
`TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero`.

## Main results

* `MeasureTheory.Martingale.eLpNorm_sq_eq_add_sum`: orthogonality of the differences of a
  square-integrable Hilbert-valued martingale indexed by `ℕ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5.
-/

public section

open Finset
open scoped ENNReal

namespace MeasureTheory

/-- A Hilbert-valued martingale increment paired with an essentially bounded coefficient
almost everywhere strongly measurable at the earlier time is integrable and has integral zero.
The time index may be any preorder. The measure trimmed to that earlier conditioning level
must be sigma-finite. -/
theorem Martingale.integrable_inner_increment_and_integral_eq_zero
    {Ω E ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : Filtration ι m} {u : ι → Ω → E} (hu : Martingale u F μ) {i j : ι} (hij : i ≤ j)
    [SigmaFinite (μ.trim (F.le i))] {a : Ω → E}
    (ha : AEStronglyMeasurable[F i] a μ) (ha_top : MemLp a ∞ μ) :
    Integrable (fun ω ↦ inner ℝ (a ω) (u j ω - u i ω)) μ ∧
      ∫ ω, inner ℝ (a ω) (u j ω - u i ω) ∂μ = 0 := by
  have hint := ha_top.integrable_inner_of_holderConjugate (𝕜 := ℝ)
    (memLp_one_iff_integrable.2 ((hu.integrable j).sub (hu.integrable i)))
  have hce := ((hu.integrable j).isRelativeCondExp_condExp (hm := F.le i)).congr_right
    (hu.condExp_ae_eq hij)
  exact ⟨hint, hce.integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hu.integrable j).sigmaIntegrable ha⟩

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

include 𝕜 in
/-- **Orthogonality of martingale differences.** For a martingale with values in a Hilbert space
over `𝕜` on a σ-finite filtration that is square-integrable up to time `n`, the second moment of
`f n` is the second moment of `f 0` plus the second moments of the differences `f (j + 1) - f j`,
`j < n`. -/
theorem Martingale.eLpNorm_sq_eq_add_sum {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → H} (hf : Martingale f ℱ μ) {n : ℕ} (hf₂ : ∀ k ≤ n, MemLp (f k) 2 μ) :
    eLpNorm (f n) 2 μ ^ 2 =
      eLpNorm (f 0) 2 μ ^ 2 + ∑ j ∈ range n, eLpNorm (f (j + 1) - f j) 2 μ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcond : μ[f (n + 1) - f n | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (ℱ n),
        hf.condExp_ae_eq n.le_succ, hf.condExp_ae_eq (le_refl n)] with ω h₁ h₂ h₃
      simp [h₁, h₂, h₃]
    have h := eLpNorm_add_sq_eq_of_condExp_eq_zero 𝕜 (ℱ.le n)
      (hf.stronglyMeasurable n).aestronglyMeasurable (hf₂ n n.le_succ)
      ((hf.integrable (n + 1)).sub (hf.integrable n))
      ((hf₂ (n + 1) le_rfl).sub (hf₂ n n.le_succ)) hcond
    rw [add_sub_cancel] at h
    rw [h, ih fun k hk ↦ hf₂ k (hk.trans n.le_succ), sum_range_succ, add_assoc]

end MeasureTheory
