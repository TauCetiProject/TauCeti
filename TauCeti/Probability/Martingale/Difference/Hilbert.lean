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
import TauCeti.Probability.Martingale.Basic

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
* `MeasureTheory.Martingale.lintegral_sum_eNorm_sub_sq`: along a finite grid in any preorder, the
  expected sum of the squared increments is the second moment of the total increment.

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

include 𝕜 in
/-- **Orthogonality of martingale increments along a grid.** For a martingale with values in a
Hilbert space over `𝕜`, indexed by any preorder, the expected sum of the squared increments along a
nondecreasing finite grid is the second moment of the total increment. No integrability is assumed:
the two sides are infinite together. -/
theorem Martingale.lintegral_sum_eNorm_sub_sq {ι : Type*} [Preorder ι] {ℱ : Filtration ι m₀}
    [SigmaFiniteFiltration μ ℱ] {M : ι → Ω → H} (hM : Martingale M ℱ μ) {τ : ℕ → ι}
    (hτ : Monotone τ) (n : ℕ) :
    ∫⁻ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2 ∂μ =
      ∫⁻ ω, ‖M (τ n) ω - M (τ 0) ω‖ₑ ^ 2 ∂μ := by
  have hmeas (s t : ι) : AEStronglyMeasurable (M s - M t) μ :=
    ((hM.integrable s).sub (hM.integrable t)).aestronglyMeasurable
  have hsq (s t : ι) : ∫⁻ ω, ‖M s ω - M t ω‖ₑ ^ 2 ∂μ = eLpNorm (M s - M t) 2 μ ^ 2 := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (hmeas s t)).symm
  have hsum : ∫⁻ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2 ∂μ =
      ∑ i ∈ range n, eLpNorm (M (τ (i + 1)) - M (τ i)) 2 μ ^ 2 := by
    rw [lintegral_finsetSum' _ fun i _ ↦ by simpa using (hmeas _ _).eNorm.pow_const 2]
    exact sum_congr rfl fun i _ ↦ hsq _ _
  rw [hsum, hsq]
  by_cases hn : MemLp (M (τ n) - M (τ 0)) 2 μ
  · -- Apply orthogonality to the martingale `k ↦ M (τ k) - M (τ 0)`.
    have hf := (hM.comp hτ).sub (martingale_const_fun (ℱ.comp hτ) μ
      ((hM.comp hτ).stronglyMeasurable 0) (hM.integrable (τ 0)))
    have h := hf.eLpNorm_sq_eq_add_sum 𝕜 (n := n) fun k hk ↦
      hM.memLp_sub_of_le le_rfl (hτ k.zero_le) (hτ hk) one_le_two hn
    simpa [Pi.sub_def] using h.symm
  · -- Otherwise some increment is not square integrable.
    have hnot : ∃ i ∈ range n, ¬ MemLp (M (τ (i + 1)) - M (τ i)) 2 μ := by
      by_contra! h
      refine hn ?_
      rw [← sum_range_sub (fun i ↦ M (τ i)) n]
      exact memLp_finsetSum' _ h
    obtain ⟨i, hi, hiL⟩ := hnot
    have htop {s t : ι} (h : ¬ MemLp (M s - M t) 2 μ) : eLpNorm (M s - M t) 2 μ ^ 2 = ∞ := by
      rw [ENNReal.pow_eq_top_iff]
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at h
      exact ⟨h, two_ne_zero⟩
    rw [htop hn, ENNReal.sum_eq_top]
    exact ⟨i, hi, htop hiL⟩

end MeasureTheory
