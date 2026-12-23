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
import TauCeti.Probability.Martingale.Difference.Series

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
plus the second moments of the differences. Applied to the partial sums of a sequence of
martingale differences, it says that the second moment of a finite sum of square-integrable
martingale differences is the sum of their second moments; the real-valued form of this identity
is `TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero`. Transforming each difference
by a deterministic continuous linear map keeps it a martingale difference, which bounds the second
moment of the transformed sum by the operator norms of the maps.

## Main results

* `MeasureTheory.Martingale.eLpNorm_sq_eq_add_sum`: orthogonality of the differences of a
  square-integrable Hilbert-valued martingale indexed by `ℕ`.
* `TauCeti.MeasureTheory.eLpNorm_sum_range_sq_of_condExp_eq_zero`: the second moment of a finite
  sum of square-integrable Hilbert-valued martingale differences is the sum of their second
  moments.
* `TauCeti.MeasureTheory.eLpNorm_sum_range_apply_sq_le`: the second moment of
  `∑_{s < t} L s (Y s)`, for martingale differences `Y s` and continuous linear maps `L s`, is at
  most `∑_{s < t} ‖L s‖² ‖Y s‖₂²`.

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

namespace TauCeti.MeasureTheory

open _root_.MeasureTheory

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

include 𝕜 in
/-- **Orthogonality of martingale differences.** If each `Y s` is `ℱ (s + 1)`-measurable,
integrable and square-integrable, with values in a Hilbert space over `𝕜`, and
`μ[Y s | ℱ s] = 0`, then the second moment of `∑_{s < t} Y s` is the sum of the second moments of
the `Y s`. The filtration only needs to be σ-finite. -/
theorem eLpNorm_sum_range_sq_of_condExp_eq_zero [SigmaFiniteFiltration μ ℱ] {Y : ℕ → Ω → H}
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hint : ∀ s, Integrable (Y s) μ)
    (hY₂ : ∀ s, MemLp (Y s) 2 μ) (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (t : ℕ) :
    eLpNorm (fun ω ↦ ∑ s ∈ range t, Y s ω) 2 μ ^ 2 = ∑ s ∈ range t, eLpNorm (Y s) 2 μ ^ 2 := by
  have h := (martingale_sum_range hY hint hc).eLpNorm_sq_eq_add_sum 𝕜 (n := t)
    fun k _ ↦ memLp_finsetSum _ fun s _ ↦ hY₂ s
  have hdiff (j : ℕ) : ((fun ω ↦ ∑ s ∈ range (j + 1), Y s ω) - fun ω ↦ ∑ s ∈ range j, Y s ω) =
      Y j := by
    ext ω
    simp [sum_range_succ]
  simpa [hdiff] using h

include 𝕜 in
/-- The second moment of `∑_{s < t} L s (Y s)`, for martingale differences `Y s` with values in a
Banach space and continuous linear maps `L s` into a Hilbert space over `𝕜`, is at most
`∑_{s < t} ‖L s‖² ‖Y s‖₂²`. The filtration only needs to be σ-finite. -/
theorem eLpNorm_sum_range_apply_sq_le [SigmaFiniteFiltration μ ℱ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ℕ → Ω → E}
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hint : ∀ s, Integrable (Y s) μ)
    (hY₂ : ∀ s, MemLp (Y s) 2 μ) (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (L : ℕ → E →L[ℝ] H)
    (t : ℕ) :
    eLpNorm (fun ω ↦ ∑ s ∈ range t, L s (Y s ω)) 2 μ ^ 2 ≤
      ∑ s ∈ range t, ‖L s‖ₑ ^ 2 * eLpNorm (Y s) 2 μ ^ 2 := by
  have hcL (s : ℕ) : μ[L s ∘ Y s | ℱ s] =ᵐ[μ] 0 := by
    filter_upwards [((L s).comp_condExp_comm (m := ℱ s) (hint s)).symm, hc s] with ω h₁ h₂
    simp [h₁, h₂]
  rw [eLpNorm_sum_range_sq_of_condExp_eq_zero 𝕜
    (fun s ↦ (L s).continuous.comp_stronglyMeasurable (hY s))
    (fun s ↦ (L s).integrable_comp (hint s)) (fun s ↦ (L s).comp_memLp' (hY₂ s)) hcL t]
  gcongr with s
  rw [← mul_pow]
  gcongr
  simpa [ENNReal.smul_def, eNorm_eq_nnNorm] using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
    ((L s).continuous.comp_aestronglyMeasurable (hY₂ s).aestronglyMeasurable) (c := ‖L s‖₊)
    (ae_of_all _ fun ω ↦ (L s).le_opENorm (Y s ω)) 2

end TauCeti.MeasureTheory
