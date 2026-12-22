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
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Order.Monotone.Basic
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
* `MeasureTheory.Martingale.lintegral_eNorm_sub_sq_mono`: the second moment of an increment is at
  most that of the increment over a containing interval.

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
over `𝕜` that is square-integrable up to time `n`, the second moment of `f n` is the second moment
of `f 0` plus the second moments of the differences `f (j + 1) - f j`, `j < n`. The filtration need
not be σ-finite. -/
theorem Martingale.eLpNorm_sq_eq_add_sum {ℱ : Filtration ℕ m₀} {f : ℕ → Ω → H}
    (hf : Martingale f ℱ μ) {n : ℕ} (hf₂ : ∀ k ≤ n, MemLp (f k) 2 μ) :
    eLpNorm (f n) 2 μ ^ 2 =
      eLpNorm (f 0) 2 μ ^ 2 + ∑ j ∈ range n, eLpNorm (f (j + 1) - f j) 2 μ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : eLpNorm (f (n + 1)) 2 μ ^ 2 =
        eLpNorm (f n) 2 μ ^ 2 + eLpNorm (f (n + 1) - f n) 2 μ ^ 2 := by
      by_cases hn : SigmaFinite (μ.trim (ℱ.le n))
      · have hcond : μ[f (n + 1) - f n | ℱ n] =ᵐ[μ] 0 := by
          simpa using hf.condExp_sub_ae_eq (le_refl n) n.le_succ
        have h := eLpNorm_add_sq_eq_of_condExp_eq_zero 𝕜 (ℱ.le n)
          (hf.stronglyMeasurable n).aestronglyMeasurable (hf₂ n n.le_succ)
          ((hf.integrable (n + 1)).sub (hf.integrable n))
          ((hf₂ (n + 1) le_rfl).sub (hf₂ n n.le_succ)) hcond
        rwa [add_sub_cancel] at h
      · -- Otherwise `f n` vanishes almost everywhere.
        have h0 := hf.ae_eq_zero_of_not_sigmaFinite hn
        have h1 : f (n + 1) - f n =ᵐ[μ] f (n + 1) := h0.mono fun ω hω ↦ by simp [hω]
        rw [eLpNorm_congr_ae h0, eLpNorm_congr_ae h1]
        simp
    rw [h, ih fun k hk ↦ hf₂ k (hk.trans n.le_succ), sum_range_succ, add_assoc]

include 𝕜 in
/-- **Orthogonality of martingale increments along a grid.** For a martingale with values in a
Hilbert space over `𝕜`, indexed by any preorder, the expected sum of the squared increments along a
nondecreasing finite grid is the second moment of the total increment. No integrability is assumed:
the two sides are infinite together. The filtration need not be σ-finite. -/
theorem Martingale.lintegral_sum_eNorm_sub_sq {ι : Type*} [Preorder ι] {ℱ : Filtration ι m₀}
    {M : ι → Ω → H} (hM : Martingale M ℱ μ) {τ : ℕ → ι} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) :
    ∫⁻ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2 ∂μ =
      ∫⁻ ω, ‖M (τ n) ω - M (τ 0) ω‖ₑ ^ 2 ∂μ := by
  have hmeas (s t : ι) : AEStronglyMeasurable (M s - M t) μ :=
    ((hM.integrable s).sub (hM.integrable t)).aestronglyMeasurable
  have hsq (s t : ι) : ∫⁻ ω, ‖M s ω - M t ω‖ₑ ^ 2 ∂μ = eLpNorm (M s - M t) 2 μ ^ 2 :=
    (TauCeti.eLpNorm_two_sq_eq_lintegral (hmeas s t)).symm
  have hsum : ∫⁻ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2 ∂μ =
      ∑ i ∈ range n, eLpNorm (M (τ (i + 1)) - M (τ i)) 2 μ ^ 2 := by
    rw [lintegral_finsetSum' _ fun i _ ↦ by simpa using (hmeas _ _).eNorm.pow_const 2]
    exact sum_congr rfl fun i _ ↦ hsq _ _
  rw [hsum, hsq]
  by_cases hn : MemLp (M (τ n) - M (τ 0)) 2 μ
  · -- Apply orthogonality to the martingale `k ↦ M (σ k) - M (σ 0)`, where `σ` is the grid `τ`
    -- frozen after its last point.
    let σ : ℕ → ι := fun k ↦ τ (min k n)
    have hσ : Monotone σ := hτ.comp_inf_right
    have hσ_eq {k : ℕ} (hk : k ≤ n) : σ k = τ k := congrArg τ (min_eq_left hk)
    have hf : Martingale (fun k ↦ M (σ k) - M (σ 0)) (ℱ.comp hσ) μ :=
      ⟨fun k ↦ ((hM.comp hσ).stronglyMeasurable k).sub
        (((hM.comp hσ).stronglyMeasurable 0).mono ((ℱ.comp hσ).mono k.zero_le)),
        fun {i _} hij ↦ (hM.comp hσ).condExp_sub_ae_eq i.zero_le hij⟩
    have h := hf.eLpNorm_sq_eq_add_sum 𝕜 (n := n) fun k hk ↦
      hM.memLp_sub_of_le le_rfl (hσ k.zero_le) (hσ hk) one_le_two
        (by rwa [hσ_eq le_rfl, hσ_eq n.zero_le])
    simp only [sub_sub_sub_cancel_right, sub_self, eLpNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at h
    rw [hσ_eq le_rfl, hσ_eq n.zero_le] at h
    rw [h]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hσ_eq (mem_range.1 hk), hσ_eq (mem_range.1 hk).le]
  · -- Otherwise some increment is not square integrable.
    have hnot : ∃ i ∈ range n, ¬ MemLp (M (τ (i + 1)) - M (τ i)) 2 μ := by
      by_contra! h
      refine hn ?_
      rw [← sum_range_sub (fun i ↦ M (τ i)) n]
      exact memLp_finsetSum' _ h
    obtain ⟨i, hi, hiL⟩ := hnot
    have htop {s t : ι} (h : ¬ MemLp (M s - M t) 2 μ) : eLpNorm (M s - M t) 2 μ ^ 2 = ∞ := by
      rw [← hsq]
      exact not_lt_top_iff.1 (mt (hmeas s t).memLp_two_iff_lintegral_enorm_sq_lt_top.2 h)
    rw [htop hn, ENNReal.sum_eq_top]
    exact ⟨i, hi, htop hiL⟩

include 𝕜 in
/-- The second moment of a martingale increment is at most that of the increment over any containing
interval. No integrability is assumed. -/
theorem Martingale.lintegral_eNorm_sub_sq_mono {ι : Type*} [Preorder ι] {ℱ : Filtration ι m₀}
    {M : ι → Ω → H} (hM : Martingale M ℱ μ) {s t u v : ι} (hst : s ≤ t) (htu : t ≤ u)
    (huv : u ≤ v) :
    ∫⁻ ω, ‖M u ω - M t ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ‖M v ω - M s ω‖ₑ ^ 2 ∂μ := by
  let τ : ℕ → ι := fun i ↦ if i = 0 then s else if i = 1 then t else if i = 2 then u else v
  have hτ : Monotone τ := monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | _ | _ | i <;> simp [τ, hst, htu, huv]
  have h := hM.lintegral_sum_eNorm_sub_sq 𝕜 (hτ.monotoneOn (Set.Iic 3))
  have hv : ∫⁻ ω, ‖M v ω - M s ω‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖M (τ 3) ω - M (τ 0) ω‖ₑ ^ 2 ∂μ := by simp [τ]
  rw [hv, ← h]
  refine lintegral_mono fun ω ↦ ?_
  simpa [τ] using single_le_sum (f := fun i ↦ ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2)
    (fun _ _ ↦ zero_le) (mem_range.2 (by norm_num : 1 < 3))

end MeasureTheory
