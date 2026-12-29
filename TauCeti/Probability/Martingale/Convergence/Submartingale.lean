/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.DominatedSeries
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Martingale.Convergence

/-!
# Convergence of submartingales along decreasing times

This file proves that a submartingale converges along decreasing times, and that the submartingale
inequality passes to limits in `L¹`.

Let `X` be a real submartingale and `w` a sequence of times which decreases. The expectations
`μ[X (w n)]` decrease, and if they are bounded below, then `X (w n)` converges almost everywhere and
in `L¹`. No bound on the `L¹` norms is assumed. Forwards in time, a uniform bound on the `L¹` norms
alone does not ensure convergence in `L¹`, even for a nonnegative martingale.

The proof is a Doob decomposition read backwards. The conditional gains
`μ[X (w k) | ℱ (w (k + 1))] - X (w (k + 1))` are nonnegative, and the sum of their integrals is the
total decrease of the expectations. So they have an integrable sum `S`, and `X (w n)` is the
conditional expectation of `X (w 0) - S` given `ℱ (w n)`, plus the tail of the series from `n`. The
first term converges by Lévy's downward theorem, and the tail converges to `0`.

## Main results

* `MeasureTheory.Submartingale.exists_tendsto_of_antitone`: the convergence, almost everywhere and
  in `L¹`, to a limit measurable for the intersection of the σ-algebras `ℱ (w n)`.
* `MeasureTheory.Submartingale.setIntegral_le_of_tendsto_eLpNorm`: a limit in `L¹` of values of a
  submartingale at times before `u` satisfies the submartingale inequality with the value at `u`.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, V.30.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Submartingale

variable {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ} {w : ℕ → ι}

/-- **The submartingale inequality passes to limits in `L¹`.** Let `Z` be a limit in `L¹` of values
`X (v k)` of a submartingale. If eventually `v k ≤ u` and the event `A` is known at time `v k`, then
the integral of `Z` over `A` is at most that of `X u`. -/
theorem setIntegral_le_of_tendsto_eLpNorm {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [OrderClosedTopology E] [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} (hX : Submartingale X ℱ μ)
    {l : Filter κ} [l.NeBot] {v : κ → ι} {Z : Ω → E}
    (hZ : Tendsto (fun k ↦ eLpNorm (X (v k) - Z) 1 μ) l (𝓝 0)) {u : ι} {A : Set Ω}
    (h : ∀ᶠ k in l, v k ≤ u ∧ MeasurableSet[ℱ (v k)] A) :
    ∫ ω in A, Z ω ∂μ ≤ ∫ ω in A, X u ω ∂μ := by
  refine le_of_tendsto
    (tendsto_setIntegral_of_L1' Z (.of_forall fun k ↦ hX.integrable (v k)) hZ A) ?_
  filter_upwards [h] with k hk using hX.setIntegral_le hk.1 hk.2

/-- The conditional gain of `X` between the times `w (k + 1) ≤ w k`. -/
private noncomputable def gain (X : ι → Ω → ℝ) (ℱ : Filtration ι mΩ) (μ : Measure Ω) (w : ℕ → ι)
    (k : ℕ) : Ω → ℝ :=
  μ[X (w k) | ℱ (w (k + 1))] - X (w (k + 1))

private theorem integrable_gain (hX : Submartingale X ℱ μ) (k : ℕ) :
    Integrable (gain X ℱ μ w k) μ :=
  integrable_condExp.sub (hX.integrable _)

private theorem gain_nonneg (hX : Submartingale X ℱ μ) (hw : Antitone w) (k : ℕ) :
    0 ≤ᵐ[μ] gain X ℱ μ w k := by
  filter_upwards [hX.ae_le_condExp (hw k.le_succ)] with ω hω using sub_nonneg.2 hω

/-- The gains have summable integrals when the expectations are bounded below. -/
private theorem summable_integral_norm_gain (hX : Submartingale X ℱ μ) (hw : Antitone w)
    [∀ n, SigmaFinite (μ.trim (ℱ.le (w n)))]
    (hbdd : BddBelow (range fun n ↦ ∫ ω, X (w n) ω ∂μ)) :
    Summable fun k ↦ ∫ ω, ‖gain X ℱ μ w k ω‖ ∂μ := by
  have hint (k : ℕ) : ∫ ω, ‖gain X ℱ μ w k ω‖ ∂μ =
      ∫ ω, X (w k) ω ∂μ - ∫ ω, X (w (k + 1)) ω ∂μ := by
    rw [← integral_condExp (ℱ.le (w (k + 1))) (f := X (w k)),
      ← integral_sub integrable_condExp (hX.integrable _)]
    refine integral_congr_ae ?_
    filter_upwards [hX.gain_nonneg hw k] with ω hω using Real.norm_of_nonneg hω
  obtain ⟨c, hc⟩ := hbdd
  refine summable_of_sum_range_le (c := ∫ ω, X (w 0) ω ∂μ - c)
    (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  simp_rw [hint]
  rw [Finset.sum_range_sub']
  exact sub_le_sub_left (hc ⟨n, rfl⟩) _

/-- The series of the gains has an integrable sum, almost everywhere and in `L¹`. -/
private theorem exists_hasSum_gain (hX : Submartingale X ℱ μ) (hw : Antitone w)
    [∀ n, SigmaFinite (μ.trim (ℱ.le (w n)))]
    (hbdd : BddBelow (range fun n ↦ ∫ ω, X (w n) ω ∂μ)) :
    ∃ S : Ω → ℝ, Integrable S μ ∧ (∀ᵐ ω ∂μ, HasSum (fun k ↦ gain X ℱ μ w k ω) (S ω)) ∧
      Tendsto (fun s : Finset ℕ ↦ eLpNorm (∑ k ∈ s, gain X ℱ μ w k - S) 1 μ) atTop (𝓝 0) := by
  have hi (k : ℕ) : Integrable (gain X ℱ μ w k) μ := hX.integrable_gain k
  have hs := hX.summable_integral_norm_gain hw hbdd
  have hae : ∀ᵐ ω ∂μ, HasSum (fun k ↦ gain X ℱ μ w k ω) (∑' k, gain X ℱ μ w k ω) :=
    (ae_summable_norm_of_summable_integral_norm hi hs).mono fun _ h ↦ h.of_norm.hasSum
  refine ⟨_, TauCeti.integrable_of_hasSum_of_summable_integral_norm hi hs hae, hae,
    tendsto_eLpNorm_sum_sub_of_tsum_eLpNorm_ne_top le_rfl hae ?_⟩
  simp_rw [fun k ↦ (hi k).eLpNorm_one_eq_ofReal_integral_norm]
  exact hs.tsum_ofReal_ne_top

/-- The first `n` gains are, given `ℱ (w n)`, the difference between `X (w 0)` and `X (w n)`. -/
private theorem condExp_sub_sum_gain (hX : Submartingale X ℱ μ) (hw : Antitone w)
    [∀ n, SigmaFinite (μ.trim (ℱ.le (w n)))] (n : ℕ) :
    μ[X (w 0) - ∑ k ∈ Finset.range n, gain X ℱ μ w k | ℱ (w n)] =ᵐ[μ] X (w n) := by
  induction n with
  | zero =>
    simp [condExp_of_stronglyMeasurable (ℱ.le (w 0)) (hX.stronglyMeasurable _) (hX.integrable _)]
  | succ n ih =>
    have hs : Integrable (X (w 0) - ∑ k ∈ Finset.range n, gain X ℱ μ w k) μ :=
      (hX.integrable _).sub (integrable_finsetSum' _ fun k _ ↦ hX.integrable_gain k)
    have hg : μ[gain X ℱ μ w n | ℱ (w (n + 1))] = gain X ℱ μ w n :=
      condExp_of_stronglyMeasurable (ℱ.le _)
        (stronglyMeasurable_condExp.sub (hX.stronglyMeasurable _)) (hX.integrable_gain n)
    rw [Finset.sum_range_succ, ← sub_sub]
    filter_upwards [condExp_sub hs (hX.integrable_gain n) (ℱ (w (n + 1))),
      ℱ.condExp_condExp (X (w 0) - ∑ k ∈ Finset.range n, gain X ℱ μ w k) (hw n.le_succ),
      condExp_congr_ae (m := ℱ (w (n + 1))) ih] with ω h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, ← h₂, h₃, hg, gain, Pi.sub_apply, sub_sub_cancel]

/-- **Convergence of submartingales along decreasing times.** Let `w` be a decreasing sequence of
times along which the expectations of the real submartingale `X` are bounded below. Then `X (w n)`
converges almost everywhere and in `L¹`, to a limit which is measurable for the intersection of the
σ-algebras `ℱ (w n)`. The measure need only be σ-finite on this intersection. -/
theorem exists_tendsto_of_antitone (hX : Submartingale X ℱ μ) (hw : Antitone w)
    [SigmaFinite (μ.trim ((iInf_le (fun n ↦ ℱ (w n)) 0).trans (ℱ.le (w 0))))]
    (hbdd : BddBelow (range fun n ↦ ∫ ω, X (w n) ω ∂μ)) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[⨅ n, ℱ (w n)] Z ∧ Integrable Z μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (w n) ω) atTop (𝓝 (Z ω))) ∧
      Tendsto (fun n ↦ eLpNorm (X (w n) - Z) 1 μ) atTop (𝓝 0) := by
  have (n : ℕ) : SigmaFinite (μ.trim (ℱ.le (w n))) :=
    sigmaFiniteTrim_mono (ℱ.le (w n)) (iInf_le (fun n ↦ ℱ (w n)) n)
  obtain ⟨S, hSi, hSae, hSL⟩ := hX.exists_hasSum_gain hw hbdd
  have hanti : Antitone fun n ↦ ℱ (w n) := fun m n h ↦ ℱ.mono (hw h)
  have hTi (n : ℕ) : Integrable (∑ k ∈ Finset.range n, gain X ℱ μ w k) μ :=
    integrable_finsetSum' _ fun k _ ↦ hX.integrable_gain k
  set R : ℕ → Ω → ℝ := fun n ↦ S - ∑ k ∈ Finset.range n, gain X ℱ μ w k
  have hRi (n : ℕ) : Integrable (R n) μ := hSi.sub (hTi n)
  -- The tail of the series from `n` only involves gains known at time `w n`.
  have hRm (n : ℕ) : AEStronglyMeasurable[ℱ (w n)] (R n) μ := by
    refine TauCeti.MeasureTheory.aestronglyMeasurable_of_tendsto_ae'
      (f := fun j ↦ ∑ k ∈ Finset.Ico n (n + j), gain X ℱ μ w k) (fun j ↦ ?_) ?_
    · refine (Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_).aestronglyMeasurable
      exact (stronglyMeasurable_condExp.sub (hX.stronglyMeasurable _)).mono
        (hanti ((Finset.mem_Ico.1 hk).1.trans k.le_succ))
    · filter_upwards [hSae] with ω hω
      have := (hω.tendsto_sum_nat.comp (tendsto_add_atTop_nat n)).sub_const
        (∑ k ∈ Finset.range n, gain X ℱ μ w k ω)
      refine (this.congr fun j ↦ ?_).trans_eq (by simp [R])
      simp [Finset.sum_Ico_eq_sub, add_comm j n]
  -- `X (w n)` is a martingale closed by `X (w 0) - S`, plus this tail.
  have hdec (n : ℕ) : X (w n) =ᵐ[μ] μ[X (w 0) - S | ℱ (w n)] + R n := by
    have h := condExp_sub ((hX.integrable (w 0)).sub (hTi n)) (hRi n) (ℱ (w n))
    rw [show X (w 0) - ∑ k ∈ Finset.range n, gain X ℱ μ w k - R n = X (w 0) - S by
      simp only [R]; abel] at h
    have hR : μ[R n | ℱ (w n)] =ᵐ[μ] R n :=
      condExp_of_aestronglyMeasurable' (ℱ.le (w n)) (hRm n) (hRi n)
    filter_upwards [h, hX.condExp_sub_sum_gain hw n, hR] with ω h₁ h₂ h₃
    rw [Pi.add_apply, h₁, Pi.sub_apply, h₂, h₃, sub_add_cancel]
  have hLevy := tendsto_ae_condExp_iInf (𝔽 := fun n ↦ ℱ (w n)) (μ := μ) hanti (ℱ.le (w 0))
    (X (w 0) - S)
  refine ⟨μ[X (w 0) - S | ⨅ n, ℱ (w n)], stronglyMeasurable_condExp, integrable_condExp, ?_, ?_⟩
  · filter_upwards [hLevy, hSae, ae_all_iff.2 hdec] with ω h₁ h₂ h₃
    refine ((h₁.add (h₂.tendsto_sum_nat.const_sub (S ω))).congr fun n ↦ ?_).trans_eq (by simp)
    simp [h₃ n, R]
  · have h₁ := tendsto_eLpNorm_condExp_iInf (𝔽 := fun n ↦ ℱ (w n)) (μ := μ) hanti (ℱ.le (w 0))
      (X (w 0) - S)
    have h₂ := hSL.comp tendsto_finset_range
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h₁.add h₂).trans_eq (by simp)) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [Function.comp_apply, eLpNorm_sub_comm _ S]
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le le_rfl)
    filter_upwards [hdec n] with ω hω
    simp only [Pi.sub_apply, Pi.add_apply, hω, R]
    ring

end MeasureTheory.Submartingale
