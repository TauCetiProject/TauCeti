/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional

/-!
# Littlewood–Paley reconstruction in `L²`

The partial sums of the inhomogeneous Littlewood–Paley blocks converge to the identity in
`L²`. On a nontrivial space, every function in `L²` is the unconditional sum of its blocks for any
smooth homogeneous dyadic partition (`TauCeti.IsHomogeneousDyadicPartition`), such as the
homogeneous Littlewood–Paley cutoffs of a bump function, since the symbols sum to one off the origin
and the origin has measure zero. On the zero-dimensional space every homogeneous Littlewood–Paley
block of a bump function vanishes (`ContDiffBump.fourierMultiplierCLM_littlewoodPaley_eq_zero`).

Both reconstruction theorems apply `MeasureTheory.Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto`
to the partial sums of the symbols, which are uniformly bounded. Lower semicontinuity then bounds
the `Lʳ` norm of a bounded operator applied to a function by the sum of the `Lʳ` norms of its images
of the homogeneous blocks of any smooth homogeneous dyadic partition, for `1 ≤ r ≤ ∞`
(`TauCeti.IsHomogeneousDyadicPartition.eLpNorm_apply_le_tsum_eLpNorm_apply_fourierMultiplierCLM`).
-/

public section

open scoped ENNReal Topology
open MeasureTheory Filter

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Littlewood–Paley reconstruction in `L²`.** The partial sums `∑_{j < N} Δⱼ f` of the
Littlewood–Paley blocks of `f ∈ L²(V, F)` converge to `f` in `L²`. Each symbol enters as any
element of `L^∞` almost everywhere equal to the piece `ψⱼ` of the inhomogeneous partition. -/
theorem tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley
    (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, fourierMultiplierCLM F (m j) f) atTop (𝓝 f) := by
  -- The partial sums of the symbols are `∑_{j < N} ψⱼ = φ (2^{1-N} ·)`, with values in `[0, 1]`,
  -- and tend to `1` at every frequency.
  refine tendsto_sum_fourierMultiplierCLM_of_tendsto hm _ (C := 1) (fun N ξ ↦ ?_)
    (.of_forall fun ξ ↦ ?_) f
  · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rcases N with _ | N
    · simp
    · rw [φ.sum_inhomogeneousLittlewoodPaley_range, abs_of_nonneg φ.nonneg]
      exact φ.le_one
  · simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp
        (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat

end MeasureTheory.Lp

/-- **Homogeneous Littlewood–Paley reconstruction in `L²`.** Let `ψⱼ`, `j ∈ ℤ`, be a smooth
homogeneous dyadic partition of a nontrivial space `V`. Then every `f ∈ L²(V, F)` is the
unconditional sum in `L²` of its blocks `ψⱼ(D) f`. Each symbol enters as any element of `L^∞` almost
everywhere equal to `ψⱼ`. The pieces sum to `1` only away from the origin, a null set on a
nontrivial space; on the zero space every block vanishes. -/
theorem TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {ψ : ℤ → V → ℝ} (hψ : IsHomogeneousDyadicPartition ψ)
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)} (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    HasSum (fun j ↦ Lp.fourierMultiplierCLM F (m j) f) f := by
  obtain ⟨C, -, hC⟩ := hψ.exists_sum_abs_le
  -- It suffices to sum along sequences of finite sets. The partial sums of the symbols are bounded
  -- by `C` and tend to `1` away from the origin, which is a null set.
  refine tendsto_of_seq_tendsto fun t ht ↦
    Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto hm t (C := C) (fun N ξ ↦ ?_) ?_ f
  · refine (norm_sum_le _ _).trans ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (t N) ξ
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp ((hψ.hasSum hξ).comp ht)

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- On the zero space every homogeneous Littlewood–Paley cutoff `ψⱼ` vanishes, and so does the
block `Pⱼ`: the `L²` Fourier multiplier with any symbol in `L^∞` almost everywhere equal to
`ψⱼ` is `0`. -/
theorem fourierMultiplierCLM_littlewoodPaley_eq_zero [Subsingleton V] {φ : ContDiffBump (0 : V)}
    {j : ℤ} {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    Lp.fourierMultiplierCLM F m = 0 := by
  rw [Lp.fourierMultiplierCLM_of_ae_eq_const (F := F) (c := 0)]
  · exact zero_smul ℂ (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V)))
  filter_upwards [hm] with ξ h
  rw [h, Subsingleton.elim ξ 0, φ.littlewoodPaley_apply_zero, Complex.ofReal_zero]

end ContDiffBump

namespace TauCeti.IsHomogeneousDyadicPartition

/-- **The `Lʳ` norm is at most the sum of the `Lʳ` norms of the blocks.** Let `ψⱼ`, `j ∈ ℤ`, be a
smooth homogeneous dyadic partition of a nontrivial space `V`. For a bounded operator `A` on
`L²(V, F)`, every `f ∈ L²` and every `1 ≤ r ≤ ∞`, `‖A f‖_r ≤ ∑ⱼ ‖A Pⱼ f‖_r`, where `Pⱼ` is the `L²`
Fourier multiplier with symbol `ψⱼ`: the blocks sum to `f` in `L²`, and the `Lʳ` seminorm is lower
semicontinuous on `L²`. Neither side is assumed finite. -/
theorem eLpNorm_apply_le_tsum_eLpNorm_apply_fourierMultiplierCLM {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {ψ : ℤ → V → ℝ} (hψ : IsHomogeneousDyadicPartition ψ)
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)} (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ))
    (A : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (f : Lp F 2 (volume : Measure V)) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (A f) r volume ≤ ∑' j, eLpNorm (A (Lp.fourierMultiplierCLM F (m j) f)) r volume := by
  by_contra! h
  have hlim := (A.continuous.tendsto f).comp (hψ.hasSum_fourierMultiplierCLM hm f)
  obtain ⟨t, hN⟩ := (hlim.eventually (TauCeti.lowerSemicontinuous_eLpNorm_Lp
    (Measure.AbsolutelyContinuous.refl volume) r (A f) _ h)).exists
  rw [Function.comp_apply, map_sum] at hN
  dsimp only at hN
  rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)] at hN
  exact (hN.trans_le ((eLpNorm_sum_le hr).trans (sum_le_tsum _))).false

end TauCeti.IsHomogeneousDyadicPartition
