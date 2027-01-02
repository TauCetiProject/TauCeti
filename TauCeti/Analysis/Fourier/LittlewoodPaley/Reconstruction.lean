/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional

/-!
# Littlewood–Paley reconstruction in `L²`

The frequency blocks of an `L²` function for any smooth inhomogeneous dyadic partition
(`TauCeti.IsDyadicPartition`) sum to the function, unconditionally in `L²`
(`MeasureTheory.Lp.hasSum_fourierMultiplierCLM_of_isDyadicPartition`). In particular, the partial
sums of the inhomogeneous Littlewood–Paley blocks of a bump function converge to the identity. The
homogeneous blocks have the same limit on a nontrivial space, since their symbols sum to one off the
origin and the origin has measure zero. On the zero-dimensional space every homogeneous block
vanishes, also for an arbitrary smooth homogeneous dyadic family
(`TauCeti.IsHomogeneousDyadicFamily.fourierMultiplierCLM_eq_zero_of_subsingleton`).

Both reconstruction theorems apply `MeasureTheory.Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto`
to the partial sums of the symbols, which are uniformly bounded. Lower semicontinuity then bounds
the `Lʳ` norm of a bounded operator applied to a function by the sum of the `Lʳ` norms of its images
of the homogeneous blocks for `1 ≤ r ≤ ∞`.
-/

public section

open scoped ENNReal Topology
open MeasureTheory Filter

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Reconstruction in `L²` from the blocks of a dyadic partition.** Let `ψ` be a smooth
inhomogeneous dyadic partition and let `Δⱼ` be the `L²` Fourier multipliers with symbols `ψⱼ`. Then
`f = ∑ⱼ Δⱼ f`, unconditionally in `L²`, for every `f ∈ L²(V, F)`. Each symbol enters as any element
of `L^∞` almost everywhere equal to `ψⱼ`. -/
theorem hasSum_fourierMultiplierCLM_of_isDyadicPartition {ψ : ℕ → V → ℝ}
    (hψ : TauCeti.IsDyadicPartition ψ) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) (f : Lp F 2 (volume : Measure V)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (m j) f) f := by
  obtain ⟨C, hC⟩ := hψ.exists_sum_norm_iteratedFDeriv_le 0
  simp only [norm_iteratedFDeriv_zero] at hC
  have hsum (ξ : V) : HasSum (fun j ↦ (ψ j ξ : ℂ)) 1 := by
    simpa using Complex.hasSum_ofReal.2 (hψ.hasSum ξ)
  refine tendsto_sum_fourierMultiplierCLM_of_tendsto hm (fun t ↦ t) (C := C)
    (.of_forall fun t ↦ .of_forall fun ξ ↦ ?_) (.of_forall hsum) f
  refine (norm_sum_le _ _).trans ?_
  simpa only [Complex.norm_real] using hC t ξ

/-- **Littlewood–Paley reconstruction in `L²`.** The partial sums `∑_{j < N} Δⱼ f` of the
Littlewood–Paley blocks of `f ∈ L²(V, F)` converge to `f` in `L²`. Each symbol enters as any
element of `L^∞` almost everywhere equal to the piece `ψⱼ` of the inhomogeneous partition. -/
theorem tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley
    (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, fourierMultiplierCLM F (m j) f) atTop (𝓝 f) :=
  (hasSum_fourierMultiplierCLM_of_isDyadicPartition
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley hm f).tendsto_sum_nat

end MeasureTheory.Lp

/-- On the zero space every piece `ψⱼ` of a homogeneous dyadic family vanishes, and so does the
block `Pⱼ`: the `L²` Fourier multiplier with any symbol in `L^∞` almost everywhere equal to `ψⱼ` is
`0`. -/
theorem TauCeti.IsHomogeneousDyadicFamily.fourierMultiplierCLM_eq_zero_of_subsingleton {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Subsingleton V] {ψ : ℤ → V → ℂ} (hψ : IsHomogeneousDyadicFamily ψ) {j : ℤ}
    {m : Lp ℂ ∞ (volume : Measure V)} (hm : m =ᵐ[volume] ψ j) :
    Lp.fourierMultiplierCLM F m = 0 := by
  rw [Lp.fourierMultiplierCLM_of_ae_eq_const (F := F) (c := 0)]
  · exact zero_smul ℂ (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V)))
  filter_upwards [hm] with ξ h
  rw [h, Subsingleton.elim ξ 0, hψ.apply_zero]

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
    Lp.fourierMultiplierCLM F m = 0 :=
  φ.isHomogeneousDyadicPartition_littlewoodPaley.ofReal
    |>.fourierMultiplierCLM_eq_zero_of_subsingleton hm

/-- **Homogeneous Littlewood–Paley reconstruction in `L²`.** On a nontrivial space, the partial
sums `∑_{-N < j ≤ N} Pⱼ f` of the homogeneous Littlewood–Paley blocks of `f ∈ L²(V, F)` converge
to `f` in `L²`. Each symbol enters as any element of `L^∞` almost everywhere equal to `ψⱼ`. The
cutoffs sum to `1` only away from the origin, a null set on a nontrivial space; on the zero space
every block vanishes. -/
theorem tendsto_sum_fourierMultiplierCLM_littlewoodPaley [Nontrivial V]
    (φ : ContDiffBump (0 : V)) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, Lp.fourierMultiplierCLM F (m j) f)
      atTop (𝓝 f) := by
  -- The partial sums of the symbols telescope to `φ (2^{-N} ·) - φ (2^N ·)`, with values in
  -- `[-1, 1]`, and tend to `1` away from the origin, which is a null set.
  refine Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto hm _ (C := 1)
    (.of_forall fun N ↦ .of_forall fun ξ ↦ ?_) ?_ f
  · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      φ.sum_littlewoodPaley_Ioc (by omega)]
    exact abs_sub_le_of_nonneg_of_le φ.nonneg φ.le_one φ.nonneg φ.le_one
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp
        ((φ.hasSum_littlewoodPaley hξ).comp (Finset.tendsto_Ioc_neg (R := ℤ)))

/-- **The `Lʳ` norm is at most the sum of the `Lʳ` norms of the blocks.** On a nontrivial space,
for a bounded operator `A` on `L²(V, F)`, every `f ∈ L²` and every `1 ≤ r ≤ ∞`,
`‖A f‖_r ≤ ∑ⱼ ‖A Pⱼ f‖_r`, where `Pⱼ` is the `L²` Fourier multiplier with symbol `ψⱼ`: the partial
sums of the blocks converge to `f` in `L²`, and the `Lʳ` seminorm is lower semicontinuous on `L²`.
Neither side is assumed finite. -/
theorem eLpNorm_apply_le_tsum_eLpNorm_apply_fourierMultiplierCLM [Nontrivial V]
    (φ : ContDiffBump (0 : V)) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (A : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (f : Lp F 2 (volume : Measure V)) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (A f) r volume ≤ ∑' j, eLpNorm (A (Lp.fourierMultiplierCLM F (m j) f)) r volume := by
  by_contra! h
  have hlim := (A.continuous.tendsto f).comp
    (φ.tendsto_sum_fourierMultiplierCLM_littlewoodPaley hm f)
  obtain ⟨N, hN⟩ := (hlim.eventually (TauCeti.lowerSemicontinuous_eLpNorm_Lp
    (Measure.AbsolutelyContinuous.refl volume) r (A f) _ h)).exists
  rw [Function.comp_apply, map_sum] at hN
  dsimp only at hN
  rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)] at hN
  exact (hN.trans_le ((eLpNorm_sum_le hr).trans (sum_le_tsum _))).false

end ContDiffBump
