/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HolderEmbedding
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas

/-!
# Sobolev sections with continuous representatives are bounded

Let `V` be a vector bundle over a closed manifold and suppose that every element of `W^{k,p}(V)` has
a continuous representative, for instance because `k = 1` and `p` is above the dimension. A
continuous section of a bundle over a compact manifold is bounded, so `W^{k,p}(V) ⊆ L^∞(V)`. This
file constructs the inclusion as a bounded operator (`TauCeti.SobolevSection.toLinftyL`): the
composite of the operator `W^{k,p}(V) → C^{0,0}(V)` taking the continuous representative
(`TauCeti.SobolevSection.toHolderSectionL`) and the inclusion `C^{0,0}(V) → W^{0,∞}(V)`
(`TauCeti.HolderSection.toSobolevSectionL`). It turns coefficients in `W^{k,p}`, for instance the
values of a superposition operator, into coefficients which act on `L^q` sections for every `q`
(`TauCeti.SobolevSection.homMulTopL`).

## Main definitions

* `TauCeti.SobolevSection.toLinftyL`: the inclusion `W^{k,p}(V) → L^∞(V)`.

## Main results

* `TauCeti.SobolevSection.chartValueL_toSobolevSectionL_toHolderSectionL_ae`: the composite
  `W^{k,p}(V) → C^{l,α}(V) → W^{l,∞}(V)` keeps the chart data, whenever the continuous
  representatives are of class `C^{l,α}`.
* `TauCeti.SobolevSection.represents_toLinftyL_iff`: the inclusion keeps the representatives.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace TauCeti

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {k : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V}

/-- The operator into `C^{l,α}(V)` taking continuous representatives, followed by the inclusion
`C^{l,α}(V) → W^{l,∞}(V)`, keeps the chart data. -/
theorem chartValueL_toSobolevSectionL_toHolderSectionL_ae {l : ℕ} {α : ℝ≥0}
    (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, A.MemHolderSection l α (toSection w))
    (w : SobolevSection A μ p k) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ ∞ l i
        (HolderSection.toSobolevSectionL μ (toHolderSectionL A h hs w))
      =ᵐ[μ.restrict (A.image i)] A.sectionChartData.chartValueL μ p k i w := by
  refine (HolderSection.chartValueL_toSobolevSectionL_ae μ _ i).trans ?_
  rw [toSection_toHolderSectionL]
  exact (chartValueL_ae_eq_coord_toSection h w i).symm

/-- **The inclusion `W^{k,p}(V) → L^∞(V)`** as a bounded operator, when the elements of `W^{k,p}(V)`
have continuous representatives: the continuous representative, regarded as an element of
`W^{0,∞}(V)`. -/
def toLinftyL (h : HasContinuousRepresentatives A μ p k) :
    SobolevSection A μ p k →L[ℝ] SobolevSection A μ ∞ 0 :=
  (HolderSection.toSobolevSectionL μ).comp (toHolderSectionL A h fun w ↦
    A.memHolderSection_zero_of_continuous (continuous_toSection h w))

/-- The chart data of the inclusion of `w` in `L^∞(V)` are those of `w`. -/
theorem chartValueL_toLinftyL_ae (h : HasContinuousRepresentatives A μ p k)
    (w : SobolevSection A μ p k) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ ∞ 0 i (toLinftyL h w) =ᵐ[μ.restrict (A.image i)]
      A.sectionChartData.chartValueL μ p k i w :=
  chartValueL_toSobolevSectionL_toHolderSectionL_ae h _ w i

/-- A section represents the inclusion of `w` in `L^∞(V)` exactly when it represents `w`. -/
@[simp]
theorem represents_toLinftyL_iff (h : HasContinuousRepresentatives A μ p k)
    {w : SobolevSection A μ p k} {s : ∀ x, V x} :
    (toLinftyL h w).Represents s ↔ w.Represents s :=
  forall_congr' fun i ↦ (chartValueL_toLinftyL_ae h w i).congr_left

end SobolevSection

end TauCeti
