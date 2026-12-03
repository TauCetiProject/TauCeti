/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
import TauCeti.Analysis.Holder.OpenSet.Sobolev

/-!
# Hölder sections are `W^{k,∞}` sections

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, let `V → M` be a real vector bundle with finite-dimensional model fibre `F`, and let `A` be a
finite bundle atlas. This file shows that the Hölder space `C^{k,α}(V)` of
`TauCeti.HolderSection A k α` embeds into the Sobolev space `W^{k,∞}(V)` of
`TauCeti.SobolevSection A μ ∞ k`, both read in the charts of `A`.

In chart `i` the reading of the section of an element of `C^{k,α}(V)` agrees on the chart image
with an element of `C^{k,α}(A.image i, F)`, so its components in the basis `Module.finBasis ℝ F`
lie in `W^{k,∞}(A.image i)` with norms controlled by the `C^{k,α}` norm
(`TauCeti.Wkp.exists_value_ae_eq_of_ckHolderSpaceOn`,
`TauCeti.Wkp.norm_le_of_value_ae_eq_ckHolderSpaceOn`). This gives an injective bounded operator
`C^{k,α}(V) → W^{k,∞}(V)` that keeps the underlying section. For `α = 0` it is the inclusion of the
space of `Cᵏ` sections into `W^{k,∞}(V)`, through which the critical Sobolev embedding of
`W^{n+k,1}(V)` into `Cᵏ` sections becomes an embedding into `W^{k,∞}(V)`.

## Main definitions

* `TauCeti.HolderSection.toSobolevSectionL`: the bounded operator `C^{k,α}(V) → W^{k,∞}(V)`.

## Main results

* `TauCeti.HolderSection.chartValueL_toSobolevSectionL_ae`: the chart data of the image are the
  readings of the section.
* `TauCeti.HolderSection.toSobolevSectionL_injective`: the operator is injective.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003), §1.29
  (the spaces `Cᵐ_B(Ω)`) and Theorem 4.12 (embeddings into `W^{j,∞}`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {α : ℝ≥0}

namespace HolderSection

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The reading of the section of an element of `C^{k,α}(V)` in the chart data of `A` agrees on the
image of chart `i` with its chart component. -/
private theorem sectionChartData_coord_toSection (w : HolderSection A k α) (i : Fin A.n)
    (y : A.image i) :
    A.sectionChartData.coord i (toSection w) y =
      (w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i y := by
  rw [A.sectionChartData_coord_of_mem _ y.property, coord_toSection]

/-- The `j`th component of the reading of the section of an element of `C^{k,α}(V)` in chart `i` is
a `W^{k,∞}` function on the image of the chart. -/
private theorem exists_value_ae_eq_coord (w : HolderSection A k α) (i : Fin A.n)
    (j : Fin (finrank ℝ F)) :
    ∃ u : Wkp μ (A.image i) ∞ k, (Wkp.value k u : E → ℝ) =ᵐ[μ.restrict (A.image i)]
      fun y ↦ (finBasis ℝ F).coord j (A.sectionChartData.coord i (toSection w) y) :=
  Wkp.exists_value_ae_eq_of_ckHolderSpaceOn _ (sectionChartData_coord_toSection w i)
    (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j))

/-- The linear map `C^{k,α}(V) → W^{k,∞}(V)` keeping the underlying section. -/
private def toSobolevSectionₗ : HolderSection A k α →ₗ[ℝ] SobolevSection A μ ∞ k :=
  A.sectionChartData.ofComponents μ ∞ k toSection (exists_value_ae_eq_coord μ)

/-- **Hölder sections are `W^{k,∞}` sections.** The bounded operator `C^{k,α}(V) → W^{k,∞}(V)`
sending an element of `C^{k,α}(V)` to the element of `W^{k,∞}(V)` whose chart data are the readings
of its section (`TauCeti.HolderSection.chartValueL_toSobolevSectionL_ae`). -/
def toSobolevSectionL : HolderSection A k α →L[ℝ] SobolevSection A μ ∞ k :=
  (toSobolevSectionₗ μ).mkContinuous (∑ _i : Fin A.n, ∑ j : Fin (finrank ℝ F),
      ‖LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)‖) fun w ↦ by
    simp only [Finset.sum_mul]
    refine A.sectionChartData.norm_le_sum_of_norm_le μ ∞ k fun i j ↦ ?_
    exact (Wkp.norm_le_of_value_ae_eq_ckHolderSpaceOn _ (sectionChartData_coord_toSection w i)
      _ (A.sectionChartData.value_ofComponents_ae μ ∞ k _ _ w i j)).trans
      (mul_le_mul_of_nonneg_left (norm_component_le w i) (norm_nonneg _))

/-- The chart data in chart `i` of the image of an element of `C^{k,α}(V)` in `W^{k,∞}(V)` are the
readings of its section, almost everywhere on the image of the chart. -/
theorem chartValueL_toSobolevSectionL_ae (w : HolderSection A k α) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ ∞ k i (toSobolevSectionL μ w)
      =ᵐ[μ.restrict (A.image i)] A.coord i (toSection w) :=
  (A.sectionChartData.chartValueL_ofComponents_ae μ ∞ k _ _ w i).trans
    (A.sectionChartData_coord_ae_eq μ i _)

/-- **Injectivity.** An element of `C^{k,α}(V)` whose image in `W^{k,∞}(V)` vanishes is zero: its
chart components are continuous and vanish almost everywhere on the open chart images. -/
theorem toSobolevSectionL_injective :
    Function.Injective (toSobolevSectionL μ : HolderSection A k α → SobolevSection A μ ∞ k) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext <| funext fun i ↦
    CkHolderSpaceOn.ext fun y ↦ ?_
  have hae : A.coord i (toSection w) =ᵐ[μ.restrict (A.image i)] 0 :=
    (A.sectionChartData_coord_ae_eq μ i _).symm.trans
      (A.sectionChartData.coord_ae_eq_zero_of_ofComponents_eq_zero μ ∞ k _ _ hw i)
  have hcont : ContinuousOn (A.coord i (toSection w)) (A.image i) :=
    ((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i).contDiffOn
      (coord_toSection w i) |>.continuousOn
  have := Measure.eqOn_open_of_ae_eq hae (A.image i).isOpen hcont continuousOn_const y.property
  rw [coord_toSection] at this
  simpa using this

end HolderSection

end TauCeti
