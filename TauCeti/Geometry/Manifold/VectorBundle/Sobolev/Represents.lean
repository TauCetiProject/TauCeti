/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic

/-!
# Sections representing elements of `W^{k,p}(V)`

Let `V → M` be a vector bundle with finite-dimensional fibre `F` and let `A` be a finite bundle
atlas. A section `s` of `V` represents an element of the Banach space `W^{k,p}(V)`, the space
`TauCeti.SobolevSection A μ p k`, exactly when in every chart the components of its reading, in the
basis `Module.finBasis ℝ F`, agree almost everywhere on the chart image with elements of the scalar
Sobolev space `W^{k,p}`. For `k = 0` this is
`TauCeti.SobolevSection.exists_represents_iff_forall_memLp_repr_coord`.

## Main results

* `TauCeti.SobolevSection.exists_represents_iff_forall_exists_value_ae_eq`: this criterion.
-/

public section

open Bundle MeasureTheory Module
open scoped ENNReal

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {s : ∀ x, V x}

/-- **Sections with Sobolev components.** A section `s` represents an element of `W^{k,p}(V)`
exactly when, in every chart, the components of its reading agree almost everywhere on the chart
image with elements of the scalar Sobolev space `W^{k,p}`. -/
theorem exists_represents_iff_forall_exists_value_ae_eq :
    (∃ w : SobolevSection A μ p k, w.Represents s) ↔
      ∀ (i : Fin A.n) (j : Fin (finrank ℝ F)), ∃ u : Wkp μ (A.image i) p k,
        (Wkp.value k u : E → ℝ) =ᵐ[μ.restrict (A.image i)]
          fun y ↦ (finBasis ℝ F).repr (A.coord i s y) j := by
  refine ⟨fun ⟨w, hw⟩ i j ↦ ⟨(w : A.sectionChartData.SobolevData μ p k) i j,
    (SectionChartData.value_ae_eq_repr_coord
      ((A.ae_eq_sectionChartData_coord_iff μ).2 (hw i)) j).trans
        ((A.sectionChartData_coord_ae_eq μ i s).fun_comp fun v ↦ (finBasis ℝ F).repr v j)⟩,
    fun h ↦ ?_⟩
  choose u hu using h
  have hcoord (i : Fin A.n) : A.sectionChartData.chartValueL μ p k i u
      =ᵐ[μ.restrict (A.image i)] A.sectionChartData.coord i s :=
    A.sectionChartData.chartValueL_ae_eq_coord μ p k fun j ↦ (hu i j).trans
      ((A.sectionChartData_coord_ae_eq μ i s).symm.fun_comp fun v ↦ (finBasis ℝ F).coord j v)
  exact ⟨⟨u, (A.sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨s, hcoord⟩⟩,
    fun i ↦ (hcoord i).trans (A.sectionChartData_coord_ae_eq μ i s)⟩

end TauCeti.SobolevSection
