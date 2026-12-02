/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Transfer
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Transfer

/-!
# Sobolev sections from interior regularity in the charts

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, and let `V → M`
be a smooth real vector bundle with finite-dimensional model fibre `F`. An element of the Sobolev
space `W^{k,p}(V)` of `TauCeti.SobolevSection` is read in each chart `i` on the whole chart image
`A.image i`, whose boundary is not controlled. This file shows that it is enough to know the
regularity of a section away from these boundaries: if, for every chart `i` and every open set `Q`
with compact closure inside `A.image i`, the coordinates of the chart expression `A.coord i s` are
the values of elements of `W^{k,p}(Q)`, then `s` defines an element of `W^{k,p}(V)`
(`TauCeti.SobolevSection.exists_ae_eq_coord_of_forall_isCompact_closure`).

Interior regularity in chart `i` controls the section on a set `Q i` with compact closure in
`A.image i`, and the chart image `A.image j` is covered by finitely many pieces `P i j` read in
chart `i` inside `Q i` (`TauCeti.FiniteBundleAtlas.exists_transfer_cover`). On each piece the
coordinates in chart `j` are the transfer of those in chart `i`
(`TauCeti.FiniteBundleAtlas.value_transferL_ae_of_coord`), and these glue over the finite cover
(`TauCeti.Wkp.exists_glue`).

Nonlinear operations on Sobolev sections, such as products, are local, and their interior
regularity in a chart is a Euclidean statement; this result turns such statements into
statements about `W^{k,p}(V)`.

## Main results

* `TauCeti.SobolevSection.exists_ae_eq_coord_of_forall_isCompact_closure`: interior regularity in
  every chart gives an element of `W^{k,p}(V)`.
-/

public section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] {A : FiniteBundleAtlas E M F V}

variable [IsManifold 𝓘(ℝ, E) ∞ M]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]

variable {μ : Measure E} [μ.IsAddHaarMeasure]

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

/-- **Sobolev sections from interior regularity.** On a compact manifold without boundary, given
by a finite bundle atlas of a Hausdorff manifold, let `s` be a section of `V` such that for every
chart `i` and every open set `Q` with compact closure inside the chart image `A.image i`, the
coordinates of the chart expression `A.coord i s` on `Q` are the values of elements of
`W^{k,p}(Q)`. Then `s` defines an element of `W^{k,p}(V)`: there is an element whose chart data are
the coordinates of `s`. It is unique by `TauCeti.SobolevSection.eq_of_ae_eq_coord`. -/
theorem exists_ae_eq_coord_of_forall_isCompact_closure [T2Space M] {s : ∀ x, V x}
    (hs : ∀ (i : Fin A.n) (Q : Opens E), IsCompact (closure (Q : Set E)) →
      closure (Q : Set E) ⊆ A.image i → ∀ m : Fin (finrank ℝ F), ∃ u : Wkp μ Q p k,
        (Wkp.value k u : E → ℝ) =ᵐ[μ.restrict Q] fun y ↦ (finBasis ℝ F).repr (A.coord i s y) m) :
    ∃ w : SobolevSection A μ p k,
      ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s := by
  obtain ⟨P, Q, hP, hPc, hPD, hQc, hQ, hPQ, hcov⟩ := A.exists_transfer_cover
  have hPj (i j : Fin A.n) : P i j ≤ A.image j :=
    SetLike.coe_subset_coe.1 ((hP i j).trans (A.overlap_subset_image i j))
  choose u hu using fun i ↦ hs i (Q i) (hQc i) (hQ i)
  -- In chart `j`, the transfers of the chart-`i` coordinates on the pieces `P i j` glue.
  have hv (j : Fin A.n) (m : Fin (finrank ℝ F)) : ∃ v : Wkp μ (A.image j) p k,
      (Wkp.value k v : E → ℝ) =ᵐ[μ.restrict (A.image j)]
        fun y ↦ (finBasis ℝ F).coord m (A.sectionChartData.coord j s y) := by
    obtain ⟨v, hv, -⟩ := Wkp.exists_glue (fun i ↦ hPj i j) (hcov j) k
      (fun i ↦ A.transferL μ p k i j (hPc i j) (hPD i j) (hPQ i j) (u i) m)
      (u := fun y ↦ (finBasis ℝ F).repr (A.coord j s y) m)
      fun i ↦ A.value_transferL_ae_of_coord μ p k (hP i j) (hPc i j) (hPD i j) (hPQ i j) s (u i)
        (hu i) m
    refine ⟨v, hv.trans ?_⟩
    filter_upwards [A.sectionChartData_coord_ae_eq μ j s] with y hy
    rw [hy, Basis.coord_apply]
  choose v hv using hv
  have hcoord (i : Fin A.n) : A.sectionChartData.chartValueL μ p k i v
      =ᵐ[μ.restrict (A.image i)] A.sectionChartData.coord i s :=
    A.sectionChartData.chartValueL_ae_eq_coord μ p k (hv i)
  exact ⟨⟨v, (A.sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨s, hcoord⟩⟩,
    fun i ↦ (hcoord i).trans (A.sectionChartData_coord_ae_eq μ i s)⟩

end SobolevSection

end TauCeti
