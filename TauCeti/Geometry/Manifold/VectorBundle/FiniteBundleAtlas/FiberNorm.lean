/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Fibre norms and the readings of a finite bundle atlas

Let `V → M` be a real vector bundle with finite-dimensional model fibre `F` and a continuous fibre
norm, and let `A` be a finite bundle atlas of `V`. The closures of the chart domains of `A` are
compact subsets of the base sets of its trivializations, over which the fibre norms are uniformly
comparable to the norm of `F`. So the norm of the value of a section at a point and the norm in `F`
of its reading in a chart around that point are comparable, with one constant for all charts, points
and sections. In particular, for every section `u` of `V`, a bound on the fibre norms of `u` gives a
bound on its readings in the charts of `A`, and conversely.

## Main results

* `TauCeti.FiniteBundleAtlas.exists_norm_coord_chart_le_and_norm_le`: the comparison at a point.
* `TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_le_and_norm_le`: the comparison of uniform
  bounds.
-/

public section

open Bundle
open scoped NNReal

namespace TauCeti.FiniteBundleAtlas

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]

/-- **Chart readings and fibre norms are comparable.** For a continuous fibre norm there is a
constant `C` with `‖uᵢ(φᵢ x)‖ ≤ C ‖u x‖` and `‖u x‖ ≤ C ‖uᵢ(φᵢ x)‖` for every section `u` and every
point `x` of the domain of a chart `φᵢ`, where `uᵢ` is the reading of `u` in that chart. -/
theorem exists_norm_coord_chart_le_and_norm_le (A : FiniteBundleAtlas E M F V) :
    ∃ C : ℝ≥0, ∀ (u : ∀ x, V x) (i : Fin A.n), ∀ x ∈ A.dom i,
      ‖A.coord i u (A.chart i x)‖ ≤ C * ‖u x‖ ∧ ‖u x‖ ≤ C * ‖A.coord i u (A.chart i x)‖ := by
  choose C₁ C₂ h using fun i ↦ (A.triv i).exists_norm_symm_le_and_norm_le_of_isCompact ℝ
    (A.isCompact_closure_dom i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₁', hC₁⟩ := Finite.exists_le C₁
  obtain ⟨C₂', hC₂⟩ := Finite.exists_le C₂
  refine ⟨max C₁' C₂', fun u i x hx ↦ ?_⟩
  have hb := A.dom_subset_baseSet i hx
  have hxi := h i x (subset_closure hx) (A.coord i u (A.chart i x))
  -- The value of a section is read back from its reading by the inverse trivialization.
  rw [← (A.triv i).symmL_apply (R := ℝ) hb,
    A.symmL_coord_chart (A.dom_subset_chart_source i hx) hb u] at hxi
  exact ⟨hxi.2.trans (by gcongr; exact (hC₂ i).trans (le_max_right _ _)),
    hxi.1.trans (by gcongr; exact (hC₁ i).trans (le_max_left _ _))⟩

/-- **The fibre norms and the readings of a section bound each other.** -/
theorem exists_forall_norm_coord_le_and_norm_le (A : FiniteBundleAtlas E M F V) :
    ∃ C : ℝ≥0, (∀ (u : ∀ x, V x) (B : ℝ), (∀ x, ‖u x‖ ≤ B) →
        ∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ C * B) ∧
      ∀ (u : ∀ x, V x) (B : ℝ), (∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B) →
        ∀ x, ‖u x‖ ≤ C * B := by
  obtain ⟨C, hC⟩ := A.exists_norm_coord_chart_le_and_norm_le
  refine ⟨C, fun u B hB i y hy ↦ ?_, fun u B hB x ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    exact ((hC u i x hx).1).trans (by gcongr; exact hB x)
  · obtain ⟨i, hx⟩ := A.exists_mem_dom x
    exact ((hC u i x hx).2).trans (by gcongr; exact hB i _ (A.mem_image.2 ⟨x, hx, rfl⟩))

end TauCeti.FiniteBundleAtlas
