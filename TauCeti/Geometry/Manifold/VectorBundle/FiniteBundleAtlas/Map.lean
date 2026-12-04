/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic

/-!
# The image of a finite bundle atlas of a trivial bundle under a homeomorphism

Let `A` be a finite bundle atlas of the trivial bundle `M × F` and `φ : M ≃ₜ N` a homeomorphism.
If the closure of the image under `φ` of each chart domain of `A` lies in the source of the
preferred chart of `N` at the image of its centre, the charts of `N` centred at the points
`φ (A.center i)` with domains `φ '' A.dom i` form a finite bundle atlas `A.map φ` of `N × F`
(`TauCeti.FiniteBundleAtlas.map`), indexed by the charts of `A`. The reading of a function `s` on
`N` in chart `i` of `A.map φ` at `φ x` is the reading of `s ∘ φ` in chart `i` of `A` at `x`
(`TauCeti.FiniteBundleAtlas.coord_map_chart`). On a compact Hausdorff manifold modelled on a
locally compact space every homeomorphism has atlases with an image atlas
(`TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source`).

Pairs of atlases related in this way are what precomposition with a diffeomorphism needs on
function spaces of sections built chartwise, such as Sobolev spaces
(`TauCeti.SobolevSection.compDiffeomorphL`): the chart readings of `s` and of `s ∘ φ` are then
related by the coordinate expressions of `φ` alone.

## Main definitions

* `TauCeti.FiniteBundleAtlas.map`: the image of a finite bundle atlas of a trivial bundle under a
  homeomorphism, when it is one.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_map_chart`: readings in the image atlas.
* `TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source`: existence of atlases with an
  image atlas.
-/

public section

noncomputable section

open Bundle Set

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F]

namespace FiniteBundleAtlas

section Map

variable (A : FiniteBundleAtlas E M F (Trivial M F)) (φ : M ≃ₜ N)
  (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source)

/-- **The image of a finite bundle atlas under a homeomorphism.** For a finite bundle atlas `A` of
the trivial bundle `M × F` and a homeomorphism `φ : M ≃ₜ N` such that the closure of the image of
each chart domain lies in the source of the preferred chart at the image of its centre, the charts
centred at the points `φ (A.center i)` with domains `φ '' A.dom i` form a finite bundle atlas of
`N × F`. Its body is exposed so that its charts are indexed by `Fin A.n` itself. -/
@[expose] def map : FiniteBundleAtlas E N F (Trivial N F) where
  n := A.n
  center i := φ (A.center i)
  dom i := φ '' A.dom i
  isOpen_dom i := φ.isOpenMap _ (A.isOpen_dom i)
  isCompact_closure_dom i := by
    rw [← φ.image_closure]
    exact (A.isCompact_closure_dom i).image φ.continuous
  closure_dom_subset_source := hφ
  closure_dom_subset_baseSet _ := subset_univ _
  iUnion_dom := by rw [← image_iUnion, A.iUnion_dom, image_univ, φ.range_coe]

@[simp]
theorem map_n : (A.map φ hφ).n = A.n :=
  (rfl)

@[simp]
theorem map_center (i : Fin A.n) : (A.map φ hφ).center i = φ (A.center i) :=
  (rfl)

@[simp]
theorem map_dom (i : Fin A.n) : (A.map φ hφ).dom i = φ '' A.dom i :=
  (rfl)

/-- The reading in chart `i` of `A.map φ` of a function on `N`, at the image of a point of the
domain of chart `i` of `A`, is the reading in chart `i` of `A` of its composite with `φ`. -/
theorem coord_map_chart (s : N → F) {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
    (A.map φ hφ).coord i s ((A.map φ hφ).chart i (φ x)) = A.coord i (s ∘ φ) (A.chart i x) := by
  rw [(A.map φ hφ).coord_chart s (i := i) (mem_image_of_mem φ hx), A.coord_chart _ hx]
  simp

end Map

/-- **Atlases with an image atlas.** On a compact Hausdorff manifold `M` modelled on a locally
compact space, for every homeomorphism `φ : M ≃ₜ N` there is a finite bundle atlas of `M × F`
whose image under `φ` is again a finite bundle atlas (`TauCeti.FiniteBundleAtlas.map`). -/
theorem exists_closure_image_dom_subset_source [LocallyCompactSpace E] [CompactSpace M]
    [T2Space M] (φ : M ≃ₜ N) :
    ∃ A : FiniteBundleAtlas E M F (Trivial M F),
      ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source := by
  obtain ⟨A, hA⟩ := exists_closure_dom_subset (E := E) (F := F) (V := Trivial M F)
    (fun x ↦ φ ⁻¹' (chartAt E (φ x)).source)
    (fun x ↦ (chartAt E (φ x)).open_source.preimage φ.continuous)
    (fun x ↦ mem_chart_source E (φ x))
  refine ⟨A, fun i ↦ ?_⟩
  rw [← φ.image_closure]
  exact (image_mono (hA i)).trans (image_preimage_subset _ _)

end FiniteBundleAtlas

end TauCeti
