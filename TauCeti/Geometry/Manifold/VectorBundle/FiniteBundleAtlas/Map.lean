/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic

/-!
# The image of a finite bundle atlas of a trivial bundle under an open surjection

Let `A` be a finite bundle atlas of the trivial bundle `M × F` and `f : M → N` a continuous open
surjection onto a Hausdorff space, such as a homeomorphism or a covering map. If the closure of the
image under `f` of each chart domain of `A` lies in the source of the preferred chart of `N` at the
image of its centre, the charts of `N` centred at the points `f (A.center i)` with domains
`f '' A.dom i` form a finite bundle atlas `A.map f` of `N × F` (`TauCeti.FiniteBundleAtlas.map`),
indexed by the charts of `A`; distinct charts of `A` lying over the same part of `N` give charts
with the same domain. The reading of a function `s` on `N` in chart `i` of `A.map f` at `f x` is
the reading of `s ∘ f` in chart `i` of `A` at `x` (`TauCeti.FiniteBundleAtlas.coord_map_chart`).
On a compact Hausdorff manifold modelled on a locally compact space, every continuous map that is
injective near each point, such as a local diffeomorphism, has atlases on the closures of whose
chart domains it is injective, and whose images lie in preferred charts as required
(`TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source_and_injOn`).

Pairs of atlases related in this way are what precomposition with a surjective local
diffeomorphism needs on function spaces of sections built chartwise, such as Sobolev spaces
(`TauCeti.SobolevSection.compLocalDiffeomorphL`): the chart readings of `s` and of `s ∘ f` are
then related by the coordinate expressions of `f` alone.

## Main definitions

* `TauCeti.FiniteBundleAtlas.map`: the image of a finite bundle atlas of a trivial bundle under a
  continuous open surjection, when it is one.
* `TauCeti.FiniteBundleAtlas.mapLocalDiffeomorph`, `TauCeti.FiniteBundleAtlas.mapDiffeomorph`: the
  same for a surjective local diffeomorphism and for a diffeomorphism.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_map_chart`: readings in the image atlas.
* `TauCeti.FiniteBundleAtlas.closure_image_subset_source_map`: the closure of each chart image of
  an atlas lies in the domain of the coordinate expression of a diffeomorphism.
* `TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source_and_injOn`: existence of
  atlases with an image atlas, on whose chart domains the map is injective.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F]

namespace FiniteBundleAtlas

section Map

variable [T2Space N] (A : FiniteBundleAtlas E M F (Trivial M F)) (f : M → N)
  (hfc : Continuous f) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
  (hf : ∀ i, closure (f '' A.dom i) ⊆ (chartAt E (f (A.center i))).source)

/-- **The image of a finite bundle atlas under an open surjection.** For a finite bundle atlas `A`
of the trivial bundle `M × F` and a continuous open surjection `f : M → N` onto a Hausdorff space,
such that the closure of the image of each chart domain lies in the source of the preferred chart
at the image of its centre, the charts centred at the points `f (A.center i)` with domains
`f '' A.dom i` form a finite bundle atlas of `N × F`. For a covering map, such as a finite cover
of a torus, distinct charts of `A` may have the same image domain. Its body is exposed so that its
charts are indexed by `Fin A.n` itself. -/
@[expose] def map : FiniteBundleAtlas E N F (Trivial N F) where
  n := A.n
  center i := f (A.center i)
  dom i := f '' A.dom i
  isOpen_dom i := hfo _ (A.isOpen_dom i)
  isCompact_closure_dom i := by
    rw [← image_closure_of_isCompact (A.isCompact_closure_dom i) hfc.continuousOn]
    exact (A.isCompact_closure_dom i).image hfc
  closure_dom_subset_source := hf
  closure_dom_subset_baseSet _ := subset_univ _
  iUnion_dom := by rw [← image_iUnion, A.iUnion_dom, image_univ, hfs.range_eq]

@[simp]
theorem map_n : (A.map f hfc hfo hfs hf).n = A.n :=
  (rfl)

@[simp]
theorem map_center (i : Fin A.n) : (A.map f hfc hfo hfs hf).center i = f (A.center i) :=
  (rfl)

@[simp]
theorem map_dom (i : Fin A.n) : (A.map f hfc hfo hfs hf).dom i = f '' A.dom i :=
  (rfl)

/-- The reading in chart `i` of `A.map f` of a function `s` on `N`, at the image of a point of the
domain of chart `i` of `A`, is the reading in chart `i` of `A` of its composite with `f`. -/
theorem coord_map_chart (s : N → F) {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
    (A.map f hfc hfo hfs hf).coord i s ((A.map f hfc hfo hfs hf).chart i (f x)) =
      A.coord i (s ∘ f) (A.chart i x) := by
  rw [(A.map f hfc hfo hfs hf).coord_chart s (i := i) (mem_image_of_mem f hx),
    A.coord_chart _ hx]
  simp

end Map

section LocalDiffeomorph

variable [NormedSpace ℝ E] [T2Space N] (A : FiniteBundleAtlas E M F (Trivial M F))

/-- The image atlas `A.map f` (`TauCeti.FiniteBundleAtlas.map`) of `A` under a smooth surjective
local diffeomorphism `f`, which is continuous and open. -/
abbrev mapLocalDiffeomorph {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hfs : Function.Surjective f)
    (hA : ∀ i, closure (f '' A.dom i) ⊆ (chartAt E (f (A.center i))).source) :
    FiniteBundleAtlas E N F (Trivial N F) :=
  A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA

/-- The image atlas `A.map φ` (`TauCeti.FiniteBundleAtlas.map`) of `A` under a smooth
diffeomorphism `φ`, which is a surjective local diffeomorphism. -/
abbrev mapDiffeomorph (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source) :
    FiniteBundleAtlas E N F (Trivial N F) :=
  A.mapLocalDiffeomorph φ.isLocalDiffeomorph φ.surjective hφ

/-- The closure of the image of chart `i` of `A` lies in the domain of the coordinate expression
of `φ` from chart `i` of `A` to chart `i` of its image atlas. -/
theorem closure_image_subset_source_map (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source) (i : Fin A.n) :
    closure (A.image i : Set E) ⊆ ((A.chart i).symm ≫ₕ φ.toHomeomorph.transOpenPartialHomeomorph
      ((A.mapDiffeomorph φ hφ).chart i)).source := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
  have hxs : x ∈ (A.chart i).source := A.closure_dom_subset_source i hx
  have hφx : φ x ∈ ((A.mapDiffeomorph φ hφ).chart i).source :=
    hφ i (image_closure_subset_closure_image φ.continuous (mem_image_of_mem φ hx))
  refine ⟨(A.chart i).map_source hxs, ?_⟩
  simpa [(A.chart i).left_inv hxs] using hφx

end LocalDiffeomorph

/-- **Atlases with an image atlas under a locally injective map.** On a compact Hausdorff manifold
`M` modelled on a locally compact space, for every continuous map `f : M → N` to a Hausdorff space
that is injective near each point, such as a local diffeomorphism, there is a finite bundle atlas
of `M × F` such that `f` is injective on the closure of each chart domain, and the closure of the
image of each chart domain lies in the source of the preferred chart of `N` at the image of its
centre. When `f` is moreover open and surjective, the images of its charts form the atlas
`TauCeti.FiniteBundleAtlas.map`. -/
theorem exists_closure_image_dom_subset_source_and_injOn [LocallyCompactSpace E] [CompactSpace M]
    [T2Space M] [T2Space N] {f : M → N} (hfc : Continuous f) (hfi : IsLocallyInjective f) :
    ∃ A : FiniteBundleAtlas E M F (Trivial M F), ∀ i,
      closure (f '' A.dom i) ⊆ (chartAt E (f (A.center i))).source ∧
        InjOn f (closure (A.dom i)) := by
  choose t hto hxt hti using hfi
  obtain ⟨A, hA⟩ := exists_closure_dom_subset (E := E) (F := F) (V := Trivial M F)
    (fun x ↦ f ⁻¹' (chartAt E (f x)).source ∩ t x)
    (fun x ↦ ((chartAt E (f x)).open_source.preimage hfc).inter (hto x))
    (fun x ↦ ⟨mem_chart_source E (f x), hxt x⟩)
  refine ⟨A, fun i ↦ ⟨?_, (hti _).mono ((hA i).trans inter_subset_right)⟩⟩
  rw [← image_closure_of_isCompact (A.isCompact_closure_dom i) hfc.continuousOn]
  exact image_subset_iff.2 ((hA i).trans inter_subset_left)

end FiniteBundleAtlas

end TauCeti
