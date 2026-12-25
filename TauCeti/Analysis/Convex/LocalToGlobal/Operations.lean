/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.Pointwise.Set
public import TauCeti.Analysis.Convex.LocalToGlobal
public import TauCeti.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Operations on convexity charts

A convexity chart of a map `f : X → E` (`TauCeti.IsConvexChart`) is an open set `U` on which `f`
is open onto its image, the image `f '' U` being convex, with preconnected fibres. These are the
local data of the local-to-global principle for convexity. This file records how convexity charts
behave under the operations that move them between spaces, as in the proof of Kirwan's convexity
theorem, where charts of the torus moment map of a symplectic cross-section become charts of the
moment map of the whole group.

* **Local model of the image.** On a convexity chart `U` where `f` is continuous, `f` maps the
  neighbourhood filter of each point `x` onto the neighbourhood filter of `f x` within `f '' U`
  (`TauCeti.IsConvexChart.map_nhds_eq_nhdsWithin_image`), so the local shape of the image near
  `f x` is that of the image of the chart.
* **Congruence and shrinking.** A convexity chart of `f` is one of every map agreeing with `f` on
  it (`TauCeti.IsConvexChart.congr`), and when `f` is continuous on it, its trace `U ∩ f ⁻¹' O` on
  the preimage of an open convex set `O` is again a convexity chart
  (`TauCeti.IsConvexChart.inter_preimage`).
* **Injective linear maps.** Composing with an injective continuous linear map out of a
  finite-dimensional space preserves convexity charts
  (`TauCeti.IsConvexChart.continuousLinearMap_comp`).
* **Preconnectedness.** A convexity chart is preconnected
  (`TauCeti.IsConvexChart.isPreconnected`), being the preimage of its convex image, and so are its
  points over any convex set (`TauCeti.IsConvexChart.isPreconnected_inter_preimage_of_convex`).
* **Density.** If the points of the image lying in a set `C` are dense in the image, the points of
  the chart mapped into `C` are dense in the chart
  (`TauCeti.IsConvexChart.subset_closure_inter_preimage`).
* **Embeddings.** A convexity chart contained in the image of an embedding `e` pulls back to a
  convexity chart of `f ∘ e` (`TauCeti.IsConvexChart.comp_isEmbedding`).
* **Open maps.** A convexity chart `U` of `f ∘ π` pushes forward to the convexity chart `π '' U`
  of `f` along a continuous open map `π` (`TauCeti.IsConvexChart.image_of_isOpenMap`).
* **Saturation.** Let a preconnected group `G` act continuously on `X`, let `f` be invariant, and
  let `ι : S → X` be continuous. If `V` is a convexity chart of `f ∘ ι` whose saturation
  `G • ι(V)` is open, then that saturation is a convexity chart of `f`
  (`TauCeti.IsConvexChart.univ_smul_image`): its image is `f(ι(V))`, its fibres are the
  saturations of those of `f ∘ ι` in `V`, and `f` maps an open subset `W` of it onto the image of
  the open set `V ∩ ι⁻¹(G • W)`.
* **Components of a preimage.** If `φ` is proper and every point of the preimage `φ⁻¹(W)` of a
  convex open set lies in a convexity chart inside `φ⁻¹(W)`, then `φ` maps every connected
  component of `φ⁻¹(W)` onto a convex set, with preconnected fibres
  (`IsProperMap.convex_image_connectedComponentIn_of_isConvexChart`,
  `IsProperMap.isPreconnected_connectedComponentIn_inter_preimage_singleton_of_isConvexChart`).
  The component is a connected space, its convexity charts are those of `φ⁻¹(W)` meeting it, and
  `φ` is proper from it into `W` (`IsProperMap.codRestrict_connectedComponentIn`), so the
  local-to-global principle applies.

## References

* J. Hilgert, K.-H. Neeb, W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Mathematica 94 (1994), 129–180, Sections 3 and 4.
-/

public section

open Filter Function Set Topology
open scoped Pointwise

namespace TauCeti.IsConvexChart

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : X → E} {U : Set X}

/-- A convexity chart of `f` is a convexity chart of every map agreeing with `f` on it. -/
theorem congr (hU : IsConvexChart f U) (hfg : EqOn f g U) : IsConvexChart g U where
  isOpen := hU.isOpen
  convex_image := hfg.image_eq ▸ hU.convex_image
  image_mem_nhdsWithin W hW hWo x hx := by
    rw [← (hfg.mono hW).image_eq, ← hfg.image_eq, ← hfg (hW hx)]
    exact hU.image_mem_nhdsWithin W hW hWo x hx
  isPreconnected_inter_preimage_singleton v := by
    convert hU.isPreconnected_inter_preimage_singleton v using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, (hfg hx).trans h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, (hfg hx).symm.trans h⟩⟩

/-- **A convexity chart is a local model of the image.** If `f` is continuous on a convexity chart
`U`, then at every point `x ∈ U` it maps the neighbourhood filter of `x` onto the neighbourhood
filter of `f x` within the image `f '' U`. -/
theorem map_nhds_eq_nhdsWithin_image (hU : IsConvexChart f U) (hf : ContinuousOn f U) {x : X}
    (hx : x ∈ U) :
    map f (𝓝 x) = 𝓝[f '' U] (f x) := by
  refine le_antisymm (le_inf ((hf.continuousAt (hU.isOpen.mem_nhds hx)).tendsto)
    (le_principal_iff.mpr (image_mem_map (hU.isOpen.mem_nhds hx)))) fun S hS ↦ ?_
  -- `f` maps an open neighbourhood of `x` inside `U ∩ f⁻¹(S)` onto a neighbourhood within `f '' U`.
  obtain ⟨W, hWS, hWo, hxW⟩ :=
    mem_nhds_iff.mp (inter_mem (hU.isOpen.mem_nhds hx) (mem_map.mp hS))
  exact mem_of_superset
    (hU.image_mem_nhdsWithin W (hWS.trans inter_subset_left) hWo x hxW)
    ((image_mono (hWS.trans inter_subset_right)).trans (image_preimage_subset f S))

/-- **Shrinking a convexity chart.** If `f` is continuous on a convexity chart `U`, the trace
`U ∩ f ⁻¹' O` of `U` on the preimage of an open convex set `O` is a convexity chart. -/
theorem inter_preimage (hU : IsConvexChart f U) (hf : ContinuousOn f U) {O : Set E}
    (hO : IsOpen O) (hOc : Convex ℝ O) : IsConvexChart f (U ∩ f ⁻¹' O) where
  isOpen := hf.isOpen_inter_preimage hU.isOpen hO
  convex_image := by
    rw [image_inter_preimage]
    exact hU.convex_image.inter hOc
  image_mem_nhdsWithin W hW hWo x hx :=
    nhdsWithin_mono _ (image_mono inter_subset_left)
      (hU.image_mem_nhdsWithin W (hW.trans inter_subset_left) hWo x hx)
  isPreconnected_inter_preimage_singleton v := by
    by_cases hv : v ∈ O
    · convert hU.isPreconnected_inter_preimage_singleton v using 1
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨⟨hx, _⟩, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨⟨hx, h ▸ hv⟩, h⟩⟩
    · convert isPreconnected_empty
      refine eq_empty_of_forall_notMem fun x ⟨⟨_, hxO⟩, hx⟩ ↦ hv ?_
      rwa [mem_preimage, mem_singleton_iff.mp hx] at hxO

/-- **Composing with an injective linear map.** If `L` is an injective continuous linear map out
of a finite-dimensional space, a convexity chart of `f` is one of `L ∘ f`. -/
theorem continuousLinearMap_comp [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hU : IsConvexChart f U) (L : E →L[ℝ] F) (hL : Injective L) :
    IsConvexChart (L ∘ f) U where
  isOpen := hU.isOpen
  convex_image := by
    rw [image_comp]
    exact hU.convex_image.linear_image (L : E →ₗ[ℝ] F)
  image_mem_nhdsWithin W hW hWo x hx := by
    -- `L` is a closed embedding, so it is open from `f '' U` onto its image.
    have h := (L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)).isEmbedding
      |>.map_nhdsWithin_eq (f '' U) (f x)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [image_comp, image_comp, comp_apply, ← h]
    exact image_mem_map (hU.image_mem_nhdsWithin W hW hWo x hx)
  isPreconnected_inter_preimage_singleton v := by
    by_cases hv : ∃ w, L w = v
    · obtain ⟨w, rfl⟩ := hv
      convert hU.isPreconnected_inter_preimage_singleton w using 2
      ext x
      simp [hL.eq_iff]
    · convert isPreconnected_empty
      exact eq_empty_of_forall_notMem fun x ⟨_, hx⟩ ↦ hv ⟨f x, hx⟩

/-- **A convexity chart is preconnected**: it is the preimage of its image, which is convex. -/
theorem isPreconnected (hU : IsConvexChart f U) : IsPreconnected U := by
  simpa [inter_eq_left.mpr (subset_preimage_image f U)] using
    hU.isPreconnected_inter_preimage hU.convex_image.isPreconnected subset_rfl

/-- In a convexity chart `U` of `f`, the points mapped into a convex set `C` form a preconnected
set: they lie over the convex part `f '' U ∩ C` of the image. -/
theorem isPreconnected_inter_preimage_of_convex (hU : IsConvexChart f U) {C : Set E}
    (hC : Convex ℝ C) : IsPreconnected (U ∩ f ⁻¹' C) := by
  have h := hU.isPreconnected_inter_preimage (hU.convex_image.inter hC).isPreconnected
    inter_subset_left
  rwa [preimage_inter, ← inter_assoc, inter_eq_left.2 (subset_preimage_image f U)] at h

/-- **Preimages of dense parts of the image are dense.** In a convexity chart `U` of `f`, if the
points of `f '' U` lying in `C` are dense in `f '' U`, then the points of `U` mapped into `C` are
dense in `U`, since `f` maps the open subsets of `U` onto relatively open subsets of `f '' U`. -/
theorem subset_closure_inter_preimage (hU : IsConvexChart f U) {C : Set E}
    (hC : f '' U ⊆ closure (f '' U ∩ C)) : U ⊆ closure (U ∩ f ⁻¹' C) := by
  refine fun x hx ↦ mem_closure_iff.2 fun W hWo hxW ↦ ?_
  have hW := hU.image_mem_nhdsWithin (W ∩ U) inter_subset_right (hWo.inter hU.isOpen) x ⟨hxW, hx⟩
  -- A point of `f '' U ∩ C` near `f x` lies in the relative neighbourhood `f '' (W ∩ U)`.
  have := mem_closure_iff_nhdsWithin_neBot.1 (hC (mem_image_of_mem f hx))
  obtain ⟨_, ⟨y, ⟨hyW, hyU⟩, rfl⟩, -, hyC⟩ := nonempty_of_mem (f := 𝓝[f '' U ∩ C] (f x))
    (inter_mem (nhdsWithin_mono _ inter_subset_left hW) self_mem_nhdsWithin)
  exact ⟨y, hyW, hyU, hyC⟩

/-- **Pulling back along an embedding.** If `e : Y → X` is an embedding and the convexity chart
`U` of `f` lies in the image of `e`, then `e ⁻¹' U` is a convexity chart of `f ∘ e`. The image of
`e` need not be open. -/
theorem comp_isEmbedding {Y : Type*} [TopologicalSpace Y] {e : Y → X} (he : IsEmbedding e)
    (hU : IsConvexChart f U) (hUe : U ⊆ range e) : IsConvexChart (f ∘ e) (e ⁻¹' U) where
  isOpen := hU.isOpen.preimage he.continuous
  convex_image := by
    rw [image_comp, image_preimage_eq_of_subset hUe]
    exact hU.convex_image
  image_mem_nhdsWithin W hW hWo x hx := by
    -- `U` is open in `X`, so the open subsets of `e ⁻¹' U` are images of open subsets of `U`:
    -- `W` is the preimage of an open set `O`, and `e '' W = O ∩ U` is open in `X`.
    obtain ⟨O, hO, rfl⟩ := he.isInducing.isOpen_iff.mp hWo
    have hOU : e '' (e ⁻¹' O) = O ∩ U := by
      rw [← image_preimage_eq_of_subset (inter_subset_right.trans hUe), preimage_inter,
        inter_eq_left.mpr hW]
    rw [image_comp, image_comp, image_preimage_eq_of_subset hUe, comp_apply, hOU]
    exact hU.image_mem_nhdsWithin (O ∩ U) inter_subset_right (hO.inter hU.isOpen) (e x)
      (hOU ▸ mem_image_of_mem e hx)
  isPreconnected_inter_preimage_singleton v := by
    rw [preimage_comp, ← preimage_inter, ← he.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (inter_subset_left.trans hUe)]
    exact hU.isPreconnected_inter_preimage_singleton v

/-- **Pushing forward along an open map.** If `π : Y → X` is continuous and open and `U` is a
convexity chart of `f ∘ π`, then `π '' U` is a convexity chart of `f`: it has the same image, and
its fibres are the images of those of `f ∘ π` in `U`. This carries convexity charts from a space of
representatives to a quotient, such as a balanced product. -/
theorem image_of_isOpenMap {Y : Type*} [TopologicalSpace Y] {π : Y → X} (hπc : Continuous π)
    (hπ : IsOpenMap π) {U : Set Y} (hU : IsConvexChart (f ∘ π) U) : IsConvexChart f (π '' U) where
  isOpen := hπ U hU.isOpen
  convex_image := by
    rw [← image_comp]
    exact hU.convex_image
  image_mem_nhdsWithin W hW hWo x hx := by
    -- `f` maps `W` onto the image under `f ∘ π` of the open set `U ∩ π⁻¹(W)`.
    have himage : f '' W = (f ∘ π) '' (U ∩ π ⁻¹' W) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hW hy
        exact ⟨u, ⟨hu, hy⟩, rfl⟩
      · rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
        exact ⟨π u, hu, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hW hx
    rw [himage, ← image_comp]
    exact hU.image_mem_nhdsWithin _ inter_subset_left (hU.isOpen.inter (hWo.preimage hπc)) u
      ⟨hu, hx⟩
  isPreconnected_inter_preimage_singleton v := by
    rw [← image_inter_preimage, ← preimage_comp]
    exact (hU.isPreconnected_inter_preimage_singleton v).image _ hπc.continuousOn

section Saturation

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

variable [PreconnectedSpace G] [ContinuousSMul G X]

/-- **Saturating a convexity chart.** Let a preconnected group `G` act continuously on `X`, let
`f` be `G`-invariant, and let `ι : S → X` be continuous. If `V` is a convexity chart of `f ∘ ι`
whose saturation `G • ι(V)` is open, then this saturation is a convexity chart of `f`. -/
theorem univ_smul_image {S : Type*} [TopologicalSpace S] {ι : S → X} (hι : Continuous ι)
    (hf : ∀ (g : G) x, f (g • x) = f x) {V : Set S} (hV : IsConvexChart (f ∘ ι) V)
    (hVo : IsOpen ((univ : Set G) • (ι '' V))) :
    IsConvexChart f ((univ : Set G) • (ι '' V)) where
  isOpen := hVo
  convex_image := by
    rw [image_univ_smul_of_forall_apply_smul_eq hf, ← image_comp]
    exact hV.convex_image
  image_mem_nhdsWithin W hW hWo x hx := by
    -- `f` maps `W` onto the image under `f ∘ ι` of the open set `V ∩ ι⁻¹(G • W)`.
    have himage : f '' W = (f ∘ ι) '' (V ∩ ι ⁻¹' ((univ : Set G) • W)) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨g, -, _, ⟨s, hs, rfl⟩, rfl⟩ := hW hy
        refine ⟨s, ⟨hs, g⁻¹, mem_univ _, g • ι s, hy, inv_smul_smul g (ι s)⟩, ?_⟩
        exact (hf g (ι s)).symm
      · rintro _ ⟨s, ⟨-, g, -, y, hy, hgy⟩, rfl⟩
        exact ⟨y, hy, by rw [comp_apply, ← hgy, hf]⟩
    obtain ⟨g, -, _, ⟨s, hs, rfl⟩, rfl⟩ := hW hx
    rw [himage, image_univ_smul_of_forall_apply_smul_eq hf, ← image_comp, hf]
    refine hV.image_mem_nhdsWithin _ inter_subset_left
      (hV.isOpen.inter ((hWo.smul_left (s := (univ : Set G))).preimage hι)) s
      ⟨hs, g⁻¹, mem_univ _, g • ι s, hx, inv_smul_smul g (ι s)⟩
  isPreconnected_inter_preimage_singleton v := by
    -- The fibre is the saturation of the fibre of `f ∘ ι` in `V`.
    have hfib : (univ : Set G) • ι '' V ∩ f ⁻¹' {v} =
        (fun q : G × S ↦ q.1 • ι q.2) '' (univ ×ˢ (V ∩ (f ∘ ι) ⁻¹' {v})) := by
      ext x
      constructor
      · rintro ⟨⟨g, -, _, ⟨s, hs, rfl⟩, rfl⟩, hv⟩
        exact ⟨(g, s), ⟨mem_univ _, hs, (hf g (ι s)).symm.trans hv⟩, rfl⟩
      · rintro ⟨⟨g, s⟩, ⟨-, hs, hv⟩, rfl⟩
        exact ⟨⟨g, mem_univ _, ι s, ⟨s, hs, rfl⟩, rfl⟩, (hf g (ι s)).trans hv⟩
    rw [hfib]
    exact (isPreconnected_univ.prod (hV.isPreconnected_inter_preimage_singleton v)).image _
      (continuous_fst.smul (hι.comp continuous_snd)).continuousOn

end Saturation

end TauCeti.IsConvexChart

namespace TauCeti

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {φ : X → E} {W : Set E}

/-- On a connected component `K` of the preimage `φ⁻¹(W)` of a convex open set under a proper map
with convexity charts inside `φ⁻¹(W)`, the local-to-global principle applies to `φ` restricted to
`K`, as a map proper into `W`: its image is convex and its fibres are preconnected. -/
private theorem convex_image_and_isPreconnected_connectedComponentIn (hφ : IsProperMap φ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    (hloc : ∀ x ∈ φ ⁻¹' W, ∃ U ⊆ φ ⁻¹' W, x ∈ U ∧ IsConvexChart φ U) (x₀ : X) :
    Convex ℝ (φ '' connectedComponentIn (φ ⁻¹' W) x₀) ∧
      ∀ v, IsPreconnected (connectedComponentIn (φ ⁻¹' W) x₀ ∩ φ ⁻¹' {v}) := by
  set K := connectedComponentIn (φ ⁻¹' W) x₀
  by_cases hx₀ : x₀ ∈ φ ⁻¹' W
  swap
  · simp [K, connectedComponentIn_eq_empty hx₀, convex_empty, isPreconnected_empty]
  have hKW : K ⊆ φ ⁻¹' W := connectedComponentIn_subset _ x₀
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr hx₀)
  have hproper := hφ.codRestrict_connectedComponentIn W x₀
  -- Convexity charts inside `φ⁻¹(W)` are preconnected, so those meeting `K` lie in `K`.
  have hloc' : ∀ k : K, ∃ U, k ∈ U ∧ IsConvexChart (φ ∘ Subtype.val) U := by
    intro k
    obtain ⟨U, hUW, hkU, hU⟩ := hloc k (hKW k.property)
    have hUK : U ⊆ K := by
      rw [show K = connectedComponentIn (φ ⁻¹' W) k from connectedComponentIn_eq k.property]
      exact hU.isPreconnected.subset_connectedComponentIn hkU hUW
    exact ⟨Subtype.val ⁻¹' U, hkU, hU.comp_isEmbedding Topology.IsEmbedding.subtypeVal
      fun u hu ↦ ⟨⟨u, hUK hu⟩, rfl⟩⟩
  refine ⟨?_, fun v ↦ ?_⟩
  · have := hproper.convex_range_of_codRestrict_of_isConvexChart hW hWc hloc'
    rwa [range_comp, Subtype.range_coe] at this
  · have := (hproper.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart hW hWc
      hloc' v).image _ continuous_subtypeVal.continuousOn
    rwa [preimage_comp, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm] at this

end TauCeti

namespace IsProperMap

open TauCeti

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {φ : X → E} {W : Set E}

/-- **The local-to-global principle on the components of a preimage.** Let `φ` be a proper map from
a Hausdorff space to a finite-dimensional real normed space and `W` a convex open set, and suppose
every point of `φ⁻¹(W)` lies in a convexity chart of `φ` contained in `φ⁻¹(W)`. Then `φ` maps
every connected component of `φ⁻¹(W)` onto a convex set. -/
theorem convex_image_connectedComponentIn_of_isConvexChart (hφ : IsProperMap φ) (hW : IsOpen W)
    (hWc : Convex ℝ W) (hloc : ∀ x ∈ φ ⁻¹' W, ∃ U ⊆ φ ⁻¹' W, x ∈ U ∧ IsConvexChart φ U)
    (x₀ : X) : Convex ℝ (φ '' connectedComponentIn (φ ⁻¹' W) x₀) :=
  (convex_image_and_isPreconnected_connectedComponentIn hφ hW hWc hloc x₀).1

/-- **The local-to-global principle for fibres on the components of a preimage.** Let `φ` be a
proper map from a Hausdorff space to a finite-dimensional real normed space and `W` a convex open
set, and suppose every point of `φ⁻¹(W)` lies in a convexity chart of `φ` contained in `φ⁻¹(W)`.
Then the fibres of `φ` in every connected component of `φ⁻¹(W)` are preconnected. -/
theorem isPreconnected_connectedComponentIn_inter_preimage_singleton_of_isConvexChart
    (hφ : IsProperMap φ) (hW : IsOpen W) (hWc : Convex ℝ W)
    (hloc : ∀ x ∈ φ ⁻¹' W, ∃ U ⊆ φ ⁻¹' W, x ∈ U ∧ IsConvexChart φ U) (x₀ : X) (v : E) :
    IsPreconnected (connectedComponentIn (φ ⁻¹' W) x₀ ∩ φ ⁻¹' {v}) :=
  (convex_image_and_isPreconnected_connectedComponentIn hφ hW hWc hloc x₀).2 v

end IsProperMap
