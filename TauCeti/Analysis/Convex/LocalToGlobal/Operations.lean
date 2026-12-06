/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Operations on convexity charts

A convexity chart `U` of a map `f : X → E` (`TauCeti.IsConvexChart`) is an open set on whose
image `f` is open onto a convex set, with preconnected fibres. These are the local data of the
local-to-global principle for convexity. This file records how convexity charts behave under the
operations that move them between spaces, as in the proof of Kirwan's convexity theorem, where
charts of the torus moment map of a symplectic cross-section become charts of the moment map of
the whole group.

* **Congruence and shrinking.** A convexity chart of `f` is one of every map agreeing with `f` on
  it (`TauCeti.IsConvexChart.congr`), and when `f` is continuous on it, its trace `U ∩ f ⁻¹' O` on
  the preimage of an open convex set `O` is again a convexity chart
  (`TauCeti.IsConvexChart.inter_preimage`).
* **Injective linear maps.** Composing with an injective continuous linear map out of a
  finite-dimensional space preserves convexity charts
  (`TauCeti.IsConvexChart.continuousLinearMap_comp`).
* **Preconnectedness.** A convexity chart is preconnected
  (`TauCeti.IsConvexChart.isPreconnected`), being the preimage of its convex image.
* **Embeddings.** A convexity chart contained in the image of an embedding `e` pulls back to a
  convexity chart of `f ∘ e` (`TauCeti.IsConvexChart.comp_isEmbedding`).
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
  `φ` is proper from it into `W`, so the local-to-global principle applies.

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
of a finite-dimensional space, a convexity chart of `f` is one of `L ∘ f`. Such an `L` is a closed
embedding, so it is open from `f '' U` onto its image. -/
theorem continuousLinearMap_comp [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hU : IsConvexChart f U) (L : E →L[ℝ] F) (hL : Injective L) :
    IsConvexChart (L ∘ f) U where
  isOpen := hU.isOpen
  convex_image := by
    rw [image_comp]
    exact hU.convex_image.linear_image (L : E →ₗ[ℝ] F)
  image_mem_nhdsWithin W hW hWo x hx := by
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

/-- **Pulling back along an embedding.** If `e : Y → X` is an embedding and the convexity chart
`U` of `f` lies in the image of `e`, then `e ⁻¹' U` is a convexity chart of `f ∘ e`. The image of
`e` need not be open: `U` is open in `X`, so its open subsets in `Y` are images of open sets of `X`
contained in `U`. -/
theorem comp_isEmbedding {Y : Type*} [TopologicalSpace Y] {e : Y → X} (he : IsEmbedding e)
    (hU : IsConvexChart f U) (hUe : U ⊆ range e) : IsConvexChart (f ∘ e) (e ⁻¹' U) where
  isOpen := hU.isOpen.preimage he.continuous
  convex_image := by
    rw [image_comp, image_preimage_eq_of_subset hUe]
    exact hU.convex_image
  image_mem_nhdsWithin W hW hWo x hx := by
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

section Saturation

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

omit [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] in
/-- The image of the saturation `G • A` under an invariant map is the image of `A`. -/
theorem _root_.Set.image_univ_smul_of_forall_apply_smul_eq {Z : Type*} {φ : X → Z}
    (hφ : ∀ (g : G) x, φ (g • x) = φ x) (A : Set X) :
    φ '' ((univ : Set G) • A) = φ '' A := by
  refine subset_antisymm ?_ (image_mono fun a ha ↦ ⟨1, mem_univ _, a, ha, one_smul G a⟩)
  rintro _ ⟨_, ⟨g, -, a, ha, rfl⟩, rfl⟩
  exact ⟨a, ha, (hφ g a).symm⟩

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

omit [T2Space X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A proper map `φ` restricted to a connected component `K` of the preimage `φ⁻¹(W)` of an open
set is proper as a map into `W`: over a compact subset of `W`, the points of `K` are those of its
closure, since a point of `φ⁻¹(W)` adherent to `K` lies in `K`. -/
private theorem isProperMap_codRestrict_connectedComponentIn (hφ : IsProperMap φ) {x₀ : X}
    (hx₀ : x₀ ∈ φ ⁻¹' W)
    (hfW : ∀ k : connectedComponentIn (φ ⁻¹' W) x₀, (φ ∘ Subtype.val) k ∈ W) :
    IsProperMap (W.codRestrict (φ ∘ Subtype.val) hfW) := by
  set K := connectedComponentIn (φ ⁻¹' W) x₀
  have hKW : K ⊆ φ ⁻¹' W := connectedComponentIn_subset _ x₀
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(hφ.continuous.comp
    continuous_subtypeVal).codRestrict hfW, fun C hC ↦ ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have heq : Subtype.val '' (W.codRestrict (φ ∘ Subtype.val) hfW ⁻¹' C) =
      closure K ∩ φ ⁻¹' (Subtype.val '' C) := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨subset_closure k.property, ⟨_, hk, rfl⟩⟩
    · rintro ⟨hyK, c, hc, hcy⟩
      have hyW : y ∈ φ ⁻¹' W := by
        rw [mem_preimage, ← hcy]
        exact c.property
      -- `insert y K` lies between `K` and its closure, so it is preconnected.
      have hins : IsPreconnected (insert y K) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert y K)
          (insert_subset_iff.mpr ⟨hyK, subset_closure⟩)
      have hyK' : y ∈ K := hins.subset_connectedComponentIn
        (mem_insert_of_mem y (mem_connectedComponentIn hx₀))
        (insert_subset_iff.mpr ⟨hyW, hKW⟩) (mem_insert y K)
      refine ⟨⟨y, hyK'⟩, ?_, rfl⟩
      rw [mem_preimage, show W.codRestrict (φ ∘ Subtype.val) hfW ⟨y, hyK'⟩ = c from
        Subtype.ext hcy.symm]
      exact hc
  rw [heq]
  exact (hφ.isCompact_preimage (hC.image continuous_subtypeVal)).inter_left isClosed_closure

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
  have hfW : ∀ k : K, (φ ∘ Subtype.val) k ∈ W := fun k ↦ hKW k.property
  have hproper := isProperMap_codRestrict_connectedComponentIn hφ hx₀ hfW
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
