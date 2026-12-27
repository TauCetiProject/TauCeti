/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Neat.Collared
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Collar.Extension
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Cylindrical ends of neat embeddings

Let `f : S → W` be a neat embedding (`TauCeti.IsNeatEmbedding`) of manifolds modelled on the
half-spaces `𝓡∂ (k + 1)` and `𝓡∂ (n + 1)`, with restriction `∂f : ∂S → ∂W` to the boundaries. The
collar extensions `S⁺ = S ∪ (∂S × [0, 1))` and `W⁺ = W ∪ (∂W × [0, 1))`
(`TauCeti.CollarExtension`) attach a half-open cylinder to each boundary, and `f` extends to the
map `f̂ : S⁺ → W⁺` (`TauCeti.IsNeatEmbedding.collarExtensionMap`) which is `f` on `S` and
`∂f × id` on the cylinder: `f` extended by cylindrical ends. Since `f` meets `∂W` exactly in `∂S`,
the extension is a topological embedding, and its image is closed when the image of `f` is, for
instance when `S` is compact and `W` is Hausdorff (`TauCeti.IsNeatEmbedding.isClosed_range`).

Given smooth collars `c_S` of `S` and `c_W` of `W`, the collar extensions are manifolds without
boundary (`TauCeti.SmoothCollar.extensionChartedSpace`). If `f` is a collared neat embedding for
`c_S` and `c_W` (`TauCeti.IsCollaredNeatEmbedding`), that is `f (c_S (x, t)) = c_W (∂f x, t)` at
small depths `t`, then in the bicollars `c_S⁺ : ∂S × (-1, 1) → S⁺` and `c_W⁺ : ∂W × (-1, 1) → W⁺`
the extension reads `(x, t) ↦ (∂f x, t)` at every depth `t < ε`. So it is a smooth embedding
between manifolds without boundary
(`TauCeti.IsCollaredNeatEmbedding.isSmoothEmbedding_collarExtensionMap`). Through this extension,
constructions for submanifolds of manifolds without boundary, such as tubular neighbourhoods, can
be applied to collared neat submanifolds and then restricted to `W`.

## Main definitions

* `TauCeti.IsNeatEmbedding.collarExtensionMap`: the extension `f̂ : S⁺ → W⁺` of a neat embedding
  by `∂f × id` on the cylinders.

## Main results

* `TauCeti.IsNeatEmbedding.collarExtensionMap_inl`,
  `TauCeti.IsNeatEmbedding.collarExtensionMap_inr`: `f̂` is `f` on `S` and `∂f × id` on the
  cylinder.
* `TauCeti.IsNeatEmbedding.isEmbedding_collarExtensionMap`: `f̂` is a topological embedding.
* `TauCeti.IsNeatEmbedding.range_collarExtensionMap`,
  `TauCeti.IsNeatEmbedding.isClosed_range_collarExtensionMap_iff`: the image of `f̂` is the image of
  `f` together with the cylinder over the image of `∂f`, and it is closed exactly when the image of
  `f` is.
* `TauCeti.IsNeatEmbedding.inl_mem_range_collarExtensionMap_iff`,
  `TauCeti.IsNeatEmbedding.collarExtensionMap_mem_range_inl_iff`: the image of `f̂` meets `W` in the
  image of `f`, and `f̂` sends a point into `W` exactly when the point lies in `S`.
* `TauCeti.IsCollaredNeatEmbedding.exists_pos_collarExtensionMap_bicollar_eq`: in the bicollars,
  `f̂` is `∂f × id` near the seam.
* `TauCeti.IsCollaredNeatEmbedding.isSmoothEmbedding_collarExtensionMap`: for a collared neat
  embedding, `f̂` is a smooth embedding of the collar extensions.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §6 (collars and neat submanifolds).
-/

public section

noncomputable section

open CategoryTheory Limits Set Function Topology
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

attribute [local instance] halfOpenCylinderChartedSpace isManifold_boundary

variable {k n : ℕ} {S W : Type u}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

namespace IsNeatEmbedding

variable {f : S → W} (hf : IsNeatEmbedding k n f)

/-- The extension of a neat embedding by cylindrical ends, as a morphism out of the pushout. -/
private def collarExtensionHom :
    BoundaryPushout (halfOpenCylinderBoundaryHomeomorph (n := k)
      (Y := (𝓡∂ (k + 1)).boundary S)) ⟶
    BoundaryPushout (halfOpenCylinderBoundaryHomeomorph (n := n)
      (Y := (𝓡∂ (n + 1)).boundary W)) :=
  pushout.desc
    (TopCat.ofHom ⟨CollarExtension.inl ∘ f,
      CollarExtension.isClosedEmbedding_inl.continuous.comp hf.continuous⟩)
    (TopCat.ofHom ⟨CollarExtension.inr ∘ Prod.map (hf.mapsTo_boundary.restrict f _ _) id,
      CollarExtension.isClosedEmbedding_inr.continuous.comp
        ((hf.continuous.restrict hf.mapsTo_boundary).prodMap continuous_id)⟩)
    (by
      ext x
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        BoundaryPushout.seamInl_apply, BoundaryPushout.seamInr_apply]
      simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, Function.comp_apply,
        coe_halfOpenCylinderBoundaryHomeomorph_apply, Prod.map_apply, id_eq]
      exact CollarExtension.inl_boundary_eq_inr (hf.mapsTo_boundary.restrict f _ _ x))

/-- **The extension of a neat embedding by cylindrical ends.** For a neat embedding `f : S → W`,
the map `f̂ : S⁺ → W⁺` of collar extensions which is `f` on `S` and `(x, t) ↦ (∂f x, t)` on the
half-open cylinder `∂S × [0, 1)`. -/
def collarExtensionMap : CollarExtension k S → CollarExtension n W :=
  ⇑hf.collarExtensionHom

/-- The extension of a neat embedding by cylindrical ends is `f` on `S`. -/
@[simp]
theorem collarExtensionMap_inl (x : S) :
    hf.collarExtensionMap (CollarExtension.inl x) = CollarExtension.inl (f x) := by
  rw [collarExtensionMap, CollarExtension.inl_eq_pushout_inl, ← ConcreteCategory.comp_apply,
    collarExtensionHom, pushout.inl_desc]
  simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, Function.comp_apply]

/-- The extension of a neat embedding by cylindrical ends is `∂f × id` on the cylinder. -/
@[simp]
theorem collarExtensionMap_inr (p : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1) :
    hf.collarExtensionMap (CollarExtension.inr p) =
      CollarExtension.inr (hf.mapsTo_boundary.restrict f _ _ p.1, p.2) := by
  rw [collarExtensionMap, CollarExtension.inr_eq_pushout_inr, ← ConcreteCategory.comp_apply,
    collarExtensionHom, pushout.inr_desc]
  simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, Function.comp_apply, Prod.map_apply', id_eq]

/-- The extension of a neat embedding by cylindrical ends is continuous. -/
theorem continuous_collarExtensionMap : Continuous hf.collarExtensionMap :=
  hf.collarExtensionHom.hom.continuous

/-- In the collar extension of `W`, a point of `W` is a point of the cylinder over the image of
`∂f` exactly when it is `f` of a boundary point `x` of `S` and the cylinder point is `(∂f x, 0)`. -/
private theorem inl_eq_inr_restrict_iff {y : W} {p : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1} :
    CollarExtension.inl (n := n) y =
        CollarExtension.inr (hf.mapsTo_boundary.restrict f _ _ p.1, p.2) ↔
      f p.1 = y ∧ p.2 = normalIioOpensZero one_pos := by
  rw [CollarExtension.inl_eq_inr_iff]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨congrArg Subtype.val (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨hf.mapsTo_boundary p.1.property, Prod.ext rfl h⟩

/-- The extension of a neat embedding by cylindrical ends is injective. -/
theorem collarExtensionMap_injective : Injective hf.collarExtensionMap := by
  have hinl := CollarExtension.isClosedEmbedding_inl (n := n) (M := W)
  have hinr := CollarExtension.isClosedEmbedding_inr (n := n) (M := W)
  have hb : Injective (hf.mapsTo_boundary.restrict f _ _) :=
    (hf.isEmbedding.restrict hf.mapsTo_boundary).injective
  -- A point of `S` is never sent to a point of the cylinder off its zero slice.
  have hcross : ∀ x p, p.2 ≠ normalIioOpensZero one_pos →
      hf.collarExtensionMap (CollarExtension.inl x) ≠
        hf.collarExtensionMap (CollarExtension.inr p) := fun x p hp h ↦ by
    rw [collarExtensionMap_inl, collarExtensionMap_inr, hf.inl_eq_inr_restrict_iff] at h
    exact hp h.2
  intro z₁ z₂ h
  rcases CollarExtension.exists_inl_eq_or_inr_eq z₁ with ⟨x₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ <;>
    rcases CollarExtension.exists_inl_eq_or_inr_eq z₂ with ⟨x₂, rfl⟩ | ⟨p₂, hp₂, rfl⟩
  · rw [collarExtensionMap_inl, collarExtensionMap_inl] at h
    rw [hf.injective (hinl.injective h)]
  · exact (hcross x₁ p₂ hp₂ h).elim
  · exact (hcross x₂ p₁ hp₁ h.symm).elim
  · rw [collarExtensionMap_inr, collarExtensionMap_inr] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hinr.injective h)
    rw [Prod.ext (hb h₁) h₂]

/-- **The image of the extension by cylindrical ends** is the image of `f` together with the
cylinder over the image of `∂f`. -/
theorem range_collarExtensionMap :
    range hf.collarExtensionMap = CollarExtension.inl '' range f ∪
      CollarExtension.inr '' (range (hf.mapsTo_boundary.restrict f _ _) ×ˢ univ) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    rcases CollarExtension.exists_inl_eq_or_inr_eq z with ⟨x, rfl⟩ | ⟨p, -, rfl⟩
    · exact .inl ⟨f x, mem_range_self x, (hf.collarExtensionMap_inl x).symm⟩
    · exact .inr ⟨_, ⟨mem_range_self p.1, mem_univ _⟩, (hf.collarExtensionMap_inr p).symm⟩
  · rintro _ (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨⟨_, t⟩, ⟨⟨x, rfl⟩, -⟩, rfl⟩)
    · exact ⟨_, hf.collarExtensionMap_inl x⟩
    · exact ⟨_, hf.collarExtensionMap_inr (x, t)⟩

/-- A point of `W` lies in the image of the extension by cylindrical ends exactly when it lies in
the image of `f`. -/
theorem inl_mem_range_collarExtensionMap_iff {y : W} :
    CollarExtension.inl y ∈ range hf.collarExtensionMap ↔ y ∈ range f := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨_, (hf.collarExtensionMap_inl x).trans (congrArg _ hx)⟩⟩
  rintro ⟨z, hz⟩
  rcases CollarExtension.exists_inl_eq_or_inr_eq z with ⟨x, rfl⟩ | ⟨p, -, rfl⟩
  · rw [collarExtensionMap_inl] at hz
    exact ⟨x, CollarExtension.isClosedEmbedding_inl.injective hz⟩
  · rw [collarExtensionMap_inr, eq_comm, hf.inl_eq_inr_restrict_iff] at hz
    exact ⟨p.1, hz.1⟩

/-- The extension by cylindrical ends sends a point of the collar extension of `S` into `W` exactly
when the point lies in `S`. -/
theorem collarExtensionMap_mem_range_inl_iff {z : CollarExtension k S} :
    hf.collarExtensionMap z ∈ range (CollarExtension.inl (n := n) (M := W)) ↔
      z ∈ range (CollarExtension.inl (n := k) (M := S)) := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨f x, by rw [← hx, collarExtensionMap_inl]⟩⟩
  rintro ⟨y, hy⟩
  rcases CollarExtension.exists_inl_eq_or_inr_eq z with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩
  · exact mem_range_self x
  · rw [collarExtensionMap_inr, hf.inl_eq_inr_restrict_iff] at hy
    exact (hp hy.2).elim

/-- **The image of the extension by cylindrical ends is closed exactly when the image of `f` is.**
In particular it is closed when `S` is compact and `W` is Hausdorff
(`TauCeti.IsNeatEmbedding.isClosed_range`). -/
theorem isClosed_range_collarExtensionMap_iff :
    IsClosed (range hf.collarExtensionMap) ↔ IsClosed (range f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.preimage CollarExtension.isClosedEmbedding_inl.continuous
    rwa [show CollarExtension.inl ⁻¹' range hf.collarExtensionMap = range f from
      ext fun _ ↦ hf.inl_mem_range_collarExtensionMap_iff] at h'
  · -- The image of `∂f` is the part of the image of `f` in `∂W`, since `f ⁻¹' ∂W = ∂S`.
    have hb : range (hf.mapsTo_boundary.restrict f _ _) = Subtype.val ⁻¹' range f := by
      refine Subset.antisymm (fun _ ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩) ?_
      rintro y ⟨x, hx⟩
      have hxb : x ∈ (𝓡∂ (k + 1)).boundary S := hf.mem_boundary_iff.1 (hx ▸ y.property)
      exact ⟨⟨x, hxb⟩, Subtype.ext hx⟩
    rw [range_collarExtensionMap]
    refine (CollarExtension.isClosedEmbedding_inl.isClosedMap _ h).union
      (CollarExtension.isClosedEmbedding_inr.isClosedMap _ ?_)
    rw [hb]
    exact (h.preimage continuous_subtypeVal).prod isClosed_univ

/-- Every closed set of `S⁺` is the preimage under the extension by cylindrical ends of a closed set
of `W⁺`: the preimage of `C` is cut out by the closure of `f (C ∩ S)` in `W` together with the
closure of `(∂f × id) (C ∩ (∂S × [0, 1)))` in the cylinder. No other points of `S⁺` are sent there,
because `f` meets `∂W` exactly in `∂S`. -/
private theorem exists_isClosed_preimage_collarExtensionMap_eq {C : Set (CollarExtension k S)}
    (hC : IsClosed C) : ∃ T, IsClosed T ∧ hf.collarExtensionMap ⁻¹' T = C := by
  set g := Prod.map (hf.mapsTo_boundary.restrict f _ _) (id : normalIioOpens 1 → normalIioOpens 1)
  have hinl := CollarExtension.isClosedEmbedding_inl (n := n) (M := W)
  have hinr := CollarExtension.isClosedEmbedding_inr (n := n) (M := W)
  set C₁ := CollarExtension.inl ⁻¹' C
  set C₂ := CollarExtension.inr ⁻¹' C
  have hg_apply (p) : g p = (hf.mapsTo_boundary.restrict f _ _ p.1, p.2) := Prod.map_apply' _ _ p
  have hC₁ (x : S) : f x ∈ closure (f '' C₁) ↔ CollarExtension.inl x ∈ C := by
    rw [← mem_preimage, ← hf.isEmbedding.closure_eq_preimage_closure_image,
      (hC.preimage CollarExtension.isClosedEmbedding_inl.continuous).closure_eq, mem_preimage]
  have hg : IsEmbedding g := (hf.isEmbedding.restrict hf.mapsTo_boundary).prodMap IsEmbedding.id
  have hC₂ (p) : g p ∈ closure (g '' C₂) ↔ CollarExtension.inr p ∈ C := by
    rw [← mem_preimage, ← hg.closure_eq_preimage_closure_image,
      (hC.preimage CollarExtension.isClosedEmbedding_inr.continuous).closure_eq, mem_preimage]
  refine ⟨CollarExtension.inl '' closure (f '' C₁) ∪ CollarExtension.inr '' closure (g '' C₂),
    (hinl.isClosedMap _ isClosed_closure).union (hinr.isClosedMap _ isClosed_closure),
    ext fun z ↦ ?_⟩
  rw [mem_preimage]
  rcases CollarExtension.exists_inl_eq_or_inr_eq z with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [collarExtensionMap_inl, mem_union, hinl.injective.mem_set_image, hC₁]
    refine ⟨?_, .inl⟩
    rintro (h | ⟨q, hq, hqx⟩)
    · exact h
    · -- A point of `W` on the cylinder lies on its zero slice, over `∂f x` with `x ∈ ∂S`.
      obtain ⟨hxb, rfl⟩ := CollarExtension.inl_eq_inr_iff.1 hqx.symm
      have hx : x ∈ (𝓡∂ (k + 1)).boundary S := hf.mem_boundary_iff.1 hxb
      have hgx : g (⟨x, hx⟩, normalIioOpensZero one_pos) =
          (⟨f x, hxb⟩, normalIioOpensZero one_pos) :=
        (hg_apply _).trans <|
          Prod.ext (Subtype.ext (hf.mapsTo_boundary.val_restrict_apply ⟨x, hx⟩)) rfl
      rwa [← hgx, hC₂, ← CollarExtension.inl_boundary_eq_inr] at hq
  · rw [collarExtensionMap_inr, mem_union, hinr.injective.mem_set_image, ← hg_apply, hC₂]
    refine ⟨?_, .inr⟩
    rintro (⟨y, -, hy⟩ | h)
    · rw [hg_apply] at hy
      exact (hp (hf.inl_eq_inr_restrict_iff.1 hy).2).elim
    · exact h

/-- **The extension of a neat embedding by cylindrical ends is a topological embedding**: it is
injective, and every closed set of `S⁺` is the preimage of a closed set of `W⁺`. -/
theorem isEmbedding_collarExtensionMap : IsEmbedding hf.collarExtensionMap := by
  refine ⟨⟨TopologicalSpace.ext_isClosed fun C ↦ ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩⟩,
    hf.collarExtensionMap_injective⟩
  · exact isClosed_induced_iff.2 (hf.exists_isClosed_preimage_collarExtensionMap_eq hC)
  · obtain ⟨T, hT, rfl⟩ := isClosed_induced_iff.1 hC
    exact hT.preimage hf.continuous_collarExtensionMap

end IsNeatEmbedding

/-! ### Smoothness for collared neat embeddings -/

namespace IsCollaredNeatEmbedding

variable [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {cS : SmoothCollar k ∞ S} {cW : SmoothCollar n ∞ W} {f : S → W}
  (hf : IsCollaredNeatEmbedding cS cW f)

/-- **The extension by cylindrical ends in the bicollars.** For a collared neat embedding `f`,
there is `ε > 0` such that at every depth `t < ε`, the extension `f̂` reads `(x, t) ↦ (∂f x, t)` in
the bicollars `c_S⁺` and `c_W⁺` of the collar extensions. -/
theorem exists_pos_collarExtensionMap_bicollar_eq :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : (𝓡∂ (k + 1)).boundary S × BoundaryPushout.signedDepth, (p.2 : ℝ) < ε →
      hf.isNeatEmbedding.collarExtensionMap (cS.bicollar p) =
        cW.bicollar (hf.isNeatEmbedding.mapsTo_boundary.restrict f _ _ p.1, p.2) := by
  obtain ⟨ε, hε, h⟩ := hf.exists_pos_apply_collar_eq
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  rcases le_total 0 (p.2 : ℝ) with h0 | h0
  · rw [cS.bicollar_of_nonneg h0, IsNeatEmbedding.collarExtensionMap_inl, h,
      cW.bicollar_of_nonneg (p := (_, p.2)) h0]
    simpa only [BoundaryPushout.coe_depthPos, normalRay_coe_apply, max_eq_left h0] using hp
  · rw [cS.bicollar_of_nonpos h0, IsNeatEmbedding.collarExtensionMap_inr,
      cW.bicollar_of_nonpos (p := (_, p.2)) h0]

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- On the interior of `S`, the extension by cylindrical ends is `f` followed by the inclusion of
`W` into its collar extension. -/
private theorem collarExtensionMap_comp_inl_interior :
    hf.isNeatEmbedding.collarExtensionMap ∘
        ((𝓡∂ (k + 1)).interior S).domRestrict (CollarExtension.inl (n := k) (M := S)) =
      CollarExtension.inl ∘ f ∘ Subtype.val := by
  funext x
  exact hf.isNeatEmbedding.collarExtensionMap_inl x

/-- Near a point of nonpositive depth, the extension by cylindrical ends read in the bicollars is
`∂f × id`. -/
private theorem collarExtensionMap_comp_bicollar_eventuallyEq
    {p : (𝓡∂ (k + 1)).boundary S × BoundaryPushout.signedDepth} (hp : (p.2 : ℝ) ≤ 0) :
    hf.isNeatEmbedding.collarExtensionMap ∘ cS.bicollar =ᶠ[𝓝 p]
      cW.bicollar ∘ Prod.map (hf.isNeatEmbedding.mapsTo_boundary.restrict f _ _) id := by
  obtain ⟨ε, hε, h⟩ := hf.exists_pos_collarExtensionMap_bicollar_eq
  filter_upwards [(continuous_subtypeVal.comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds (hp.trans_lt hε))] with q hq
  exact h q hq

/-- **The extension of a collared neat embedding by cylindrical ends is smooth**, for the smooth
structures on the collar extensions given by the two collars. -/
theorem contMDiff_collarExtensionMap :
    letI := cS.extensionChartedSpace
    letI := cW.extensionChartedSpace
    ContMDiff (𝓡 (k + 1)) (𝓡 (n + 1)) ∞ hf.isNeatEmbedding.collarExtensionMap := by
  let := cS.extensionChartedSpace
  let := cW.extensionChartedSpace
  have := cS.isManifold_extension
  have := cW.isManifold_extension
  intro z
  rcases cS.exists_inl_interior_eq_or_bicollar_eq z with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
  · refine (cS.isLocalDiffeomorph_extension_inl_interior ⟨x, hx⟩ |>.contMDiffAt_comp_iff
      le_rfl).1 ?_
    rw [hf.collarExtensionMap_comp_inl_interior]
    exact ((cW.isSmoothEmbedding_extension_inl (by simp)).contMDiff.comp
      hf.isNeatEmbedding.contMDiff |>.comp
      (𝓡∂ (k + 1)).isLocalDiffeomorph_subtypeVal_interior.contMDiff) _
  · refine (cS.isLocalDiffeomorph_bicollar p |>.contMDiffAt_comp_iff le_rfl).1 ?_
    exact ((cW.isLocalDiffeomorph_bicollar.contMDiff.comp
      (hf.isNeatEmbedding.isSmoothEmbedding_restrict_boundary.contMDiff.prodMap
        contMDiff_id)) _).congr_of_eventuallyEq
      (hf.collarExtensionMap_comp_bicollar_eventuallyEq hp)

/-- **The extension of a collared neat embedding by cylindrical ends is an immersion**: near the
interior of `S` it is `f`, and near the seam it is `∂f × id` in the bicollars. -/
theorem isImmersion_collarExtensionMap :
    letI := cS.extensionChartedSpace
    letI := cW.extensionChartedSpace
    Manifold.IsImmersion (𝓡 (k + 1)) (𝓡 (n + 1)) ∞ hf.isNeatEmbedding.collarExtensionMap := by
  let := cS.extensionChartedSpace
  let := cW.extensionChartedSpace
  have := cS.isManifold_extension
  have := cW.isManifold_extension
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine hf.contMDiff_collarExtensionMap.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_
  rcases cS.exists_inl_interior_eq_or_bicollar_eq z with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
  · have hφ := cS.isLocalDiffeomorph_extension_inl_interior ⟨x, hx⟩
    refine ((IsDiffImmersionAt.comp_isLocalDiffeomorphAt_left_iff rfl hφ hn).2 ?_).mfderiv_injective
    rw [hf.collarExtensionMap_comp_inl_interior]
    exact ((cW.isSmoothEmbedding_extension_inl (by simp)).isImmersion.isDiffImmersionAt hn _).comp
      ((hf.isNeatEmbedding.isImmersion.isDiffImmersionAt hn x).comp
        ((𝓡∂ (k + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) _ |>.isDiffImmersionAt hn))
  · refine ((IsDiffImmersionAt.comp_isLocalDiffeomorphAt_left_iff rfl
      (cS.isLocalDiffeomorph_bicollar p) hn).2 ?_).mfderiv_injective
    refine (IsDiffImmersionAt.comp_isLocalDiffeomorphAt_right ?_
      (cW.isLocalDiffeomorph_bicollar _) hn).congr
      (hf.collarExtensionMap_comp_bicollar_eventuallyEq hp)
    exact (hf.isNeatEmbedding.isSmoothEmbedding_restrict_boundary.isImmersion.isDiffImmersionAt hn
      p.1).prodMap ((Diffeomorph.refl 𝓘(ℝ) BoundaryPushout.signedDepth ∞).isLocalDiffeomorph
        p.2 |>.isDiffImmersionAt hn)

/-- **The extension of a collared neat embedding by cylindrical ends is a smooth embedding.** For a
neat embedding `f : S → W` which is collared for collars `c_S` of `S` and `c_W` of `W`, the map
`f̂ : S⁺ → W⁺` which is `f` on `S` and `∂f × id` on the half-open cylinder is a smooth embedding of
the collar extensions, manifolds without boundary. Its image is closed when the image of `f` is
(`TauCeti.IsNeatEmbedding.isClosed_range_collarExtensionMap_iff`). -/
theorem isSmoothEmbedding_collarExtensionMap :
    letI := cS.extensionChartedSpace
    letI := cW.extensionChartedSpace
    Manifold.IsSmoothEmbedding (𝓡 (k + 1)) (𝓡 (n + 1)) ∞
      hf.isNeatEmbedding.collarExtensionMap := by
  let := cS.extensionChartedSpace
  let := cW.extensionChartedSpace
  exact ⟨hf.isImmersion_collarExtensionMap, hf.isNeatEmbedding.isEmbedding_collarExtensionMap⟩

end IsCollaredNeatEmbedding

end TauCeti
