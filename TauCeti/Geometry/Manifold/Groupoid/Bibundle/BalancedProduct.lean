/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle.BalancedProduct
public import TauCeti.Geometry.Manifold.FiberProduct.Submersion
public import TauCeti.Geometry.Manifold.Groupoid.Bibundle
public import TauCeti.Geometry.Manifold.Submersion.LocalSection
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Topology.CategoryTheory.Groupoid.Bibundle.BalancedProduct

/-!
# The balanced product of Lie groupoid actions is a smooth manifold

Let a Lie groupoid `Γ ⇉ M` (`TauCeti.IsLieGroupoid I J C`, with objects `C`) act smoothly on
`p : X → C` and on `q : Y → C`. Suppose that the action on `X` is principal over the surjective
submersion `a : X → B` (`TauCeti.IsPrincipalLieGroupoidAction J K IB p a`) and that `q` is a
submersion. This file gives the balanced product `X ×_C Y / Γ`
(`TauCeti.GroupoidAction.BalancedProduct p q`), the orbit space of the diagonal action
`g · (x, y) = (g · x, g · y)`, its smooth structure. This is the manifold underlying the composite
of two right principal bibundles. The manifolds `X`, `Y`, `B`, `M` and `Γ` are modelled on
finite-dimensional real vector spaces, by models without boundary.

**Slices.** Since `q` is a submersion, `X ×_C Y` is a manifold, and so is the *slice*
`U ×_{p ∘ σ, C, q} Y = {(u, y) | p (σ u) = q y}` of a smooth local section `σ : U → X` of `a`
(`TauCeti.LocalSection`). The slice map `(u, y) ↦ [σ u, y]` (`TauCeti.GroupoidAction.sliceMap`) is
an open embedding of the slice into the balanced product, with image the classes `[x, y]` with
`a x ∈ U`: the inverse sends `[x, y]` to `(a x, g · y)`, where `g` is the arrow carrying `x` to
`σ (a x)` (`TauCeti.GroupoidAction.IsPrincipal.sliceCoord`).

**The atlas.** The slices of all local sections cover the balanced product, and the transition from
the slice of `σ` to that of `τ` is `(u, y) ↦ (u, g · y)` for the arrow `g` carrying `σ u` to `τ u`,
which depends smoothly on `u` by the smoothness of the division map. So the slices are the pieces of
a smooth atlas (`TauCeti.IsPrincipalLieGroupoidAction.balancedProductChartedSpace`), and the
balanced product is a manifold of dimension `dim B + dim Y - dim M`. For this structure the slice
maps are local diffeomorphisms and the projection `X ×_C Y → X ×_C Y / Γ` is a surjective
submersion, so a map out of the balanced product is smooth exactly when its composite with the
projection is. The projection `[x, y] ↦ a x` to `B` is a submersion.

**Topology.** The projection is an open quotient map, and the balanced product is second countable
when `X` and `Y` are; neither needs `q` to be a submersion. These are the cases of smooth actions of
the results for continuous actions in
`TauCeti.Topology.CategoryTheory.Groupoid.Bibundle.BalancedProduct`. No separation hypothesis is
made on `X`, `Y` or `B`, as bibundles need not be Hausdorff: the unit bibundle of a Lie groupoid is
its arrow manifold. A manifold is locally Hausdorff (`ChartedSpace.exists_opens_mem_t2Space`), and
this applies to the balanced product. If `B` and `Y` are Hausdorff, then the orbit relation of the
diagonal action is closed and the balanced product is Hausdorff, even when the arrow manifold is
not.

## Main definitions

* `TauCeti.IsPrincipalLieGroupoidAction.balancedProductChartedSpace`: the atlas of the balanced
  product.

## Main results

* `TauCeti.IsPrincipalLieGroupoidAction.exists_chartAt_balancedProduct_eq`: the chosen charts are
  those of the slices of local sections.
* `TauCeti.IsPrincipalLieGroupoidAction.isManifold_balancedProduct`: the balanced product is a
  smooth manifold.
* `TauCeti.IsPrincipalLieGroupoidAction.isLocalDiffeomorph_sliceMap`: the slice maps are local
  diffeomorphisms.
* `TauCeti.IsPrincipalLieGroupoidAction.isSubmersion_balancedProductMk`,
  `TauCeti.IsPrincipalLieGroupoidAction.isOpenQuotientMap_balancedProductMk`: the projection to the
  balanced product is a submersion and an open quotient map.
* `TauCeti.IsPrincipalLieGroupoidAction.contMDiff_balancedProduct_iff`,
  `TauCeti.IsPrincipalLieGroupoidAction.contMDiff_balancedProductLift`: the universal property.
* `TauCeti.IsPrincipalLieGroupoidAction.isSubmersion_balancedProductBase`: the projection to `B` is
  a submersion.
* `TauCeti.IsPrincipalLieGroupoidAction.isClosed_setOf_balancedProductMk_eq`,
  `TauCeti.IsPrincipalLieGroupoidAction.t2Space_balancedProduct`: the Hausdorff case.

## References

* C. Blohmann, *Stacky Lie groups*, Int. Math. Res. Not. IMRN 2008, Section 2, Propositions 2.11
  and 2.12 (composition of right principal bibundles, in the Hausdorff convention).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4.
-/

public section

noncomputable section

open CategoryTheory Function Module Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

/-- **The slices of local sections cover the balanced product.** Let `a` be a `C^n` submersion from
a manifold `X` with boundaryless model. Then every point of the balanced product is in the image of
the slice of some `C^n` local section of `a`. -/
theorem _root_.Manifold.IsSubmersion.exists_sliceMap_eq {𝕜 E H F G C X B Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {K : ModelWithCorners 𝕜 E H} [K.Boundaryless]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G] {IB : ModelWithCorners 𝕜 F G}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace B] [ChartedSpace G B]
    {p : X → C} {q : Y → C} {a : X → B} [Category C] [IsGroupoid C] [GroupoidAction C p]
    [GroupoidAction C q] {n : ℕ∞ω} (ha : Manifold.IsSubmersion K IB n a)
    (b : GroupoidAction.BalancedProduct p q) :
    ∃ (σ : LocalSection K IB n a) (w : {w : σ.domain × Y // p (σ w.1) = q w.2}),
      GroupoidAction.sliceMap p q σ w = b := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  obtain ⟨σ, w, rfl⟩ := (ha.isSubmersionAt z.val.1).exists_mapPullback_localSection_eq z
  exact ⟨σ, w, GroupoidAction.sliceMap_apply p q σ w⟩

namespace IsPrincipalLieGroupoidAction

open GroupoidAction

variable {EX HX EB HB C X B Y E' H' : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace B] [ChartedSpace HB B]
  {p : X → C} {q : Y → C} {a : X → B}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  [FiniteDimensional ℝ EX] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [Category C] [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold K ∞ X] [IsManifold IB ∞ B] [GroupoidAction C p]

variable {E H EY HY : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
  {L : ModelWithCorners ℝ EY HY} [L.Boundaryless]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold L ∞ Y]
  (hP : IsPrincipalLieGroupoidAction J K IB p a)

/-! ### The topology of the balanced product -/

section Topology

variable [GroupoidAction C q] [IsLieGroupoidAction I J L q]

include hP I L

/-- **The slice maps are open embeddings.** The slice of a `C^n` local section `σ : U → X`, for any
`n`, is identified with the open set of classes `[x, y]` with `a x ∈ U`. -/
theorem isOpenEmbedding_sliceMap {n : ℕ∞ω} (σ : LocalSection K IB n a) :
    IsOpenEmbedding (sliceMap p q σ) :=
  hP.isPrincipal.isOpenEmbedding_sliceMap hP.isOpenQuotientMap.continuous hP.continuous_div
    (IsLieGroupoidAction.continuous_act I J (K := L) q) σ.contMDiff.continuous
    (by rw [σ.comp_coe]; exact σ.domain.isOpenEmbedding')

/-- **The projection to the balanced product is an open quotient map.** -/
theorem isOpenQuotientMap_balancedProductMk : IsOpenQuotientMap (BalancedProduct.mk p q) :=
  hP.isPrincipal.isOpenQuotientMap_balancedProductMk hP.isOpenQuotientMap.continuous
    hP.continuous_div (IsLieGroupoidAction.continuous_act I J (K := L) q)
    hP.isOpenQuotientMap.isOpenMap

/-- The balanced product is second countable when both factors are. -/
theorem secondCountableTopology_balancedProduct [SecondCountableTopology X]
    [SecondCountableTopology Y] : SecondCountableTopology (BalancedProduct p q) :=
  hP.isPrincipal.secondCountableTopology_balancedProduct hP.isOpenQuotientMap.continuous
    hP.continuous_div (IsLieGroupoidAction.continuous_act I J (K := L) q)
    hP.isOpenQuotientMap.isOpenMap

/-- **The orbit relation of the diagonal action is closed** when the base `B` and the second factor
`Y` are Hausdorff. No separation of the arrow manifold is needed. -/
theorem isClosed_setOf_balancedProductMk_eq [T2Space B] [T2Space Y] :
    IsClosed {z : {z : X × Y // p z.1 = q z.2} × {z : X × Y // p z.1 = q z.2} |
      BalancedProduct.mk p q z.1 = BalancedProduct.mk p q z.2} :=
  hP.isPrincipal.isClosed_setOf_balancedProductMk_eq hP.isOpenQuotientMap.continuous
    hP.continuous_div (IsLieGroupoidAction.continuous_act I J (K := L) q)
    (T2Space.isSeparatedMap q)

/-- **The balanced product is Hausdorff** when the base `B` and the second factor `Y` are, even if
the arrow manifold is only locally Hausdorff. -/
theorem t2Space_balancedProduct [T2Space B] [T2Space Y] : T2Space (BalancedProduct p q) :=
  hP.isPrincipal.t2Space_balancedProduct hP.isOpenQuotientMap.continuous hP.continuous_div
    (IsLieGroupoidAction.continuous_act I J (K := L) q) (T2Space.isSeparatedMap q)
    hP.isOpenQuotientMap.isOpenMap

end Topology

/-! ### The slices as manifolds -/

section Smooth

variable (hq : Manifold.IsSubmersion L I ∞ q)

/-- The smooth atlas on the fibre product `X ×_C Y`, the pullback of the submersion `q` along the
anchor `p` of a principal action. -/
@[instance_reducible]
def fiberProductChartedSpace : ChartedSpace (Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ)
    {z : X × Y // p z.1 = q z.2} :=
  hq.pullbackChartedSpace (by simp) hP.contMDiff_anchor

/-- The atlas on the fibre product is that of the pullback of the submersion `q` along `p`. -/
theorem fiberProductChartedSpace_eq :
    hP.fiberProductChartedSpace hq = hq.pullbackChartedSpace (by simp) hP.contMDiff_anchor :=
  (rfl)

include hP in
/-- The anchor `u ↦ p (σ u)` along a local section `σ` of `a` is smooth. -/
theorem contMDiff_anchor_localSection (σ : LocalSection K IB ∞ a) :
    ContMDiff IB I ∞ fun u ↦ p (σ u) :=
  hP.contMDiff_anchor.comp σ.contMDiff

/-- The smooth atlas on the slice `{(u, y) | p (σ u) = q y}` of a local section `σ` of `a`, the
pullback of the submersion `q` along `p ∘ σ`. -/
@[instance_reducible]
def sliceChartedSpace (σ : LocalSection K IB ∞ a) :
    ChartedSpace (Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ)
      {w : σ.domain × Y // p (σ w.1) = q w.2} :=
  hq.pullbackChartedSpace (by simp) (hP.contMDiff_anchor_localSection σ)

/-- The atlas on a slice is that of the pullback of the submersion `q` along `p ∘ σ`. -/
theorem sliceChartedSpace_eq (σ : LocalSection K IB ∞ a) :
    hP.sliceChartedSpace hq σ =
      hq.pullbackChartedSpace (by simp) (hP.contMDiff_anchor_localSection σ) :=
  (rfl)

/-- The slice of a local section is a smooth manifold of dimension `dim B + dim Y - dim M`. -/
theorem isManifold_slice (σ : LocalSection K IB ∞ a) :
    letI := hP.sliceChartedSpace hq σ
    IsManifold 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞
      {w : σ.domain × Y // p (σ w.1) = q w.2} :=
  hq.isManifold_pullback (by simp) (hP.contMDiff_anchor_localSection σ)

/-- The inclusion of the slice of a local section into the fibre product is smooth. -/
theorem contMDiff_sliceInclusion (σ : LocalSection K IB ∞ a) :
    letI := hP.fiberProductChartedSpace hq
    letI := hP.sliceChartedSpace hq σ
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) ∞
        (sliceInclusion p q σ) := by
  let := hP.sliceChartedSpace hq σ
  have h := (hq.isSmoothEmbedding_coe_pullback (by simp)
    (hP.contMDiff_anchor_localSection σ)).contMDiff
  refine (hq.contMDiff_pullback_iff (f := p) (by simp) hP.contMDiff_anchor le_rfl).2 ?_
  simp only [coe_sliceInclusion]
  exact ⟨σ.contMDiff.comp h.fst, h.snd⟩

variable [GroupoidAction C q] [IsLieGroupoidAction I J L q]

/-- **The coordinates in a slice are smooth**: for a `C^n` family `g` of points of the fibre
product, `n ≤ ∞`, whose images under `a` are the points `s w` of the domain of `σ`, the coordinates
of `g w` in the slice of `σ` are `C^n` functions of `w`. -/
theorem contMDiff_sliceCoord_comp {n : ℕ∞ω} (hn : n ≤ ∞) (σ : LocalSection K IB ∞ a)
    {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] [TopologicalSpace HW]
    {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
    {g : W → {z : X × Y // p z.1 = q z.2}} {s : W → σ.domain}
    (hg : letI := hP.fiberProductChartedSpace hq
      ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) n g)
    (h : ∀ w, a (g w).val.1 = a (σ (s w))) :
    letI := hP.sliceChartedSpace hq σ
    ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) n
      fun w ↦ hP.isPrincipal.sliceCoord σ (g w) (s w) (h w) := by
  obtain ⟨h₁, h₂⟩ := (hq.contMDiff_pullback_iff (f := p) (by simp) hP.contMDiff_anchor hn).1 hg
  have hs : ContMDiff IW IB n s := (ContMDiff.subtypeVal_comp_iff _ _).1 <|
    ((hP.isSubmersion.contMDiff.of_le hn).comp h₁).congr fun w ↦
      ((h w).trans (σ.map_apply (s w))).symm
  refine (hq.contMDiff_pullback_iff (by simp) (hP.contMDiff_anchor_localSection σ) hn).2 ?_
  simp only [IsPrincipal.coe_sliceCoord]
  exact ⟨hs,
    (hP.contMDiff_div_comp hn h₁ ((σ.contMDiff.of_le hn).comp hs) h).groupoidAct I J hn h₂ _⟩

/-- A smooth family `g` of points of the fibre product factors through the slice of a local section
`σ`, up to the diagonal action, on the open set where the image under `a` lies in the domain of `σ`:
the class of `g w` is parametrised by a smooth family `T w` of points of the slice. -/
private theorem exists_contMDiff_sliceMap_eq (σ : LocalSection K IB ∞ a)
    {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] [TopologicalSpace HW]
    {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
    {g : W → {z : X × Y // p z.1 = q z.2}}
    (hg : letI := hP.fiberProductChartedSpace hq
      ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ g) :
    letI := hP.sliceChartedSpace hq σ
    ∃ (O : Opens W) (T : O → {w : σ.domain × Y // p (σ w.1) = q w.2}),
      (∀ w, a (g w).val.1 ∈ σ.domain → w ∈ O) ∧
      ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ T ∧
      ∀ w, sliceMap p q σ (T w) = BalancedProduct.mk p q (g w) := by
  let := hP.fiberProductChartedSpace hq
  let O : Opens W := ⟨{w | a (g w).val.1 ∈ σ.domain}, σ.domain.isOpen.preimage
    (hP.isSubmersion.contMDiff.continuous.comp
      (continuous_fst.comp (continuous_subtypeVal.comp hg.continuous)))⟩
  exact ⟨O, _, fun _ hw ↦ hw,
    hP.contMDiff_sliceCoord_comp hq le_rfl σ (hg.comp contMDiff_subtypeVal)
      (s := fun w : O ↦ ⟨_, w.property⟩) fun w ↦ (σ.map_apply ⟨_, w.property⟩).symm,
    fun w ↦ (sliceMap_apply p q σ _).trans (hP.isPrincipal.mk_sliceInclusion_sliceCoord σ _ _ _)⟩

/-- **The slices are glued along smooth maps.** Near a point in the overlap of the slices of `σ` and
`τ`, the transition `(u, y) ↦ (u, g · y)`, for the arrow `g` carrying `σ u` to `τ u`, is smooth. -/
private theorem exists_contMDiffAt_slice_transition (σ τ : LocalSection K IB ∞ a)
    (w : {w : σ.domain × Y // p (σ w.1) = q w.2}) (v : {w : τ.domain × Y // p (τ w.1) = q w.2})
    (hwv : sliceMap p q σ w = sliceMap p q τ v) :
    letI := hP.sliceChartedSpace hq σ
    letI := hP.sliceChartedSpace hq τ
    ∃ T : {w : σ.domain × Y // p (σ w.1) = q w.2} → {w : τ.domain × Y // p (τ w.1) = q w.2},
      ContMDiffAt 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ T w ∧
      sliceMap p q τ ∘ T =ᶠ[𝓝 w] sliceMap p q σ := by
  let := hP.sliceChartedSpace hq σ
  let := hP.sliceChartedSpace hq τ
  obtain ⟨O, T, hO, hT, hTg⟩ :=
    hP.exists_contMDiff_sliceMap_eq hq τ (hP.contMDiff_sliceInclusion hq σ)
  obtain ⟨hv, -⟩ :=
    (hP.isPrincipal.sliceMap_eq_mk_iff τ).1 (hwv.symm.trans (sliceMap_apply p q σ w))
  have hw : w ∈ O := hO w (by rw [hv, τ.map_apply]; exact v.val.1.property)
  exact exists_contMDiffAt_transition_of_comp_eventuallyEq
    (isLocalDiffeomorph_subtype_val (U := O) ⟨w, hw⟩) (hT ⟨w, hw⟩)
    (.of_forall fun w ↦ (sliceMap_apply p q σ w.val).trans (hTg w).symm)

/-! ### The balanced product as a manifold -/

/-- **The atlas of the balanced product** `X ×_C Y / Γ` of an action principal over `a : X → B` and
an action along a submersion `q : Y → C`: its charts are those of the slices
`{(u, y) | p (σ u) = q y}` of the smooth local sections `σ` of `a`, embedded by
`(u, y) ↦ [σ u, y]`. It is not a global instance. -/
@[instance_reducible]
def balancedProductChartedSpace :
    ChartedSpace (Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) (BalancedProduct p q) :=
  letI := fun σ : LocalSection K IB ∞ a ↦ hP.sliceChartedSpace hq σ
  chartedSpaceOfIsOpenEmbedding (hP.isOpenEmbedding_sliceMap (I := I) (L := L))
    hP.isSubmersion.exists_sliceMap_eq

/-- **The charts of the balanced product.** The chosen chart at a point `b` comes from the slice of
a smooth local section `σ` of `a` and a point `w` of this slice with `sliceMap p q σ w = b`: it is
the inverse of the slice map of `σ` followed by the chart of the slice at `w`. -/
theorem exists_chartAt_balancedProduct_eq (b : BalancedProduct p q) :
    ∃ (σ : LocalSection K IB ∞ a) (w : {w : σ.domain × Y // p (σ w.1) = q w.2}),
      sliceMap p q σ w = b ∧
        haveI : Nonempty {w : σ.domain × Y // p (σ w.1) = q w.2} := ⟨w⟩
        letI := hP.sliceChartedSpace hq σ
        letI := hP.balancedProductChartedSpace hq
        chartAt (Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) b =
          ((hP.isOpenEmbedding_sliceMap (I := I) (L := L) σ).toOpenPartialHomeomorph _).symm.trans
            (chartAt (Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) w) :=
  letI := fun σ : LocalSection K IB ∞ a ↦ hP.sliceChartedSpace hq σ
  exists_chartAt_chartedSpaceOfIsOpenEmbedding_eq (hP.isOpenEmbedding_sliceMap (I := I) (L := L))
    hP.isSubmersion.exists_sliceMap_eq b

/-- **The balanced product is a smooth manifold**, of dimension `dim B + dim Y - dim M`. -/
theorem isManifold_balancedProduct :
    letI := hP.balancedProductChartedSpace hq
    IsManifold 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞
      (BalancedProduct p q) := by
  let := fun σ : LocalSection K IB ∞ a ↦ hP.sliceChartedSpace hq σ
  have := fun σ : LocalSection K IB ∞ a ↦ hP.isManifold_slice hq σ
  exact isManifold_chartedSpaceOfIsOpenEmbedding _ _ (hP.exists_contMDiffAt_slice_transition hq)

/-- **The slice maps are local diffeomorphisms** onto open subsets of the balanced product. -/
theorem isLocalDiffeomorph_sliceMap (σ : LocalSection K IB ∞ a) :
    letI := hP.balancedProductChartedSpace hq
    letI := hP.sliceChartedSpace hq σ
    IsLocalDiffeomorph 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ (sliceMap p q σ) := by
  let := fun σ : LocalSection K IB ∞ a ↦ hP.sliceChartedSpace hq σ
  have := fun σ : LocalSection K IB ∞ a ↦ hP.isManifold_slice hq σ
  exact isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _
    (hP.exists_contMDiffAt_slice_transition hq) σ

/-- The projection from the fibre product to the balanced product is smooth: over the domain of a
local section it is the coordinate map of the slice followed by the slice map. -/
theorem contMDiff_balancedProductMk :
    letI := hP.fiberProductChartedSpace hq
    letI := hP.balancedProductChartedSpace hq
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ (BalancedProduct.mk p q) := by
  let := hP.fiberProductChartedSpace hq
  let := hP.balancedProductChartedSpace hq
  intro z
  obtain ⟨σ, u, hu⟩ := hP.isSubmersion.exists_localSection_apply_eq z.val.1
  let := hP.sliceChartedSpace hq σ
  obtain ⟨O, T, hO, hT, hTg⟩ := hP.exists_contMDiff_sliceMap_eq hq σ contMDiff_id
  have hz : z ∈ O := hO z (by rw [id_eq, ← hu, σ.map_apply]; exact u.property)
  exact (contMDiffAt_subtype_iff (U := O) (x := ⟨z, hz⟩)).1 <|
    ((hP.isLocalDiffeomorph_sliceMap hq σ).contMDiff.comp hT).congr (fun w ↦ (hTg w).symm) _

/-- **The projection from the fibre product to the balanced product is a submersion.** -/
theorem isSubmersion_balancedProductMk :
    letI := hP.fiberProductChartedSpace hq
    letI := hP.balancedProductChartedSpace hq
    Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ (BalancedProduct.mk p q) := by
  let := hP.fiberProductChartedSpace hq
  have := hq.isManifold_pullback (by simp) hP.contMDiff_anchor
  let := hP.balancedProductChartedSpace hq
  have := hP.isManifold_balancedProduct hq
  have hmk := hP.contMDiff_balancedProductMk hq
  refine (hmk.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun z ↦ ?_).isSubmersion
  obtain ⟨σ, w, rfl⟩ :=
    (hP.isSubmersion.isSubmersionAt z.val.1).exists_mapPullback_localSection_eq z
  let := hP.sliceChartedSpace hq σ
  -- The slice map is the inclusion of the slice followed by the projection.
  have h := (hP.isLocalDiffeomorph_sliceMap hq σ w).isRegularPoint (by simp)
  rw [show sliceMap p q σ = BalancedProduct.mk p q ∘ sliceInclusion p q σ from
    funext (sliceMap_apply p q σ)] at h
  exact isRegularPoint_iff.1 <| h.of_comp (hmk.mdifferentiableAt (by simp))
    ((hP.contMDiff_sliceInclusion hq σ).mdifferentiableAt (by simp))

/-! ### The universal property -/

section UniversalProperty

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞ω}

/-- **Smooth maps out of the balanced product.** A map out of the balanced product is `C^n`, for
`n ≤ ∞`, exactly when its composite with the projection from the fibre product is. -/
theorem contMDiff_balancedProduct_iff (hn : n ≤ ∞) {f : BalancedProduct p q → N} :
    letI := hP.fiberProductChartedSpace hq
    letI := hP.balancedProductChartedSpace hq
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) IN n f ↔
      ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) IN n
        (f ∘ BalancedProduct.mk p q) := by
  let := hP.fiberProductChartedSpace hq
  let := hP.balancedProductChartedSpace hq
  exact ((hP.isSubmersion_balancedProductMk hq).contMDiff_comp_iff Quotient.mk_surjective hn).symm

/-- **Invariant smooth maps descend to the balanced product.** The map induced by a `C^n` map on the
fibre product that is invariant under the diagonal action is `C^n`, for `n ≤ ∞`. -/
theorem contMDiff_balancedProductLift (hn : n ≤ ∞) {F : {z : X × Y // p z.1 = q z.2} → N}
    (hF : letI := hP.fiberProductChartedSpace hq
      ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) IN n F)
    (hinv : ∀ (g : Quiver.Total C) (z : {z : X × Y // p z.1 = q z.2})
      (h : g.left = fiberProductAnchor p q z), F (act g z h) = F z) :
    letI := hP.balancedProductChartedSpace hq
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) IN n
      (BalancedProduct.lift F hinv) :=
  letI := hP.fiberProductChartedSpace hq
  (hP.contMDiff_balancedProduct_iff hq hn).2 (hF.congr (BalancedProduct.lift_mk F hinv))

end UniversalProperty

/-- **The projection `[x, y] ↦ a x` of the balanced product to `B` is a submersion.** -/
theorem isSubmersion_balancedProductBase :
    letI := hP.balancedProductChartedSpace hq
    Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) IB ∞
      (BalancedProduct.base q hP.isPrincipal.apply_act) := by
  let := hP.fiberProductChartedSpace hq
  have := hq.isManifold_pullback (by simp) hP.contMDiff_anchor
  let := hP.balancedProductChartedSpace hq
  have := hP.isManifold_balancedProduct hq
  -- Its composite with the projection is `(x, y) ↦ a x`, a composite of submersions.
  have h : Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) IB ∞
      (BalancedProduct.base q hP.isPrincipal.apply_act ∘ BalancedProduct.mk p q) := by
    rw [show BalancedProduct.base q hP.isPrincipal.apply_act ∘ BalancedProduct.mk p q =
      a ∘ fun z ↦ z.val.1 from funext (BalancedProduct.base_mk hP.isPrincipal.apply_act)]
    exact hP.isSubmersion.comp (hq.isSubmersion_fst_pullback (by simp) hP.contMDiff_anchor)
      (by simp)
  exact h.of_comp (hP.contMDiff_balancedProductMk hq) Quotient.mk_surjective
    ((hP.contMDiff_balancedProduct_iff hq le_rfl).2 h.contMDiff) (by simp)

end Smooth

end IsPrincipalLieGroupoidAction

end TauCeti
