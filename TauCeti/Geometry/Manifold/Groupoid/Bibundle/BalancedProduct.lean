/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle.BalancedProduct
public import TauCeti.Geometry.Manifold.FiberProduct.Pullback
public import TauCeti.Geometry.Manifold.Groupoid.Bibundle
public import TauCeti.Geometry.Manifold.Submersion.LocalSection
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The balanced product of Lie groupoid actions is a smooth manifold

Let a Lie groupoid `Γ ⇉ M` (`TauCeti.IsLieGroupoid I J C`, with objects `C`) act smoothly on
`p : X → C` and on `q : Y → C`. Suppose that the action on `X` is principal over the surjective
submersion `a : X → B` (`TauCeti.IsPrincipalLieGroupoidAction J K IB p a`) and that `q` is a
submersion. This file gives the balanced product `X ×_C Y / Γ`
(`TauCeti.GroupoidAction.BalancedProduct p q`), the orbit space of the diagonal action
`g · (x, y) = (g · x, g · y)`, its smooth structure. This is the manifold underlying the composite
of two right principal bibundles.

**Slices.** Since `q` is a submersion, `X ×_C Y` is a manifold, and so is the *slice*
`U ×_{p ∘ σ, C, q} Y = {(u, y) | p (σ u) = q y}` of a smooth local section `σ : U → X` of `a`
(`TauCeti.LocalSection`). The map `(u, y) ↦ [σ u, y]`
(`TauCeti.IsPrincipalLieGroupoidAction.sliceMap`) is an open embedding of the slice into the
balanced product, with image the classes `[x, y]` with `a x ∈ U`: the inverse sends `[x, y]` to
`(a x, g · y)`, where `g` is the arrow carrying `x` to `σ (a x)`.

**The atlas.** The slices of all local sections cover the balanced product, and the transition from
the slice of `σ` to that of `τ` is `(u, y) ↦ (u, g · y)` for the arrow `g` carrying `σ u` to `τ u`,
which depends smoothly on `u` by the smoothness of the division map. So the slices are the pieces of
a smooth atlas (`TauCeti.IsPrincipalLieGroupoidAction.balancedProductChartedSpace`), and the
balanced product is a manifold of dimension `dim B + dim Y - dim M`. For this structure the slice
maps are local diffeomorphisms and the projection `X ×_C Y → X ×_C Y / Γ` is a surjective
submersion, so a map out of the balanced product is smooth exactly when its composite with the
projection is. The projection `[x, y] ↦ a x` to `B` is a submersion.

**Topology.** The projection is an open quotient map, and the balanced product is second countable
when `X` and `Y` are; neither needs `q` to be a submersion. No separation hypothesis is made on `X`,
`Y` or `B`, as bibundles need not be Hausdorff: the unit bibundle of a Lie groupoid is its arrow
manifold. A manifold is locally Hausdorff (`TauCeti.ChartedSpace.exists_opens_mem_t2Space`), and
this applies to the balanced product. If `B` and `Y` are Hausdorff, then the orbit relation of the
diagonal action is closed and the balanced product is Hausdorff, even when the arrow manifold is
not.

## Main definitions

* `TauCeti.IsPrincipalLieGroupoidAction.sliceMap`: the parametrisation `(u, y) ↦ [σ u, y]` of the
  balanced product by the slice of a local section.
* `TauCeti.IsPrincipalLieGroupoidAction.balancedProductChartedSpace`: the atlas of the balanced
  product.

## Main results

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

namespace IsPrincipalLieGroupoidAction

open GroupoidAction

variable {EX HX EB HB C X B Y : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace B] [ChartedSpace HB B]
  {p : X → C} {a : X → B}

/-! ### Slices -/

section SliceMap

variable (q : Y → C) (σ : LocalSection K IB ∞ a)

/-- The inclusion `(u, y) ↦ (σ u, y)` of the slice of a local section `σ` of `a` into the fibre
product `X ×_C Y`. -/
def sliceInclusion (w : {w : σ.domain × Y // p (σ w.1) = q w.2}) :
    {z : X × Y // p z.1 = q z.2} :=
  ⟨(σ w.val.1, w.val.2), w.property⟩

@[simp]
theorem coe_sliceInclusion (w : {w : σ.domain × Y // p (σ w.1) = q w.2}) :
    (sliceInclusion q σ w).val = (σ w.val.1, w.val.2) :=
  (rfl)

variable [Category C] [IsGroupoid C] [GroupoidAction C p] [GroupoidAction C q]

/-- The **slice map** `(u, y) ↦ [σ u, y]` of a local section `σ` of `a`, from the fibre product
`{(u, y) | p (σ u) = q y}` to the balanced product. -/
def sliceMap (w : {w : σ.domain × Y // p (σ w.1) = q w.2}) : BalancedProduct p q :=
  BalancedProduct.mk p q (sliceInclusion q σ w)

/-- The slice map sends `(u, y)` to the class of `(σ u, y)`. -/
theorem sliceMap_apply (w : {w : σ.domain × Y // p (σ w.1) = q w.2}) :
    sliceMap q σ w = BalancedProduct.mk p q (sliceInclusion q σ w) :=
  (rfl)

end SliceMap

variable {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  [FiniteDimensional ℝ EX] [K.Boundaryless] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [Category C] [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold K ∞ X] [IsManifold IB ∞ B] [GroupoidAction C p]
  {q : Y → C}

section SliceCoord

variable [IsGroupoid C] [GroupoidAction C q] (σ : LocalSection K IB ∞ a)
  (hP : IsPrincipalLieGroupoidAction J K IB p a)

/-- The coordinates `(a x, g · y)` in the slice of `σ` of a point `(x, y)` of the fibre product with
`a x` in the domain of `σ`, where `g` is the arrow carrying `x` to `σ (a x)`. -/
def sliceCoord (z : {z : X × Y // p z.1 = q z.2}) (hz : a z.val.1 ∈ σ.domain) :
    {w : σ.domain × Y // p (σ w.1) = q w.2} :=
  ⟨(⟨a z.val.1, hz⟩, act (hP.isPrincipal.div (σ.map_apply ⟨a z.val.1, hz⟩).symm) z.val.2
      ((hP.isPrincipal.div_left _).trans z.property)),
    (hP.isPrincipal.div_right _).symm.trans (p_act _ _ _).symm⟩

/-- **The slice map in coordinates**: a point `w` of the slice of `σ` parametrises the class of
`z = (x, y)` exactly when `a x` is in the domain of `σ` and `w` is the coordinate of `z`. -/
theorem sliceMap_eq_mk_iff {w : {w : σ.domain × Y // p (σ w.1) = q w.2}}
    {z : {z : X × Y // p z.1 = q z.2}} :
    sliceMap q σ w = BalancedProduct.mk p q z ↔
      ∃ hz : a z.val.1 ∈ σ.domain, hP.sliceCoord σ z hz = w := by
  rw [sliceMap_apply, eq_comm, BalancedProduct.mk_eq_mk_iff_of_isPrincipal hP.isPrincipal]
  constructor
  · rintro ⟨h, h₂⟩
    obtain ⟨⟨u, y⟩, hw⟩ := w
    have hu : a z.val.1 = u := h.trans (σ.map_apply u)
    have hz : a z.val.1 ∈ σ.domain := hu ▸ u.property
    obtain rfl : u = ⟨a z.val.1, hz⟩ := Subtype.ext hu.symm
    exact ⟨hz, Subtype.ext (Prod.ext rfl h₂)⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨(σ.map_apply ⟨a z.val.1, hz⟩).symm, rfl⟩

/-- The coordinate of a point in a slice parametrises its class. -/
@[simp]
theorem sliceMap_sliceCoord (z : {z : X × Y // p z.1 = q z.2}) (hz : a z.val.1 ∈ σ.domain) :
    sliceMap q σ (hP.sliceCoord σ z hz) = BalancedProduct.mk p q z :=
  (hP.sliceMap_eq_mk_iff σ).2 ⟨hz, rfl⟩

include hP in
/-- The slice map of a local section is injective. -/
theorem sliceMap_injective : Injective (sliceMap (p := p) q σ) := fun w w' h ↦ by
  obtain ⟨_, hw⟩ := (hP.sliceMap_eq_mk_iff σ).1 (h.trans (sliceMap_apply q σ w'))
  obtain ⟨_, hw'⟩ := (hP.sliceMap_eq_mk_iff σ).1 (sliceMap_apply q σ w')
  exact hw.symm.trans hw'

omit [IsGroupoid C] [GroupoidAction C q] in
include hP in
/-- Every point of the fibre product lies in the slice of some local section. -/
theorem exists_sliceInclusion_eq (z : {z : X × Y // p z.1 = q z.2}) :
    ∃ (σ : LocalSection K IB ∞ a) (w : {w : σ.domain × Y // p (σ w.1) = q w.2}),
      sliceInclusion q σ w = z := by
  obtain ⟨σ, u, hu⟩ := hP.isSubmersion.exists_localSection_apply_eq z.val.1
  exact ⟨σ, ⟨(u, z.val.2), (congrArg p hu).trans z.property⟩, Subtype.ext (Prod.ext hu rfl)⟩

include hP in
/-- The slices of the local sections cover the balanced product. -/
theorem exists_sliceMap_eq (b : BalancedProduct p q) :
    ∃ (σ : LocalSection K IB ∞ a) (w : {w : σ.domain × Y // p (σ w.1) = q w.2}),
      sliceMap q σ w = b := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  obtain ⟨σ, w, rfl⟩ := hP.exists_sliceInclusion_eq z
  exact ⟨σ, w, sliceMap_apply q σ w⟩

end SliceCoord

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

variable (q) in
/-- The open set of the points `(x, y)` of the fibre product with `a x` in the domain of `σ`. -/
private def preimageDomain (σ : LocalSection K IB ∞ a) : Opens {z : X × Y // p z.1 = q z.2} :=
  ⟨{z | a z.val.1 ∈ σ.domain}, σ.domain.isOpen.preimage
    (hP.isSubmersion.contMDiff.continuous.comp (continuous_fst.comp continuous_subtypeVal))⟩

variable [GroupoidAction C q] [IsLieGroupoidAction I J L q]

include hP I L in
/-- **The slice maps are open embeddings.** The slice of a local section `σ : U → X` is identified
with the open set of classes `[x, y]` with `a x ∈ U`. -/
theorem isOpenEmbedding_sliceMap (σ : LocalSection K IB ∞ a) :
    IsOpenEmbedding (sliceMap (p := p) q σ) := by
  have hσ := σ.contMDiff.continuous
  have ha := hP.isSubmersion.contMDiff.continuous
  refine .of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp (f := sliceInclusion q σ)
      (Continuous.subtype_mk (by fun_prop) _)) (hP.sliceMap_injective σ) fun O hO ↦ ?_
  -- The preimage in the fibre product of the image of `O` is the set of points over the domain of
  -- `σ` with coordinates in `O`.
  let V := hP.preimageDomain q σ
  have hu : Continuous fun z : V ↦ (⟨a z.val.val.1, z.property⟩ : σ.domain) :=
    Continuous.subtype_mk (by fun_prop) _
  have hr : Continuous fun z : V ↦ hP.sliceCoord σ z.val z.property :=
    (hu.prodMk (IsLieGroupoidAction.continuous_act_comp I J (K := L)
      (hP.continuous_div_comp (by fun_prop) (hσ.comp hu) fun z ↦ (σ.map_apply ⟨_, z.property⟩).symm)
      (by fun_prop) _)).subtype_mk _
  have hpre : BalancedProduct.mk p q ⁻¹' (sliceMap q σ '' O) =
      Subtype.val '' ((fun z : V ↦ hP.sliceCoord σ z.val z.property) ⁻¹' O) := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨hz, rfl⟩ := (hP.sliceMap_eq_mk_iff σ).1 hwz
      exact ⟨⟨z, hz⟩, hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, hP.sliceMap_sliceCoord σ z.val z.property⟩
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  exact hpre ▸ V.isOpen.isOpenMap_subtypeVal _ (hO.preimage hr)

include hP I L in
/-- **The projection to the balanced product is an open quotient map.** -/
theorem isOpenQuotientMap_balancedProductMk : IsOpenQuotientMap (BalancedProduct.mk p q) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', .of_local_sections fun z ↦ ?_⟩
  -- The slice of a local section through `z` gives a continuous local section of the projection.
  obtain ⟨σ, w, rfl⟩ := hP.exists_sliceInclusion_eq z
  have hemb := hP.isOpenEmbedding_sliceMap (I := I) (L := L) (q := q) σ
  have : Nonempty {w : σ.domain × Y // p (σ w.1) = q w.2} := ⟨w⟩
  have hσ := σ.contMDiff.continuous
  have hincl : Continuous (sliceInclusion (p := p) q σ) := Continuous.subtype_mk (by fun_prop) _
  have hrange : Set.range (sliceMap q σ) ∈ 𝓝 (BalancedProduct.mk p q (sliceInclusion q σ w)) :=
    hemb.isOpen_range.mem_nhds ⟨w, sliceMap_apply q σ w⟩
  refine ⟨sliceInclusion q σ ∘ (hemb.toOpenPartialHomeomorph _).symm, ?_, ?_, ?_⟩
  · refine hincl.continuousAt.comp
      ((hemb.toOpenPartialHomeomorph _).continuousOn_symm.continuousAt ?_)
    rwa [hemb.toOpenPartialHomeomorph_target]
  · rw [comp_apply, ← sliceMap_apply, hemb.toOpenPartialHomeomorph_left_inv]
  · filter_upwards [hrange] with b hb
    rw [comp_apply, ← sliceMap_apply, hemb.toOpenPartialHomeomorph_right_inv _ hb]

include hP I L in
/-- The balanced product is second countable when both factors are. -/
theorem secondCountableTopology_balancedProduct [SecondCountableTopology X]
    [SecondCountableTopology Y] : SecondCountableTopology (BalancedProduct p q) :=
  have : SecondCountableTopology {z : X × Y // p z.1 = q z.2} :=
    IsEmbedding.subtypeVal.secondCountableTopology
  (hP.isOpenQuotientMap_balancedProductMk (I := I) (L := L)).secondCountableTopology

section Hausdorff

variable [T2Space B] [T2Space Y]

include hP I L in
/-- **The orbit relation of the diagonal action is closed** when the base `B` and the second factor
`Y` are Hausdorff. No separation of the arrow manifold is needed. -/
theorem isClosed_setOf_balancedProductMk_eq :
    IsClosed {z : {z : X × Y // p z.1 = q z.2} × {z : X × Y // p z.1 = q z.2} |
      BalancedProduct.mk p q z.1 = BalancedProduct.mk p q z.2} := by
  let S := {z : {z : X × Y // p z.1 = q z.2} × {z : X × Y // p z.1 = q z.2} |
    a z.1.val.1 = a z.2.val.1}
  have ha := hP.isSubmersion.contMDiff.continuous
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  -- On the closed set `S` of pairs with `a x = a x'`, the relation is `(x⁻¹ x') · y = y'`.
  have hact : Continuous fun z : S ↦ act (hP.isPrincipal.div z.property) z.val.1.val.2
      ((hP.isPrincipal.div_left z.property).trans z.val.1.property) :=
    IsLieGroupoidAction.continuous_act_comp I J (K := L)
      (hP.continuous_div_comp (by fun_prop) (by fun_prop) fun z : S ↦ z.property) (by fun_prop) _
  convert hS.isClosedMap_subtypeVal _
    (isClosed_eq hact (g := fun z : S ↦ z.val.2.val.2) (by fun_prop)) using 1
  ext z
  simp only [Set.mem_ofPred_eq, BalancedProduct.mk_eq_mk_iff_of_isPrincipal hP.isPrincipal]
  exact ⟨fun ⟨h, h₂⟩ ↦ ⟨⟨z, h⟩, h₂, rfl⟩, fun ⟨w, h, hw⟩ ↦ hw ▸ ⟨w.property, h⟩⟩

include hP I L in
/-- **The balanced product is Hausdorff** when the base `B` and the second factor `Y` are, even if
the arrow manifold is only locally Hausdorff. -/
theorem t2Space_balancedProduct : T2Space (BalancedProduct p q) :=
  (t2Space_iff_of_isOpenQuotientMap (hP.isOpenQuotientMap_balancedProductMk (I := I) (L := L))).2
    (hP.isClosed_setOf_balancedProductMk_eq (I := I) (L := L))

end Hausdorff

end Topology

/-! ### The slices as manifolds -/

section Smooth

variable (hq : Manifold.IsSubmersion L I ∞ q)

/-- The smooth atlas on the fibre product `X ×_C Y`, the pullback of the submersion `q` along the
anchor `p` of a principal action. -/
@[expose, instance_reducible]
def fiberProductChartedSpace : ChartedSpace (Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ)
    {z : X × Y // p z.1 = q z.2} :=
  hq.pullbackChartedSpace (by simp) hP.contMDiff_anchor

include hP in
/-- The anchor `u ↦ p (σ u)` along a local section `σ` of `a` is smooth. -/
theorem contMDiff_anchor_localSection (σ : LocalSection K IB ∞ a) :
    ContMDiff IB I ∞ fun u ↦ p (σ u) :=
  hP.contMDiff_anchor.comp σ.contMDiff

/-- The smooth atlas on the slice `{(u, y) | p (σ u) = q y}` of a local section `σ` of `a`, the
pullback of the submersion `q` along `p ∘ σ`. -/
@[expose, instance_reducible]
def sliceChartedSpace (σ : LocalSection K IB ∞ a) :
    ChartedSpace (Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ)
      {w : σ.domain × Y // p (σ w.1) = q w.2} :=
  hq.pullbackChartedSpace (by simp) (hP.contMDiff_anchor_localSection σ)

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
        (sliceInclusion (p := p) q σ) := by
  let := hP.sliceChartedSpace hq σ
  have h := (hq.isSmoothEmbedding_coe_pullback (by simp)
    (hP.contMDiff_anchor_localSection σ)).contMDiff
  exact (hq.contMDiff_pullback_iff (f := p) (by simp) hP.contMDiff_anchor le_rfl).2
    ⟨σ.contMDiff.comp h.fst, h.snd⟩

variable [GroupoidAction C q] [IsLieGroupoidAction I J L q]

/-- **The coordinates in a slice are smooth**: for a smooth family `g` of points of the fibre
product with values over the domain of `σ`, the coordinates of `g w` in the slice of `σ` depend
smoothly on `w`. -/
theorem contMDiff_sliceCoord_comp (σ : LocalSection K IB ∞ a) {EW HW W : Type*}
    [NormedAddCommGroup EW] [NormedSpace ℝ EW] [TopologicalSpace HW]
    {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
    {g : W → {z : X × Y // p z.1 = q z.2}}
    (hg : letI := hP.fiberProductChartedSpace hq
      ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ g)
    (h : ∀ w, a (g w).val.1 ∈ σ.domain) :
    letI := hP.sliceChartedSpace hq σ
    ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞
      fun w ↦ hP.sliceCoord σ (g w) (h w) := by
  obtain ⟨h₁, h₂⟩ := (hq.contMDiff_pullback_iff (f := p) (by simp) hP.contMDiff_anchor le_rfl).1 hg
  have hu : ContMDiff IW IB ∞ fun w ↦ (⟨a (g w).val.1, h w⟩ : σ.domain) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (hP.isSubmersion.contMDiff.comp h₁)
  exact (hq.contMDiff_pullback_iff (by simp) (hP.contMDiff_anchor_localSection σ) le_rfl).2
    ⟨hu, (hP.contMDiff_div_comp le_rfl h₁ (σ.contMDiff.comp hu)
      fun w ↦ (σ.map_apply ⟨_, h w⟩).symm).groupoidAct I J le_rfl h₂ _⟩

/-- **The slices are glued along smooth maps.** Near a point in the overlap of the slices of `σ` and
`τ`, the transition `(u, y) ↦ (u, g · y)`, for the arrow `g` carrying `σ u` to `τ u`, is smooth. -/
private theorem exists_contMDiffAt_slice_transition (σ τ : LocalSection K IB ∞ a)
    (w : {w : σ.domain × Y // p (σ w.1) = q w.2}) (v : {w : τ.domain × Y // p (τ w.1) = q w.2})
    (hwv : sliceMap q σ w = sliceMap q τ v) :
    letI := hP.sliceChartedSpace hq σ
    letI := hP.sliceChartedSpace hq τ
    ∃ T : {w : σ.domain × Y // p (σ w.1) = q w.2} → {w : τ.domain × Y // p (τ w.1) = q w.2},
      ContMDiffAt 𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ T w ∧
      sliceMap q τ ∘ T =ᶠ[𝓝 w] sliceMap q σ := by
  let := hP.fiberProductChartedSpace hq
  let := hP.sliceChartedSpace hq σ
  let := hP.sliceChartedSpace hq τ
  have hσ := hP.contMDiff_sliceInclusion hq σ
  let O : Opens {w : σ.domain × Y // p (σ w.1) = q w.2} :=
    ⟨{w | a (sliceInclusion q σ w).val.1 ∈ τ.domain}, τ.domain.isOpen.preimage
      (hP.isSubmersion.contMDiff.continuous.comp
        (continuous_fst.comp (continuous_subtypeVal.comp hσ.continuous)))⟩
  obtain ⟨hw, -⟩ := (hP.sliceMap_eq_mk_iff τ).1 (hwv.symm.trans (sliceMap_apply q σ w))
  exact exists_contMDiffAt_transition_of_comp_eventuallyEq
    (isLocalDiffeomorph_subtype_val (U := O) ⟨w, hw⟩)
    (hP.contMDiff_sliceCoord_comp hq τ (hσ.comp contMDiff_subtypeVal)
      (fun w : O ↦ w.property) ⟨w, hw⟩)
    (.of_forall fun w ↦ (sliceMap_apply q σ w.val).trans
      (hP.sliceMap_sliceCoord τ _ w.property).symm)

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
    hP.exists_sliceMap_eq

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
      𝓘(ℝ, Fin (finrank ℝ EB + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ (sliceMap (p := p) q σ) := by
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
  obtain ⟨σ, w, rfl⟩ := hP.exists_sliceInclusion_eq z
  let := hP.sliceChartedSpace hq σ
  let V := hP.preimageDomain q σ
  obtain ⟨hw, -⟩ := (hP.sliceMap_eq_mk_iff σ).1 (sliceMap_apply q σ w)
  refine (contMDiffAt_subtype_iff (U := V) (x := ⟨_, hw⟩)).1 ?_
  exact ((hP.isLocalDiffeomorph_sliceMap hq σ).contMDiff.comp
    (hP.contMDiff_sliceCoord_comp hq σ contMDiff_subtypeVal fun z : V ↦ z.property)).congr
      (fun z ↦ (hP.sliceMap_sliceCoord σ z.val z.property).symm) _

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
  obtain ⟨σ, w, rfl⟩ := hP.exists_sliceInclusion_eq z
  let := hP.sliceChartedSpace hq σ
  -- The slice map is the inclusion of the slice followed by the projection.
  have h := ((hP.isLocalDiffeomorph_sliceMap hq σ w).isInvertible_mfderiv (by simp)).bijective.2
  rw [show sliceMap q σ = BalancedProduct.mk p q ∘ sliceInclusion q σ from
      funext (sliceMap_apply q σ), mfderiv_comp w (hmk.mdifferentiableAt (by simp))
      ((hP.contMDiff_sliceInclusion hq σ).mdifferentiableAt (by simp)),
    ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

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
      (BalancedProduct.base q hP.isPrincipal) := by
  let := hP.fiberProductChartedSpace hq
  have := hq.isManifold_pullback (by simp) hP.contMDiff_anchor
  let := hP.balancedProductChartedSpace hq
  have := hP.isManifold_balancedProduct hq
  -- Its composite with the projection is `(x, y) ↦ a x`, a composite of submersions.
  have h : Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ E) → ℝ) IB ∞
      (BalancedProduct.base q hP.isPrincipal ∘ BalancedProduct.mk p q) := by
    rw [show BalancedProduct.base q hP.isPrincipal ∘ BalancedProduct.mk p q =
      a ∘ fun z ↦ z.val.1 from funext (BalancedProduct.base_mk hP.isPrincipal)]
    exact hP.isSubmersion.comp (hq.isSubmersion_fst_pullback (by simp) hP.contMDiff_anchor)
      (by simp)
  exact h.of_comp (hP.contMDiff_balancedProductMk hq) Quotient.mk_surjective
    ((hP.contMDiff_balancedProduct_iff hq le_rfl).2 h.contMDiff) (by simp)

end Smooth

end IsPrincipalLieGroupoidAction

end TauCeti
