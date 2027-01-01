/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.CategoryTheory.Limits.Lattice
public import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.CategoryTheory.Thin
import TauCeti.Geometry.RingedSpace.BasicOpen
import TauCeti.Topology.Irreducible
import TauCeti.Topology.Sheaves.Presheaf
import TauCeti.Topology.Sheaves.SheafCondition.Sites

/-!
# Open subsets of schemes

This file records general-purpose facts about open subsets of schemes.

## Main declarations

* `AlgebraicGeometry.Scheme.Opens.preirreducibleSpace` and
  `AlgebraicGeometry.Scheme.Opens.irreducibleSpace`: an open subscheme of a preirreducible scheme
  is preirreducible, and a nonempty open subscheme of an irreducible scheme is irreducible.
* `AlgebraicGeometry.Scheme.Opens.isIso_ι_top`: the inclusion of the open subscheme `⊤` is an
  isomorphism.
* `AlgebraicGeometry.Scheme.Opens.isClosed_iff_stableUnderSpecialization` and
  `AlgebraicGeometry.Scheme.Opens.isClosed_of_preimage_eq_bot_or_top`: an open with
  quasi-compact inclusion is closed if and only if it is stable under specialization; in
  particular, if it contains or misses each member of a cover by sets stable under specialization.
* `AlgebraicGeometry.Scheme.Cover.dense_of_forall_dense_preimage` and
  `AlgebraicGeometry.Scheme.OpenCover.dense_iff`: a subset of a scheme is dense if its preimage in
  every chart of a jointly surjective cover is dense, and conversely for an open cover.
* `AlgebraicGeometry.Scheme.Hom.disjoint_preimage` and
  `AlgebraicGeometry.Scheme.Hom.pairwise_disjoint_preimage`: inverse images of (pairwise) disjoint
  opens are (pairwise) disjoint.
* `AlgebraicGeometry.Scheme.Hom.preimage_finset_inf` and
  `AlgebraicGeometry.Scheme.Hom.preimage_finite_product`: inverse images commute with finite
  intersections, written as `Finset.inf` or as finite products of opens.
* `AlgebraicGeometry.Scheme.Hom.preimage_eq_top_iff_range_subset`,
  `AlgebraicGeometry.Scheme.Hom.preimage_eq_bot_iff_disjoint_range`,
  `AlgebraicGeometry.Scheme.Hom.preimage_eq_top_iff_of_surjective`,
  `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_ι_eq_of_preimage_eq_top` and
  `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_ι_eq_of_comp_eq_comp_ι`: characterizations of
  when a preimage is `⊤` or `⊥`, and unique factorization through an open subscheme.
* `AlgebraicGeometry.Scheme.Hom.compactSpace_iff_isCompact_opensRange`,
  `AlgebraicGeometry.Scheme.Hom.isAffine_iff_isAffineOpen_opensRange` and
  `AlgebraicGeometry.Scheme.Hom.preimage_eq_top_iff_opensRange_le`: an open immersion has
  quasi-compact, respectively affine, source if and only if its range is quasi-compact,
  respectively affine, and pulls back an open to `⊤` if and only if the open contains its range.
* `AlgebraicGeometry.Scheme.Opens.ι_image_preimage_eq_self`,
  `AlgebraicGeometry.Scheme.Opens.inf_preimage_eq_ι_image` and
  `AlgebraicGeometry.Scheme.Opens.isoOfLE_inv_preimage_ι`: intersections, images and factorizations
  for open subscheme inclusions.
* `AlgebraicGeometry.Scheme.Hom.isAffineOpen_finset_inf_preimage`: along an affine morphism, the
  inverse images of a family of opens with affine nonempty finite intersections again have affine
  nonempty finite intersections.
* `AlgebraicGeometry.Scheme.Opens.isAffineOpen_ι_preimage_iff`: the inverse image of `V` in an
  open subscheme `U` is affine exactly when `V ⊓ U` is.
* `AlgebraicGeometry.IsAffineOpen.of_le` and
  `AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_of_le`: an open with affine inclusion is
  affine if it lies in an affine open, and its inverse image is affine if that lies in an affine
  open of the source.
* `AlgebraicGeometry.IsAffineOpen.isAffineHom_ι`, `AlgebraicGeometry.IsAffineOpen.finset_inf` and
  `AlgebraicGeometry.Scheme.exists_finite_linearOrder_cover_isAffineOpen_inf`: affine opens and
  finite affine covers on a scheme with affine diagonal.
* `AlgebraicGeometry.Scheme.Hom.iSup_affineOpens_le_preimage_eq_top`,
  `AlgebraicGeometry.Scheme.Opens.le_iSup_affineOpens`,
  `AlgebraicGeometry.Scheme.exists_finite_affineOpens_cover` and
  `AlgebraicGeometry.Scheme.Hom.exists_finite_affine_refinement`: affine open covers and finite
  refinements.
* `AlgebraicGeometry.IsAffineOpen.presheaf_map_fromSpec_appIso_hom`,
  `AlgebraicGeometry.IsAffineOpen.fromSpec_appLE_self` and
  `AlgebraicGeometry.Scheme.Hom.appLE_ΓSpecIso_hom_naturality`: section maps along affine charts.
* `AlgebraicGeometry.IsAffineOpen.span_restrict_basicOpen_le_eq_top`,
  `AlgebraicGeometry.IsAffineOpen.exists_finset_sup_basicOpen_eq`,
  `AlgebraicGeometry.Scheme.Opens.exists_fin_iSup_basicOpen_eq_of_isCompact` and
  `AlgebraicGeometry.IsAffineOpen.exists_mem_range_basicOpen_le_sup`: basic opens inside an affine
  open.
* `AlgebraicGeometry.Scheme.inf_mem_range_basicOpen`: the basic opens of sections over any open
  are closed under binary intersections.
* `AlgebraicGeometry.Scheme.existsUnique_gluing_affineOpens` and
  `AlgebraicGeometry.Scheme.eq_of_forall_affineOpens_map_eq`: gluing and uniqueness of global
  sections from their restrictions to affine opens.
* `AlgebraicGeometry.Scheme.isUnit_res_iff_le_basicOpen` and
  `AlgebraicGeometry.Scheme.Hom.isUnit_appLE_iff_le_preimage_basicOpen`: a section restricts,
  respectively pulls back, to a unit exactly on the opens contained in, respectively mapped into,
  its basic open.
* `AlgebraicGeometry.Scheme.mem_basicOpen_iff_of_notMem_basicOpen_sub` and
  `AlgebraicGeometry.Scheme.basicOpen_eq_of_basicOpen_sub_eq_bot`: two functions with the same value
  at a point, that is, whose difference is not invertible there, are both invertible or both not
  invertible at that point; if this holds at all points, they have the same basic open.
* `AlgebraicGeometry.Scheme.isUnit_basicOpen_ι_appTop`: a global function pulls back to a unit on
  the open subscheme where it is invertible.
* `AlgebraicGeometry.Scheme.Opens.toSpecΓ_SpecMap_inj`: a morphism from an open subscheme to
  `Spec R` is determined by the ring homomorphism from `R` to its functions.
* `AlgebraicGeometry.Scheme.restrictionAlgebra`,
  `AlgebraicGeometry.Scheme.algebraMap_restrictionAlgebra` and
  `AlgebraicGeometry.Scheme.algebraMap_section_basicOpen`: `Γ(X, V)` as a `Γ(X, U)`-algebra via
  restriction.
* `AlgebraicGeometry.Scheme.exists_basicOpen_eq_of_disjoint` and
  `AlgebraicGeometry.Scheme.exists_basicOpen_eq_of_isCompl`: a disjoint summand of an open, in
  particular a clopen subset, is the basic open of an idempotent section.
* `AlgebraicGeometry.Scheme.toSpecΓ_morphismRestrict_comp_basicOpenIsoSpecAway_hom` and
  `AlgebraicGeometry.Spec.map_appLE_basicOpen_algebraMap`: `toSpecΓ` and `Spec.map` on basic opens.
* `AlgebraicGeometry.Scheme.Hom.isIso_app_of_disjoint`,
  `AlgebraicGeometry.Scheme.Hom.isIso_app_of_isClosed` and
  `AlgebraicGeometry.Scheme.Hom.isIso_app_preimage_of_isLocallyConstant`: section isomorphisms
  descend to clopen pieces.
* `AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq`: composing maps `appLE` of `b` and `a`
  gives the map `appLE` of any `c` equal to `a ≫ b`;
  `AlgebraicGeometry.Scheme.Hom.appLE_app_of_comp_eq` is the case of the full preimage under `b`,
  and `AlgebraicGeometry.Scheme.Hom.appLE_appLE_eq_app` the case with value `(a ≫ b).app`.
* `AlgebraicGeometry.Scheme.Hom.app_mem_ker_app_of_comp_eq` and
  `AlgebraicGeometry.Scheme.Hom.map_mem_ker_app`: functions that pull back to zero are stable under
  pullback and under restriction.
* `AlgebraicGeometry.Scheme.Hom.sheafMap`, `CategoryTheory.CommSq.rightSheafMap`,
  `CategoryTheory.CommSq.isPullback_app_of_isBasis`, `CategoryTheory.CommSq.restrict`,
  `CategoryTheory.CommSq.isPullback_app_restrict_iff` and
  `CategoryTheory.CommSq.isPullback_appTop_restrict_iff`: commutative squares of schemes and
  pullback squares of section rings.
* `CategoryTheory.IsPullback.restrictTarget`: restricting a cartesian square of schemes over opens
  of the two bases.
* `TauCeti.AlgebraicGeometry.preimage_preimage_eq_of_comp_eq` and
  `TauCeti.AlgebraicGeometry.preimageSquareIso`: the two sides of a commutative square of schemes
  have the same preimages of opens of the base.
* `TauCeti.AlgebraicGeometry.le_preimage_of_preimage_le_of_comp_eq`: whether an open lies in the
  preimage of another one can be tested after pulling back along a surjective morphism.
* `TauCeti.AlgebraicGeometry.irreducibleComponentAsOpen`: in a scheme whose irreducible components
  are open, the open subscheme on a component, with covering, disjointness, and irreducibility.
-/

public section

open TopologicalSpace CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-! ### Topological properties of open subschemes and covers -/

section Topology

variable {X Y : Scheme.{u}}

/-- An open subscheme of a preirreducible scheme is preirreducible. -/
instance Scheme.Opens.preirreducibleSpace [PreirreducibleSpace X] (U : X.Opens) :
    PreirreducibleSpace U :=
  U.ι.isOpenEmbedding.preirreducibleSpace

/-- A nonempty open subscheme of an irreducible scheme is irreducible. -/
instance Scheme.Opens.irreducibleSpace [IrreducibleSpace X] (U : X.Opens) [Nonempty U] :
    IrreducibleSpace U :=
  U.ι.isOpenEmbedding.irreducibleSpace

/-- The inclusion of the open subscheme `⊤` is an isomorphism. -/
instance Scheme.Opens.isIso_ι_top : IsIso (⊤ : X.Opens).ι :=
  X.topIso.isIso_hom

/-- Let `𝒰` be a jointly surjective cover of `X`. A subset `U` of `X` is dense if its preimage
in every chart of `𝒰` is dense. -/
theorem Scheme.Cover.dense_of_forall_dense_preimage {K : Precoverage Scheme.{u}}
    [Scheme.JointlySurjective K] {U : Set X} (𝒰 : X.Cover K)
    (h : ∀ i, Dense (𝒰.f i ⁻¹' U)) : Dense U := by
  refine dense_iff_inter_open.mpr fun V hV ⟨x, hxV⟩ ↦ ?_
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨z, hzV, hzs⟩ := (h i).inter_open_nonempty _ (hV.preimage (𝒰.f i).continuous) ⟨y, hxV⟩
  exact ⟨_, hzV, hzs⟩

/-- A subset of a scheme is dense if and only if its preimage in every chart of an open cover is
dense. -/
theorem Scheme.OpenCover.dense_iff {U : Set X} (𝒰 : X.OpenCover) :
    Dense U ↔ ∀ i, Dense (𝒰.f i ⁻¹' U) :=
  ⟨fun hU i ↦ hU.preimage (𝒰.f i).isOpenEmbedding.isOpenMap, 𝒰.dense_of_forall_dense_preimage⟩

/-- An open subscheme with quasi-compact inclusion is closed if and only if it is stable under
specialization. -/
theorem Scheme.Opens.isClosed_iff_stableUnderSpecialization (U : X.Opens) [QuasiCompact U.ι] :
    IsClosed (U : Set X) ↔ StableUnderSpecialization (U : Set X) := by
  refine ⟨IsClosed.stableUnderSpecialization, fun h ↦ ?_⟩
  rw [← U.range_ι]
  exact ((isClosedMap_iff_specializingMap U.ι).mpr
    (U.ι.isOpenEmbedding.isInducing.specializingMap (U.range_ι.symm ▸ h))).isClosed_range

end Topology

/-! ### Preimages, open immersions and images -/

section Preimage

variable {X Y : Scheme.{u}}

/-- The preimages of two opens covering the target cover the source. -/
lemma Scheme.Hom.preimage_sup_eq_top (f : X ⟶ Y) {U V : Y.Opens} (hUV : U ⊔ V = ⊤) :
    f ⁻¹ᵁ U ⊔ f ⁻¹ᵁ V = ⊤ := by
  rw [← f.preimage_sup, hUV, f.preimage_top]

/-- Preimages of disjoint opens are disjoint. -/
lemma Scheme.Hom.disjoint_preimage (f : X ⟶ Y) {U V : Y.Opens} (hUV : Disjoint U V) :
    Disjoint (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) := by
  rw [disjoint_iff, ← f.preimage_inf, disjoint_iff.mp hUV, f.preimage_bot]

open scoped Function in
/-- Preimages of pairwise disjoint opens are pairwise disjoint. -/
lemma Scheme.Hom.pairwise_disjoint_preimage (f : X ⟶ Y) {ι : Type*} {U : ι → Y.Opens}
    (hU : Pairwise (Disjoint on U)) : Pairwise (Disjoint on fun i ↦ f ⁻¹ᵁ U i) :=
  fun _ _ hij ↦ f.disjoint_preimage (hU hij)

/-- Taking inverse images under a morphism of schemes commutes with finite intersections. -/
@[simp]
lemma Scheme.Hom.preimage_finset_inf (f : X ⟶ Y) {ι : Type*} (s : Finset ι) (U : ι → Y.Opens) :
    f ⁻¹ᵁ s.inf U = s.inf fun i ↦ f ⁻¹ᵁ U i :=
  Finset.apply_inf_eq_inf_comp (f ⁻¹ᵁ ·) (fun _ _ ↦ f.preimage_inf) f.preimage_top

open Limits in
/-- Taking inverse images under a morphism of schemes commutes with finite products of opens,
which are their intersections. -/
lemma Scheme.Hom.preimage_finite_product (f : X ⟶ Y) {J : Type*} [Finite J] (U : J → Y.Opens) :
    f ⁻¹ᵁ ∏ᶜ U = ∏ᶜ fun j ↦ f ⁻¹ᵁ U j := by
  have := Fintype.ofFinite J
  rw [CompleteLattice.finite_product_eq_finset_univ_inf, f.preimage_finset_inf,
    CompleteLattice.finite_product_eq_finset_univ_inf]

/-- The inverse image is the whole source exactly when the range lies in the open. -/
lemma Scheme.Hom.preimage_eq_top_iff_range_subset (f : X ⟶ Y) (U : Y.Opens) :
    f ⁻¹ᵁ U = ⊤ ↔ Set.range f ⊆ U := by
  rw [← SetLike.coe_set_eq, Scheme.Hom.coe_preimage, TopologicalSpace.Opens.coe_top,
    Set.preimage_eq_univ_iff]

/-- The inverse image is empty exactly when the range misses the open. -/
lemma Scheme.Hom.preimage_eq_bot_iff_disjoint_range (f : X ⟶ Y) (U : Y.Opens) :
    f ⁻¹ᵁ U = ⊥ ↔ Disjoint (Set.range f) (U : Set Y) := by
  rw [← SetLike.coe_set_eq, Scheme.Hom.coe_preimage, TopologicalSpace.Opens.coe_bot,
    Set.preimage_eq_empty_iff, disjoint_comm]

/-- An open with quasi-compact inclusion is closed if it contains or misses each member of a cover
by images of morphisms whose ranges are stable under specialization (for instance, closed). -/
lemma Scheme.Opens.isClosed_of_preimage_eq_bot_or_top {ι : Type*} {Z : ι → Scheme.{u}}
    (g : ∀ i, Z i ⟶ Y)
    (hc : ∀ i, StableUnderSpecialization (Set.range (g i)))
    (hcover : ∀ y : Y, ∃ i, y ∈ Set.range (g i))
    (U : Y.Opens) [QuasiCompact U.ι] (hU : ∀ i, g i ⁻¹ᵁ U = ⊥ ∨ g i ⁻¹ᵁ U = ⊤) :
    IsClosed (U : Set Y) := by
  refine U.isClosed_iff_stableUnderSpecialization.mpr fun x y hxy hx ↦ ?_
  obtain ⟨i, hi⟩ := hcover x
  rcases hU i with h | h
  · exact (Set.disjoint_left.mp (((g i).preimage_eq_bot_iff_disjoint_range U).mp h) hi hx).elim
  · exact (((g i).preimage_eq_top_iff_range_subset U).mp h) (hc i hxy hi)

/-- For a surjective morphism, the preimage of an open `U` is `⊤` if and only if `U = ⊤`. -/
theorem Scheme.Hom.preimage_eq_top_iff_of_surjective (f : X ⟶ Y) [Surjective f] (U : Y.Opens) :
    f ⁻¹ᵁ U = ⊤ ↔ U = ⊤ := by
  rw [f.preimage_eq_top_iff_range_subset, f.surjective.range_eq, Set.univ_subset_iff,
    ← Opens.coe_top, SetLike.coe_set_eq]

/-- If `f` maps every point to `x`, the preimage of any open neighbourhood of `x` is everything. -/
theorem Scheme.Hom.top_le_preimage (f : Y ⟶ X) {U : X.Opens} {x : X}
    (hf : ∀ y, f y = x) (hxU : x ∈ U) : ⊤ ≤ f ⁻¹ᵁ U :=
  fun y _ ↦ f.mem_preimage.mpr (hf y ▸ hxU)

/-- A morphism whose preimage of an open `U` is everything factors uniquely through the open
subscheme `U`. -/
theorem Scheme.Hom.existsUnique_comp_ι_eq_of_preimage_eq_top (f : Y ⟶ X) {U : X.Opens}
    (h : f ⁻¹ᵁ U = ⊤) : ∃! g : Y ⟶ U.toScheme, g ≫ U.ι = f :=
  ⟨IsOpenImmersion.lift U.ι f (U.range_ι.symm ▸ (f.preimage_eq_top_iff_range_subset U).mp h),
    IsOpenImmersion.lift_fac _ _ _,
    fun _ hg ↦ (cancel_mono U.ι).mp (hg.trans (IsOpenImmersion.lift_fac _ _ _).symm)⟩

/-- If `i` is surjective and `i ≫ f` factors through the open subscheme `U` as `g ≫ U.ι`, then `f`
factors uniquely through `U` as `w ≫ U.ι` with `i ≫ w = g`. -/
theorem Scheme.Hom.existsUnique_comp_ι_eq_of_comp_eq_comp_ι {Z : Scheme.{u}} (i : Z ⟶ Y)
    [Surjective i] (f : Y ⟶ X) {U : X.Opens} (g : Z ⟶ U.toScheme) (h : i ≫ f = g ≫ U.ι) :
    ∃! w : Y ⟶ U.toScheme, w ≫ U.ι = f ∧ i ≫ w = g := by
  have hf : f ⁻¹ᵁ U = ⊤ := (i.preimage_eq_top_iff_of_surjective (f ⁻¹ᵁ U)).mp <| by
    rw [← Scheme.Hom.comp_preimage, h, Scheme.Hom.comp_preimage, U.ι_preimage_self,
      Scheme.Hom.preimage_top]
  obtain ⟨w, hw, huniq⟩ := f.existsUnique_comp_ι_eq_of_preimage_eq_top hf
  refine ⟨w, ⟨hw, (cancel_mono U.ι).mp (by rw [Category.assoc, hw, h])⟩, fun _ hw' ↦ huniq _ hw'.1⟩

/-- In a commutative square `g' ≫ f = f' ≫ g`, for an open `W' ⊆ g⁻¹ W` of the base `S'`, the
preimage `f'⁻¹ W'` lies inside `g'⁻¹ (f⁻¹ W)`, so it equals its intersection with it. -/
theorem Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq
    {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
    (hw : g' ≫ f = f' ≫ g) {W : S.Opens} {W' : S'.Opens} (h : W' ≤ g ⁻¹ᵁ W) :
    f' ⁻¹ᵁ W' = g' ⁻¹ᵁ (f ⁻¹ᵁ W) ⊓ f' ⁻¹ᵁ W' := by
  refine (inf_eq_right.mpr ?_).symm
  rw [← Scheme.Hom.comp_preimage, hw, Scheme.Hom.comp_preimage]
  exact f'.preimage_mono h

/-- The maps of underlying spaces of two composites of schemes agree when the composites do. -/
theorem Scheme.Hom.base_comp_base_eq_base_comp_base {A B C D : Scheme.{u}} {a : A ⟶ B}
    {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d) :
    a.base ≫ b.base = c.base ≫ d.base := by
  rw [← Scheme.Hom.comp_base, e, Scheme.Hom.comp_base]

/-- A point of `X` lies in the open subscheme `f ⁻¹ᵁ U` exactly when `f` maps it into the open
subscheme `U`, both stated as ranges of the open immersions `Scheme.Opens.ι`. -/
theorem Scheme.Hom.mem_range_preimage_ι (f : X ⟶ Y) {U : Y.Opens} {x : X} :
    x ∈ Set.range (f ⁻¹ᵁ U).ι.base ↔ f x ∈ Set.range U.ι.base := by
  simp only [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage]

/-- An open immersion has quasi-compact source if and only if its range is quasi-compact. -/
theorem Scheme.Hom.compactSpace_iff_isCompact_opensRange (j : X ⟶ Y) [IsOpenImmersion j] :
    CompactSpace X ↔ IsCompact (j.opensRange : Set Y) := by
  rw [← isCompact_univ_iff, j.isOpenEmbedding.isCompact_iff, Set.image_univ,
    Scheme.Hom.coe_opensRange]

/-- An open immersion has affine source if and only if its range is an affine open. -/
theorem Scheme.Hom.isAffine_iff_isAffineOpen_opensRange (j : X ⟶ Y) [IsOpenImmersion j] :
    IsAffine X ↔ IsAffineOpen j.opensRange :=
  ⟨fun _ ↦ isAffineOpen_opensRange j, fun h ↦
    have : IsAffine j.opensRange.toScheme := h
    IsAffine.of_isIso j.isoOpensRange.hom⟩

/-- The inverse image under an open immersion of an open `W` is everything if and only if `W`
contains its range. -/
theorem Scheme.Hom.preimage_eq_top_iff_opensRange_le (j : X ⟶ Y) [IsOpenImmersion j]
    {W : Y.Opens} : j ⁻¹ᵁ W = ⊤ ↔ j.opensRange ≤ W := by
  rw [j.preimage_eq_top_iff_range_subset, ← Scheme.Hom.coe_opensRange, SetLike.coe_subset_coe]

/-- If `T ≤ V ⊔ W` for opens `V, W ≤ T`, the inclusions of `V` and `W` into `T` cover `T`. -/
lemma Scheme.opensRange_homOfLE_sup_eq_top {T V W : X.Opens} (hV : V ≤ T) (hW : W ≤ T)
    (h : T ≤ V ⊔ W) : (X.homOfLE hV).opensRange ⊔ (X.homOfLE hW).opensRange = ⊤ := by
  simpa only [Scheme.opensRange_homOfLE, ← Scheme.Hom.preimage_sup, Scheme.Opens.ι_preimage_self,
    top_le_iff] using T.ι.preimage_mono h

/-- Intersecting a fixed open with two nested opens preserves their inclusion. -/
theorem Scheme.Opens.ι_image_preimage_mono {V W : X.Opens} (h : W ≤ V) (T : X.Opens) :
    W.ι ''ᵁ W.ι ⁻¹ᵁ T ≤ V.ι ''ᵁ V.ι ⁻¹ᵁ T := by
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_inf_right T h

/-- Computing the intersection of two opens using either open inclusion gives the same open. -/
theorem Scheme.Opens.ι_image_preimage_comm (V W : X.Opens) :
    V.ι ''ᵁ V.ι ⁻¹ᵁ W = W.ι ''ᵁ W.ι ⁻¹ᵁ V := by
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_comm _ _

/-- For an open `U' ≤ U` of `X`, the image of its preimage in the open subscheme `U` is `U'`. -/
theorem Scheme.Opens.ι_image_preimage_eq_self (U : X.Opens) {U' : X.Opens} (hU' : U' ≤ U) :
    U.ι ''ᵁ U.ι ⁻¹ᵁ U' = U' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hU']

/-- The part of a preimage lying in an open `U` is the image of the preimage under the restriction
of the morphism to `U`. -/
theorem Scheme.Opens.inf_preimage_eq_ι_image (U : X.Opens) (f : X ⟶ Y) (V : Y.Opens) :
    U ⊓ f ⁻¹ᵁ V = U.ι ''ᵁ (U.ι ≫ f) ⁻¹ᵁ V := by
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]

/-- For opens `U' ≤ U` of `X`, the inclusion `U' ⟶ U` is the isomorphism of `U'` with its inverse
image in the open subscheme `U`, followed by the inclusion of that inverse image. -/
@[reassoc (attr := simp)]
theorem Scheme.Opens.isoOfLE_inv_preimage_ι {U U' : X.Opens} (hU' : U' ≤ U) :
    (Scheme.Opens.isoOfLE hU').inv ≫ (U.ι ⁻¹ᵁ U').ι = X.homOfLE hU' := by
  rw [← cancel_mono U.ι]
  simp

/-- The part of `X` over the image of an open `U''` of `U` lies over an open `V` of `Z` along `g`
when the part of `U''` in `f ⁻¹ᵁ U` does along the restriction of `g`. -/
theorem Scheme.Hom.preimage_ι_image_le_of_morphismRestrict (f : X ⟶ Y) {Z : Scheme.{u}}
    {g : X ⟶ Z} {U : Y.Opens} {V : Z.Opens} {U'' : U.toScheme.Opens}
    (h : (f ∣_ U) ⁻¹ᵁ U'' ≤ ((f ⁻¹ᵁ U).ι ≫ g) ⁻¹ᵁ V) : f ⁻¹ᵁ (U.ι ''ᵁ U'') ≤ g ⁻¹ᵁ V := by
  rw [← image_morphismRestrict_preimage]
  exact ((f ⁻¹ᵁ U).ι.image_mono h).trans ((f ⁻¹ᵁ U).ι.image_preimage_le (g ⁻¹ᵁ V))

/-- The part in `f ⁻¹ᵁ U` of the preimage in `U` of an open `U'` of `Y` lies over an open `V` of
`Z` along the restriction of `g` when the part of `U'` in `X` does along `g`. -/
theorem Scheme.Hom.morphismRestrict_preimage_ι_preimage_le (f : X ⟶ Y) {Z : Scheme.{u}}
    {g : X ⟶ Z} {U : Y.Opens} {V : Z.Opens} {U' : Y.Opens} (h : f ⁻¹ᵁ U' ≤ g ⁻¹ᵁ V) :
    (f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U') ≤ ((f ⁻¹ᵁ U).ι ≫ g) ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage]
  exact (f ⁻¹ᵁ U).ι.preimage_mono h

end Preimage

/-! ### Affine opens and basic opens -/

section AffineOpens

variable {X Y : Scheme.{u}} {U : X.Opens}

/-- An affine morphism pulls a cover by two affine opens back to such a cover. -/
theorem Scheme.Hom.exists_two_affine_opens_of_isAffineHom (f : X ⟶ Y) [IsAffineHom f]
    (h : ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  exact ⟨f ⁻¹ᵁ U, f ⁻¹ᵁ V, hU.preimage f, hV.preimage f, f.preimage_sup_eq_top hUV⟩

/-- Along an affine morphism, the inverse images of a family of opens whose nonempty finite
intersections are affine again have affine nonempty finite intersections. -/
lemma Scheme.Hom.isAffineOpen_finset_inf_preimage (f : X ⟶ Y) [IsAffineHom f] {ι : Type*}
    {U : ι → Y.Opens} (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (s : Finset ι)
    (hs : s.Nonempty) : IsAffineOpen (s.inf fun i ↦ f ⁻¹ᵁ U i) :=
  f.preimage_finset_inf s U ▸ (hU s hs).preimage f

/-- For a morphism `f : X ⟶ Y`, the affine opens of `X` which `f` maps into an affine open of `Y`
cover `X`. -/
theorem Scheme.Hom.iSup_affineOpens_le_preimage_eq_top (f : X ⟶ Y) :
    ⨆ V : {V : X.affineOpens // ∃ U : Y.affineOpens, V.val ≤ f ⁻¹ᵁ U.val}, V.val.val = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).is_open'
  exact Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩

/-- The inverse image of an open `V` under the inclusion of an open `U` is affine exactly when the
intersection `V ⊓ U` is. -/
lemma Scheme.Opens.isAffineOpen_ι_preimage_iff (U V : X.Opens) :
    IsAffineOpen (U.ι ⁻¹ᵁ V) ↔ IsAffineOpen (V ⊓ U) := by
  rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_comm]

/-- An open with affine inclusion contained in an affine open is affine. -/
theorem IsAffineOpen.of_le {V U : X.Opens} (hU : IsAffineOpen U) (hle : V ≤ U)
    [IsAffineHom V.ι] : IsAffineOpen V := by
  simpa only [inf_eq_right.mpr hle] using (V.isAffineOpen_ι_preimage_iff U).mp (hU.preimage V.ι)

/-- A preimage under a scheme morphism is affine if the inclusion of the target open is
affine and the preimage is contained in an affine open of the source. -/
theorem Scheme.Hom.isAffineOpen_preimage_of_le (f : Y ⟶ X) {U : Y.Opens} {W : X.Opens}
    (hU : IsAffineOpen U) (hle : f ⁻¹ᵁ W ≤ U) [IsAffineHom W.ι] : IsAffineOpen (f ⁻¹ᵁ W) := by
  have : IsAffineHom (f ⁻¹ᵁ W).ι :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_morphismRestrict f W)
      inferInstance
  exact hU.of_le hle

/-- An affine open in a scheme with affine diagonal has affine inclusion. -/
lemma IsAffineOpen.isAffineHom_ι (hU : IsAffineOpen U)
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] : IsAffineHom U.ι :=
  ⟨fun V hV ↦ U.ι.isAffineOpen_iff_of_isOpenImmersion.mp (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact hU.inf hV)⟩

/-- On a scheme with affine diagonal, for instance a separated one, a nonempty finite intersection
of affine opens is affine. -/
lemma IsAffineOpen.finset_inf [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {U : ι → X.Opens}
    (hU : ∀ i ∈ s, IsAffineOpen (U i)) : IsAffineOpen (s.inf U) := by
  rw [Finset.inf_eq_iInf]
  exact IsAffineOpen.biInf _ s.finite_toSet hs hU

/-- A quasi-compact scheme with affine diagonal has a finite, linearly ordered open cover whose
nonempty finite intersections are affine: a finite subcover of its affine open cover, ordered
through a bijection with `Fin n`. Such covers compute cohomology by ordered Čech complexes. -/
theorem Scheme.exists_finite_linearOrder_cover_isAffineOpen_inf (X : Scheme.{u}) [CompactSpace X]
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] :
    ∃ (ι : Type u) (_ : Finite ι) (_ : LinearOrder ι) (U : ι → X.Opens),
      (∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) ∧ ⨆ i, U i = ⊤ := by
  -- A finite affine open cover has affine finite intersections, as `X` has affine diagonal.
  let 𝒰 := X.affineCover.finiteSubcover
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  exact ⟨𝒰.I₀, inferInstance, inferInstance, fun i ↦ (𝒰.f i).opensRange,
    fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i),
    𝒰.iSup_opensRange⟩

/-- Every open of a scheme is covered by the affine opens contained in it. -/
theorem Scheme.Opens.le_iSup_affineOpens (V : X.Opens) :
    V ≤ ⨆ W : {W : X.affineOpens // W.val ≤ V}, W.val.val := fun x hx ↦ by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWV⟩, hxW⟩

/-- A quasi-compact open `U` is covered by finitely many affine opens contained in it. This is
`AlgebraicGeometry.isCompact_iff_finite_and_eq_biUnion_affineOpens` stated as a family of opens
below `U` whose supremum contains `U`, the form taken by the sheaf gluing lemmas
`TopCat.Sheaf.eq_of_locally_eq'` and `TopCat.Sheaf.existsUnique_gluing'`. -/
theorem Scheme.exists_finite_affineOpens_cover (hU : IsCompact (U : Set X)) :
    ∃ (s : Set X.affineOpens) (_ : Finite s), (∀ i : s, (i.val : X.Opens) ≤ U) ∧
      U ≤ ⨆ i : s, (i.val : X.Opens) := by
  obtain ⟨s, hs, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  exact ⟨s, hs.to_subtype, fun i ↦ e ▸ le_biSup (fun j : X.affineOpens ↦ (j : X.Opens)) i.property,
    by rw [e, iSup_subtype']⟩

/-- A compact open admits a finite affine refinement whose members map into affine
opens of the target of a given scheme morphism. -/
theorem Scheme.Hom.exists_finite_affine_refinement {S : Scheme.{u}} (p : Y ⟶ S) (V : Y.Opens)
    (hV : IsCompact (V : Set Y)) :
    ∃ (U : V → Y.Opens), (∀ x, IsAffineOpen (U x)) ∧
      (∀ x, U x ≤ V) ∧ ∃ (W : V → S.Opens), (∀ x, IsAffineOpen (W x)) ∧
        (∀ x, U x ≤ p ⁻¹ᵁ W x) ∧ ∃ t : Finset V,
          (V : Set Y) ⊆ ⋃ x ∈ t, (U x : Set Y) := by
  classical
  have hnbhd (x : V) : ∃ (U : Y.Opens), IsAffineOpen U ∧ x.val ∈ U ∧
      U ≤ V ∧ ∃ W : S.Opens, IsAffineOpen W ∧ U ≤ p ⁻¹ᵁ W := by
    obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := S) (x := p x.val) (U := ⊤) (by trivial)
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (U := V ⊓ p ⁻¹ᵁ W) ⟨x.property, hxW⟩
    exact ⟨U, hU, hxU, le_trans hUV inf_le_left, W, hW, le_trans hUV inf_le_right⟩
  choose U hU hxU hUV W hW hUW using hnbhd
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover (fun x ↦ (U x : Set Y))
    (fun x ↦ (U x).isOpen) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  exact ⟨U, hU, hUV, W, hW, hUW, t, ht⟩

/-- Along the open immersion `hU.fromSpec : Spec Γ(X, U) ⟶ X` onto an affine open `U`,
restricting a section of `𝒪_X` from `U` to the image of an open `V` and transporting it to `V`
gives the restriction to `V` of the corresponding global section of `Spec Γ(X, U)`. -/
@[reassoc]
theorem IsAffineOpen.presheaf_map_fromSpec_appIso_hom (hU : IsAffineOpen U)
    (V : (Spec Γ(X, U)).Opens) :
    X.presheaf.map (homOfLE (by
        simpa [hU.opensRange_fromSpec] using hU.fromSpec.image_le_opensRange V)).op ≫
      (hU.fromSpec.appIso V).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op := by
  rw [← hU.fromSpec.appLE_appIso_inv (by simp [hU.fromSpec_preimage_self]), Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc]
  exact congrArg ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ ·)
    ((Spec Γ(X, U)).presheaf.map_comp_map_eq _ _ _)

/-- Pulling a section over an affine open `U` back to all of `Spec Γ(X, U)` along `hU.fromSpec`
is the inverse of the global-sections isomorphism of `Spec`. -/
theorem IsAffineOpen.fromSpec_appLE_self (hU : IsAffineOpen U) (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
    Functor.map_eq_id, Category.comp_id]

/-- For affine opens `V ≤ U`, the restrictions to `V` of the functions on `U` whose basic open lies
in `V` generate the unit ideal of `Γ(X, V)`. -/
theorem IsAffineOpen.span_restrict_basicOpen_le_eq_top {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hVU : V ≤ U) :
    Ideal.span {g : Γ(X, V) | ∃ f : Γ(X, U), X.basicOpen f ≤ V ∧
      X.presheaf.map (homOfLE hVU).op f = g} = ⊤ := by
  refine (hV.self_le_iSup_basicOpen_iff).mp fun x hx ↦ ?_
  obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hVU hx)
  refine Opens.mem_iSup.mpr ⟨⟨_, f, hfV, rfl⟩, ?_⟩
  rw [Scheme.basicOpen_res]
  exact ⟨hx, hxf⟩

/-- A quasi-compact open `W` contained in an affine open `U` is the union of finitely many basic
opens of `U` contained in `W`. -/
theorem IsAffineOpen.exists_finset_sup_basicOpen_eq (hU : IsAffineOpen U) {W : X.Opens}
    (hW : IsCompact (W : Set X)) (hWU : W ≤ U) :
    ∃ s : Finset {f : Γ(X, U) // X.basicOpen f ≤ W}, s.sup (fun i ↦ X.basicOpen i.val) = W := by
  obtain ⟨s, hs⟩ := hW.elim_finite_subcover
    (fun i : {f : Γ(X, U) // X.basicOpen f ≤ W} ↦ (X.basicOpen i.val : Set X))
    (fun i ↦ (X.basicOpen i.val).isOpen) fun x hx ↦ by
      obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hWU hx)
      exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩
  refine ⟨s, le_antisymm (Finset.sup_le fun i _ ↦ i.property) fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact (Finset.le_sup (f := fun i : {f : Γ(X, U) // X.basicOpen f ≤ W} ↦ X.basicOpen i.val) hi) hxi

/-- A quasi-compact open `W` of `Spec A` is the union of the basic opens of a finite family of
elements of `A`. -/
theorem Scheme.Opens.exists_fin_iSup_basicOpen_eq_of_isCompact {A : CommRingCat.{u}}
    (W : (Spec A).Opens) (hW : IsCompact (W : Set (Spec A))) :
    ∃ (r : ℕ) (f : Fin r → A), ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i)) = W := by
  obtain ⟨s, hs⟩ := (isAffineOpen_top (Spec A)).exists_finset_sup_basicOpen_eq hW le_top
  refine ⟨s.card, fun i ↦ (Scheme.ΓSpecIso A).hom (s.equivFin.symm i).val.val, Eq.trans ?_ hs⟩
  rw [Finset.sup_eq_iSup, iSup_subtype', ← s.equivFin.symm.iSup_comp]
  simp only [Iso.hom_inv_id_apply]

/-- The basic opens `X.basicOpen f` of sections `f` over an open `U` are closed under binary
intersections. -/
theorem Scheme.inf_mem_range_basicOpen :
    ∀ V ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f,
      ∀ W ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f,
        V ⊓ W ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f := by
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f * g, Scheme.basicOpen_mul _ _ _⟩

/-- Let `U` be an affine open. If a basic open `Y` of `U` lies in the union of two opens `A` and
`V`, then it lies in the union of `A` and of a single basic open of `U` contained in `V`. -/
theorem IsAffineOpen.exists_mem_range_basicOpen_le_sup (hU : IsAffineOpen U) {Y A V : X.Opens}
    (hY : Y ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f) (h : Y ≤ A ⊔ V) :
    ∃ W ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f, Y ≤ A ⊔ W ∧ W ≤ V := by
  obtain ⟨g, rfl⟩ := hY
  let S (B : X.Opens) : Set Γ(X, X.basicOpen g) := {r | X.basicOpen r ≤ B}
  have hS (B : X.Opens) {r} (hr : r ∈ Ideal.span (S B)) : X.basicOpen r ≤ B := by
    intro x hx
    by_contra hxB
    have hz : x ∈ X.zeroLocus (S B) :=
      (X.mem_zeroLocus_iff _ _).mpr fun t ht hxt ↦ hxB (ht hxt)
    rw [← Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at hz
    exact hz r hr hx
  have hspan : Ideal.span (S A ∪ S V) = ⊤ := by
    refine (hU.basicOpen g).self_le_iSup_basicOpen_iff.mp fun x hx ↦ ?_
    rcases Opens.mem_sup.mp (h hx) with hxB | hxB <;>
      obtain ⟨r, hr, hxr⟩ := (hU.basicOpen g).exists_basicOpen_le ⟨x, hxB⟩ hx
    · exact Opens.mem_iSup.mpr ⟨⟨r, .inl hr⟩, hxr⟩
    · exact Opens.mem_iSup.mpr ⟨⟨r, .inr hr⟩, hxr⟩
  rw [Ideal.span_union, Ideal.eq_top_iff_one] at hspan
  obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp hspan
  obtain ⟨h', hh'⟩ := hU.basicOpen_basicOpen_is_basicOpen g z
  refine ⟨X.basicOpen h', ⟨h', rfl⟩, hh' ▸ ?_, hh' ▸ hS V hz⟩
  calc X.basicOpen g = X.basicOpen (a + z) := by rw [haz, Scheme.basicOpen_one]
    _ ≤ X.basicOpen a ⊔ X.basicOpen z := X.basicOpen_add_le _ _
    _ ≤ A ⊔ X.basicOpen z := sup_le_sup_right (hS A ha) _

end AffineOpens

/-! ### Sections, gluing, basic opens and sheaf maps -/

section Sections

variable {X Y : Scheme.{u}} {U : X.Opens}

/-- Pullback along an inclusion of open subschemes restricts the corresponding ambient
structure-sheaf section. -/
theorem Scheme.homOfLE_appTop_topIso_inv {U V : X.Opens} (h : U ≤ V) (a : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv a) =
      U.topIso.inv (X.presheaf.map (homOfLE h).op a) := by
  simp only [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv]
  exact X.presheaf.map_map_apply_eq_map_map_apply _ _ _ _ a

/-- Applying the identity to a smaller open is the restriction map. -/
@[simp]
lemma Scheme.Hom.id_appLE (X : Scheme.{u}) {U V : X.Opens} (h : V ≤ U) :
    (𝟙 X : X ⟶ X).appLE U V h = X.presheaf.map (homOfLE h).op := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Category.id_comp _

/-- If an endomorphism `f` of `X` equals the identity, then so does each of its restriction maps
`Γ(X, U) ⟶ Γ(X, U)`. -/
theorem Scheme.Hom.appLE_eq_id_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X) (U : X.Opens)
    (e : U ≤ f ⁻¹ᵁ U) : f.appLE U U e = 𝟙 _ := by
  subst hf
  rw [Scheme.Hom.id_appLE X (le_refl U)]
  exact X.presheaf.map_id _

/-- Pulling a section to a nested open and identifying its top sections is restriction to
that open. -/
lemma Scheme.Opens.topIso_hom_appLE (U V : X.Opens) (s : Γ(X, V))
    (he : (⊤ : (U.ι ⁻¹ᵁ V).toScheme.Opens) ≤ ((U.ι ⁻¹ᵁ V).ι ≫ U.ι) ⁻¹ᵁ V) :
    (U.ι ⁻¹ᵁ V).topIso.hom (((U.ι ⁻¹ᵁ V).ι ≫ U.ι).appLE V ⊤ he s) = U.ι.app V s := by
  let W := U.ι ⁻¹ᵁ V
  have hcomp : (W.ι ≫ U.ι).appLE V ⊤ he =
      U.ι.app V ≫ W.ι.appLE W ⊤ W.ι_preimage_self.ge :=
    Scheme.Hom.comp_appLE W.ι U.ι V ⊤ he
  have heq : W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ W.topIso.hom = 𝟙 Γ(U.toScheme, W) := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    -- Sections of `W` over `⊤` are by definition sections of `U` over the image `W.ι ''ᵁ ⊤`, so
    -- both maps are restriction maps of `U`; they compose to a restriction from `W` to itself.
    exact (U.toScheme.presheaf.map_comp_map_eq _ _ (𝟙 _)).trans (U.toScheme.presheaf.map_id _)
  rw [hcomp, CommRingCat.comp_apply]
  exact ConcreteCategory.congr_hom heq (U.ι.app V s)

/-- A condition imposed on the restrictions of a section `b` over `V` to all affine opens inside `V`
is inherited by the restriction of `b` to any smaller open `V'`. -/
theorem Scheme.forall_affineOpens_map_of_le {V V' : X.Opens} (hV'V : V' ≤ V) {b : Γ(X, V)}
    {P : ∀ W : X.affineOpens, Γ(X, W) → Prop}
    (h : ∀ (W : X.affineOpens) (hWV : W.val ≤ V), P W (X.presheaf.map (homOfLE hWV).op b))
    (W : X.affineOpens) (hWV' : W.val ≤ V') :
    P W (X.presheaf.map (homOfLE hWV').op (X.presheaf.map (homOfLE hV'V).op b)) := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  exact h W (hWV'.trans hV'V)

/-- Restriction in the structure sheaf is restriction in the structure presheaf. -/
theorem Scheme.sheaf_map_apply {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    X.sheaf.obj.map i.op a = X.presheaf.map i.op a := rfl

/-- **Sections glue along the affine opens.** A family of sections `s U ∈ Γ(X, U)`, one over each
affine open `U` of `X`, compatible with restriction from an affine open to a smaller one, consists
of the restrictions of a unique global section. -/
theorem Scheme.existsUnique_gluing_affineOpens (X : Scheme.{u})
    (s : ∀ U : X.affineOpens, Γ(X, U.val))
    (hs : ∀ (U V : X.affineOpens) (h : V.val ≤ U.val), X.presheaf.map (homOfLE h).op (s U) = s V) :
    ∃! t : Γ(X, ⊤), ∀ U : X.affineOpens, X.presheaf.map (homOfLE le_top).op t = s U := by
  refine X.sheaf.existsUnique_gluing' (fun U : X.affineOpens ↦ U.val) ⊤ (fun _ ↦ homOfLE le_top)
    (iSup_affineOpens_eq_top X).ge s fun U U' ↦ ?_
  -- on `U ⊓ U'`, the two restrictions agree on every affine open `W ⊆ U ⊓ U'`
  refine X.sheaf.eq_of_locally_eq' (fun W : {W : X.affineOpens // W.val ≤ U.val ⊓ U'.val} ↦
      W.val.val) _
    (fun W ↦ homOfLE W.property) (Scheme.Opens.le_iSup_affineOpens _) _ _ fun W ↦ ?_
  have h₁ : X.presheaf.map (homOfLE W.property).op (X.presheaf.map (Opens.infLELeft U.val U'.val).op
      (s U)) = s W.val := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hs U W.val (W.property.trans inf_le_left)
  have h₂ : X.presheaf.map (homOfLE W.property).op
      (X.presheaf.map (Opens.infLERight U.val U'.val).op (s U')) = s W.val := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hs U' W.val (W.property.trans inf_le_right)
  rw [Scheme.sheaf_map_apply, Scheme.sheaf_map_apply, Scheme.sheaf_map_apply,
    Scheme.sheaf_map_apply]
  exact h₁.trans h₂.symm

/-- Restriction of sections from `W` to `U` followed by restriction to `V ≤ U` is restriction from
`W` to `V`, as a composite of ring homomorphisms. -/
theorem Scheme.presheaf_map_homOfLE_comp {V U W : X.Opens} (hVU : V ≤ U) (hUW : U ≤ W) :
    (X.presheaf.map (homOfLE hVU).op).hom.comp (X.presheaf.map (homOfLE hUW).op).hom =
      (X.presheaf.map (homOfLE (hVU.trans hUW)).op).hom := by
  rw [← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- A section restricts to a unit on a smaller open `V ≤ U` if and only if `V` is contained in its
basic open. -/
lemma Scheme.isUnit_res_iff_le_basicOpen (X : Scheme.{u}) {U V : X.Opens} (hVU : V ≤ U)
    (r : Γ(X, U)) : IsUnit (X.presheaf.map (homOfLE hVU).op r) ↔ V ≤ X.basicOpen r :=
  (X.toRingedSpace.le_basicOpen_iff hVU r).symm

/-- A section `r` over `V` pulls back along `f` to a unit on `W` if and only if `f` maps `W` into
the basic open of `r`. -/
lemma Scheme.Hom.isUnit_appLE_iff_le_preimage_basicOpen (f : X ⟶ Y) {W : X.Opens} {V : Y.Opens}
    (e : W ≤ f ⁻¹ᵁ V) (r : Γ(Y, V)) :
    IsUnit (f.appLE V W e r) ↔ W ≤ f ⁻¹ᵁ Y.basicOpen r := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, X.isUnit_res_iff_le_basicOpen, f.preimage_basicOpen]

/-- If the difference of two functions on an open subset is not invertible at `x`, then one of them
is invertible at `x` exactly when the other one is. -/
theorem Scheme.mem_basicOpen_iff_of_notMem_basicOpen_sub {U : X.Opens} {r s : Γ(X, U)} {x : X}
    (h : x ∉ X.basicOpen (r - s)) : x ∈ X.basicOpen r ↔ x ∈ X.basicOpen s := by
  have h' : x ∉ X.basicOpen (s - r) := by
    rw [← neg_sub, ← neg_one_mul, X.basicOpen_mul]
    exact fun hx ↦ h hx.2
  refine ⟨fun hr ↦ ?_, fun hs ↦ ?_⟩
  · exact (X.basicOpen_add_le (r - s) s (by rwa [sub_add_cancel])).resolve_left h
  · exact (X.basicOpen_add_le (s - r) r (by rwa [sub_add_cancel])).resolve_left h'

/-- Two functions on an open subset whose difference is invertible at no point are invertible at
the same points. -/
theorem Scheme.basicOpen_eq_of_basicOpen_sub_eq_bot {U : X.Opens} {r s : Γ(X, U)}
    (h : X.basicOpen (r - s) = ⊥) : X.basicOpen r = X.basicOpen s :=
  TopologicalSpace.Opens.ext <| Set.ext fun _ ↦
    Scheme.mem_basicOpen_iff_of_notMem_basicOpen_sub (by simp [h])

/-- The pullback of a global function `t` to the open where it is invertible is a unit. -/
lemma Scheme.isUnit_basicOpen_ι_appTop (t : Γ(X, ⊤)) :
    IsUnit ((X.basicOpen t).ι.appTop t) := by
  rw [Scheme.Opens.ι_appTop]
  exact (X.isUnit_res_iff_le_basicOpen _ t).mpr (Scheme.Opens.ι_image_top _).le

/-- A morphism from an open subscheme `V` to an affine scheme `Spec R` is determined by the ring
homomorphism from `R` to the functions on `V`. -/
lemma Scheme.Opens.toSpecΓ_SpecMap_inj {V : X.Opens} {R : CommRingCat.{u}} {φ φ' : R ⟶ Γ(X, V)} :
    V.toSpecΓ ≫ Spec.map φ = V.toSpecΓ ≫ Spec.map φ' ↔ φ = φ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality_assoc, Scheme.ΓSpecIso_naturality_assoc, cancel_epi,
    cancel_mono] at h'
  exact h'

/-- `Γ(X, V)` as a `Γ(X, U)`-algebra through restriction of functions, for opens `V ≤ U`. -/
noncomputable abbrev Scheme.restrictionAlgebra {V : X.Opens} (hVU : V ≤ U) :
    Algebra Γ(X, U) Γ(X, V) :=
  (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra

/-- The algebra map of `Scheme.restrictionAlgebra` is restriction of functions. -/
theorem Scheme.algebraMap_restrictionAlgebra {V : X.Opens} (hVU : V ≤ U) :
    letI := Scheme.restrictionAlgebra hVU
    algebraMap Γ(X, U) Γ(X, V) = (X.presheaf.map (homOfLE hVU).op).hom :=
  RingHom.algebraMap_toAlgebra _

/-- The algebra map of Mathlib's instance
`AlgebraicGeometry.Scheme.algebra_section_section_basicOpen` is restriction of functions from `U`
to the basic open of `r`. -/
theorem Scheme.algebraMap_section_basicOpen (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(X, X.basicOpen r) =
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom :=
  RingHom.algebraMap_toAlgebra _

/-- **Global sections are determined by their restrictions to the affine opens.** -/
theorem Scheme.eq_of_forall_affineOpens_map_eq (X : Scheme.{u}) {x y : Γ(X, ⊤)}
    (h : ∀ U : X.affineOpens, X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op x =
      X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op y) :
    x = y :=
  (X.existsUnique_gluing_affineOpens (fun U ↦ X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op y)
    fun _ _ hVU ↦ congrArg (· y)
      (congrArg DFunLike.coe (Scheme.presheaf_map_homOfLE_comp (X := X) hVU le_top))).unique h
    fun _ ↦ rfl

/-- If `V` and `W` are disjoint opens of `X`, then `V` is the basic open of some idempotent section
over `V ⊔ W`, namely the one which is `1` on `V` and `0` on `W`. -/
theorem Scheme.exists_basicOpen_eq_of_disjoint (X : Scheme.{u}) {V W : X.Opens}
    (hd : Disjoint V W) : ∃ e : Γ(X, V ⊔ W), IsIdempotentElem e ∧ X.basicOpen e = V := by
  obtain ⟨a, hV, hW⟩ : ∃ a : Γ(X, V ⊔ W),
      X.presheaf.map (homOfLE le_sup_left : V ⟶ V ⊔ W).op a = 1 ∧
      X.presheaf.map (homOfLE le_sup_right : W ⟶ V ⊔ W).op a = 0 :=
    X.sheaf.exists_section_sup_of_disjoint hd 1 0
  have ha : IsIdempotentElem a := by
    refine X.sheaf.eq_of_locally_eq₂ (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl _ _ ?_ ?_
    · rw [Scheme.sheaf_map_apply, Scheme.sheaf_map_apply, map_mul, hV, mul_one]
    · rw [Scheme.sheaf_map_apply, Scheme.sheaf_map_apply, map_mul, hW, mul_zero]
  refine ⟨a, ha, ?_⟩
  have h1 := congrArg X.basicOpen hV
  have h0 := congrArg X.basicOpen hW
  rw [Scheme.basicOpen_res, Scheme.basicOpen_one] at h1
  rw [Scheme.basicOpen_res, Scheme.basicOpen_zero] at h0
  calc X.basicOpen a = (V ⊔ W) ⊓ X.basicOpen a := (inf_eq_right.mpr (X.basicOpen_le a)).symm
    _ = V := by rw [inf_sup_right, h1, h0, sup_bot_eq]

/-- A clopen piece of a scheme is a basic open: if `V` and `W` are complementary opens of `X`,
then `V` is the basic open of some idempotent global function. -/
theorem Scheme.exists_basicOpen_eq_of_isCompl (X : Scheme.{u}) {V W : X.Opens} (h : IsCompl V W) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ X.basicOpen e = V := by
  obtain ⟨a, ha, haV⟩ := X.exists_basicOpen_eq_of_disjoint h.disjoint
  exact ⟨X.presheaf.map (homOfLE h.sup_eq_top.ge).op a, ha.map _, by
    rw [Scheme.basicOpen_res, top_inf_eq, haV]⟩

/-- Global sections of an affine chart `f : Spec R ⟶ Y` are natural in `R`: precomposing `f` with
`Spec.map φ` turns the induced map `Γ(Y, V) ⟶ R` into its composite with `φ`. -/
theorem Scheme.Hom.appLE_ΓSpecIso_hom_naturality {R S : CommRingCat.{u}} (f : Spec R ⟶ Y)
    {q : Spec S ⟶ Y} (φ : R ⟶ S) (h : q = Spec.map φ ≫ f) {V : Y.Opens} (e : ⊤ ≤ f ⁻¹ᵁ V)
    (e' : ⊤ ≤ q ⁻¹ᵁ V) :
    q.appLE V ⊤ e' ≫ (Scheme.ΓSpecIso S).hom =
      (f.appLE V ⊤ e ≫ (Scheme.ΓSpecIso R).hom) ≫ φ := by
  subst h
  -- `Scheme.Hom.appLE_eq_app` at `⊤` applies because `Spec.map φ ⁻¹ᵁ ⊤` is `⊤` by definition.
  have h : (Spec.map φ ≫ f).appLE V ⊤ e' = f.appLE V ⊤ e ≫ (Spec.map φ).appTop :=
    (Scheme.Hom.appLE_comp_appLE (Spec.map φ) f V ⊤ ⊤ e le_top).symm.trans
      (congrArg (f.appLE V ⊤ e ≫ ·) (Scheme.Hom.appLE_eq_app (Spec.map φ) (U := ⊤)))
  rw [h, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]

/-- Restricting the canonical map to the spectrum of global sections to the basic open of a
global section `s` and identifying the spectrum of a localization with the basic open is the map
induced by any ring map out of the localization that extends the restriction of global
sections. -/
lemma Scheme.toSpecΓ_morphismRestrict_comp_basicOpenIsoSpecAway_hom
    (s : Γ(X, ⊤)) (l : Localization.Away s →+* Γ(X, X.basicOpen s))
    (hl : l.comp (algebraMap Γ(X, ⊤) (Localization.Away s)) =
      (X.presheaf.map (homOfLE (le_top : X.basicOpen s ≤ ⊤)).op).hom) :
    (X.isoOfEq (X.toSpecΓ_preimage_basicOpen s)).inv ≫
        X.toSpecΓ ∣_ PrimeSpectrum.basicOpen s ≫
        (basicOpenIsoSpecAway s).hom =
      (X.basicOpen s).toSpecΓ ≫ Spec.map (CommRingCat.ofHom l) := by
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, ⊤) (Localization.Away s))))]
  simp only [Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
  have hrest := congrArg
    (fun e ↦ (X.isoOfEq (X.toSpecΓ_preimage_basicOpen s)).inv ≫ e)
    (morphismRestrict_ι X.toSpecΓ
      (PrimeSpectrum.basicOpen s : (Spec Γ(X, ⊤)).Opens))
  simp only [Scheme.isoOfEq_inv_ι_assoc] at hrest
  refine hrest.trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hl]
  exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top (X.basicOpen s)).symm

/-- If the germ at `y` of a section `t` is nilpotent, then `t` is nilpotent on a neighbourhood
of `y`, so its basic open misses that neighbourhood and `y` is not in the closure of the basic
open of `t`. -/
theorem Scheme.notMem_closure_basicOpen_of_isNilpotent_germ {y : X} (hy : y ∈ U) {t : Γ(X, U)}
    (h : IsNilpotent (X.presheaf.germ U y hy t)) : y ∉ closure (X.basicOpen t : Set X) := by
  obtain ⟨n, hn⟩ := h
  -- Some power `t ^ (n + 1)` restricts to zero on an open neighbourhood `V ⊆ U` of `y`.
  obtain ⟨V, hyV, iVU, _, hV⟩ := X.presheaf.germ_eq y hy hy (t ^ (n + 1)) 0
    (by rw [map_pow, pow_succ, hn, zero_mul, map_zero])
  rw [mem_closure_iff]
  push Not
  -- On `V`, the basic open of `t` agrees with that of the zero section, which is empty.
  refine ⟨V, V.isOpen, hyV, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzV, hz⟩ ↦ ?_⟩
  have : z ∈ X.basicOpen (X.presheaf.map iVU.op (t ^ (n + 1))) := by
    rw [Scheme.basicOpen_res, Scheme.basicOpen_pow _ _ n.succ_pos]
    exact ⟨hzV, hz⟩
  rw [hV, map_zero, Scheme.basicOpen_zero] at this
  simp at this

/-- Two global sections with the same germ at `x` have the same restriction to some open
neighbourhood `V` of `x`, viewed as an open subscheme. -/
theorem Scheme.exists_mem_opens_appTop_eq_of_germ_eq {x : X} {a b : Γ(X, ⊤)}
    (h : X.presheaf.germ ⊤ x trivial a = X.presheaf.germ ⊤ x trivial b) :
    ∃ V : X.Opens, x ∈ V ∧ V.ι.appTop a = V.ι.appTop b := by
  obtain ⟨V, hx, j, k, h⟩ := X.presheaf.germ_eq x trivial trivial a b h
  obtain rfl : j = k := Subsingleton.elim _ _
  refine ⟨V, hx, ?_⟩
  -- Restriction to the open subscheme `V` factors through the restriction map `j`.
  have hj : (homOfLE le_top : Scheme.Opens.ι V ''ᵁ ⊤ ⟶ ⊤) =
      homOfLE (Scheme.Opens.ι_image_top V).le ≫ j :=
    Subsingleton.elim _ _
  rw [Scheme.Opens.ι_appTop, hj, op_comp, Functor.map_comp]
  exact congrArg (X.presheaf.map (homOfLE (Scheme.Opens.ι_image_top V).le).op).hom h

/-- The maps on sections induced by `f` and its section `s` compose to the identity
on any pair of opens on which both maps restrict. -/
lemma Scheme.Hom.appLE_comp_appLE_eq_id_of_comp_eq_id {S : Scheme.{u}} (s : S ⟶ X)
    {f : X ⟶ S} (hs : s ≫ f = 𝟙 S) {W : S.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ W)
    (hsV : W ≤ s ⁻¹ᵁ V) : f.appLE W V e ≫ s.appLE V W hsV = 𝟙 _ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_id_of_eq_id hs _ _

/-- On principal opens, the section map of `Spec.map f` sends a numerator `x` to `f x`.
The section rings use the native structure-sheaf presentation, so their canonical localization
algebra structures agree with those used by `StructureSheaf.comap_basicOpen`. -/
theorem Spec.map_appLE_basicOpen_algebraMap {R S : CommRingCat.{u}} (f : R ⟶ S) (a : R) (b : S)
    (hab : f a = b) (e : PrimeSpectrum.basicOpen b ≤ Spec.map f ⁻¹ᵁ PrimeSpectrum.basicOpen a)
    (x : R) :
    (Spec.map f).appLE (PrimeSpectrum.basicOpen a) (PrimeSpectrum.basicOpen b) e
        (algebraMap R ((Spec.structureSheaf R).obj.obj (Opposite.op (PrimeSpectrum.basicOpen a)))
          x) =
      algebraMap S ((Spec.structureSheaf S).obj.obj (Opposite.op (PrimeSpectrum.basicOpen b)))
        (f x) := by
  subst b
  exact (ConcreteCategory.congr_hom (Spec.map_appLE f e) _).trans
    ((DFunLike.congr_fun (StructureSheaf.comap_basicOpen f.hom a) _).trans
      (IsLocalization.map_eq _ x))

/-- Equal morphisms induce the same maps on sections `Γ(Y, U) ⟶ Γ(X, V)`. Unlike rewriting along
`f = g`, this applies when the proofs of `V ≤ f ⁻¹ᵁ U` and of `V ≤ g ⁻¹ᵁ U` are unrelated. -/
theorem Scheme.Hom.congr_appLE (f : X ⟶ Y) {g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens)
    (hf hg) : f.appLE U V hf = g.appLE U V hg := by
  subst e
  rfl

/-- The section map `Γ(Y, U) ⟶ Γ(X, V)` of a morphism `f : X ⟶ Y` is an isomorphism if `V` is the
inverse image of `U` and the section map `Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ U)` is an isomorphism. -/
theorem Scheme.Hom.isIso_appLE (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens} (h : V = f ⁻¹ᵁ U)
    [IsIso (f.app U)] : IsIso (f.appLE U V h.le) := by
  subst h
  rwa [Scheme.Hom.appLE_eq_app]

/-- A pointwise form of `AlgebraicGeometry.Scheme.Hom.naturality`: pulling back along `f` the
restriction of a section of `Y` is restricting its pullback. -/
theorem Scheme.Hom.app_presheaf_map_apply (f : X ⟶ Y) {U₁ U₂ : Y.Opens} (hU : U₂ ≤ U₁)
    (s : Γ(Y, U₁)) :
    f.app U₂ (Y.presheaf.map (homOfLE hU).op s) =
      X.presheaf.map (homOfLE (f.preimage_mono hU)).op (f.app U₁ s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
  -- Both restriction maps come from the unique morphism `f ⁻¹ᵁ U₂ ⟶ f ⁻¹ᵁ U₁` of opens.
  exact congrArg (X.presheaf.map · (f.app U₁ s)) (Subsingleton.elim _ _)

/-- If `U` and `W` are disjoint opens of `Y` and `f : X ⟶ Y` induces an isomorphism on sections over
`U ⊔ W`, then it induces an isomorphism on sections over `U`. -/
theorem Scheme.Hom.isIso_app_of_disjoint (f : X ⟶ Y) {U W : Y.Opens} (hd : Disjoint U W)
    [IsIso (f.app (U ⊔ W))] : IsIso (f.app U) := by
  have hf := ConcreteCategory.bijective_of_isIso (f.app (U ⊔ W))
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨t, rfl, ht⟩ := Y.sheaf.exists_section_sup_of_disjoint hd s 0
    have h0 : f.app (U ⊔ W) t = 0 := by
      refine X.sheaf.eq_of_locally_eq₂ (homOfLE (f.preimage_mono le_sup_left))
        (homOfLE (f.preimage_mono le_sup_right)) f.preimage_sup.le _ _ ?_ ?_
      · exact (f.app_presheaf_map_apply le_sup_left t).symm.trans (hs.trans (map_zero _).symm)
      · exact (f.app_presheaf_map_apply le_sup_right t).symm.trans
          ((congrArg _ ht).trans ((map_zero _).trans (map_zero _).symm))
    rw [hf.1 (h0.trans (map_zero _).symm), map_zero]
  · obtain ⟨t, rfl, -⟩ := X.sheaf.exists_section_sup_of_disjoint (f.disjoint_preimage hd) b 0
    obtain ⟨r, hr⟩ := hf.2 (X.presheaf.map (homOfLE f.preimage_sup.le).op t)
    refine ⟨Y.presheaf.map (homOfLE le_sup_left).op r, ?_⟩
    rw [f.app_presheaf_map_apply, hr]
    exact congr($(Scheme.presheaf_map_homOfLE_comp (f.preimage_mono le_sup_left)
      f.preimage_sup.le) t)

/-- If `f : X ⟶ Y` induces an isomorphism on global sections, then it induces an isomorphism on
sections over every open `U` of `Y` which is also closed. -/
theorem Scheme.Hom.isIso_app_of_isClosed (f : X ⟶ Y) {U : Y.Opens} (hU : IsClosed (U : Set Y))
    [IsIso f.appTop] : IsIso (f.app U) := by
  let W : Y.Opens := ⟨(U : Set Y)ᶜ, hU.isOpen_compl⟩
  have hd : Disjoint U W := TopologicalSpace.Opens.coe_disjoint.mp disjoint_compl_right
  have hUW : U ⊔ W = ⊤ := TopologicalSpace.Opens.ext (Set.union_compl_self (U : Set Y))
  have : IsIso (f.app (U ⊔ W)) := by rwa [hUW]
  exact f.isIso_app_of_disjoint hd

/-- Let `g : Y ⟶ Z` be a morphism whose underlying map is locally constant, and let `f : X ⟶ Y`
induce an isomorphism on global sections. Then `f` induces an isomorphism on sections over the
inverse image under `g` of every open `U` of `Z`: this inverse image is open and closed. -/
theorem Scheme.Hom.isIso_app_preimage_of_isLocallyConstant (f : X ⟶ Y) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsLocallyConstant g) [IsIso f.appTop] (U : Z.Opens) :
    IsIso (f.app (g ⁻¹ᵁ U)) := by
  refine f.isIso_app_of_isClosed ?_
  rw [← isOpen_compl_iff, Scheme.Hom.coe_preimage, ← Set.preimage_compl]
  exact hg _

/-- If the pullback along `f` of a section `s` of `Y` over `U₁` is the pullback `g^* x` of a
section `x` of `Z`, then so is the pullback of the restriction of `s` to `U₂ ≤ U₁`. -/
theorem Scheme.Hom.app_presheaf_map_eq_appLE (f : X ⟶ Y) {Z : Scheme.{u}} {g : X ⟶ Z}
    {V : Z.Opens} {U₁ U₂ : Y.Opens} (hU : U₂ ≤ U₁) (h₁ : f ⁻¹ᵁ U₁ ≤ g ⁻¹ᵁ V)
    (h₂ : f ⁻¹ᵁ U₂ ≤ g ⁻¹ᵁ V) {x : Γ(Z, V)} {s : Γ(Y, U₁)} (hs : f.app U₁ s = g.appLE V _ h₁ x) :
    f.app U₂ (Y.presheaf.map (homOfLE hU).op s) = g.appLE V _ h₂ x := by
  rw [f.app_presheaf_map_apply, hs, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

/-- Pulling a section of `X` over `U' ≤ U` back to the open subscheme `U` and pushing it forward
again gives back the section. -/
theorem Scheme.Opens.appIso_inv_map_app (U : X.Opens) {U' : X.Opens} (hU' : U' ≤ U)
    (z : Γ(X, U')) :
    ((U.ι.appIso (U.ι ⁻¹ᵁ U')).inv ≫
      X.presheaf.map (homOfLE (U.ι_image_preimage_eq_self hU').ge).op) (U.ι.app U' z) = z := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.app_appIso_inv_assoc]
  -- `AlgebraicGeometry.Scheme.Hom.app_appIso_inv` states its restriction with `homOfLE` between the
  -- underlying sets, which is by definition the one between the opens.
  exact (ConcreteCategory.congr_hom
    ((X.presheaf.map_comp_map_eq _ _ (𝟙 _)).trans (X.presheaf.map_id _)) z)

/-- A section of `Y` over the image of an open `U''` of `U` pulls back along `f` to `g^* x`
exactly when, as a section of `U`, it pulls back along `f ∣_ U` to the pullback of `x` along the
restriction of `g`. -/
theorem Scheme.Hom.morphismRestrict_app_appIso_hom_eq_appLE_iff (f : X ⟶ Y) {Z : Scheme.{u}}
    {g : X ⟶ Z} {U : Y.Opens} {V : Z.Opens} {U'' : U.toScheme.Opens}
    (h : (f ∣_ U) ⁻¹ᵁ U'' ≤ ((f ⁻¹ᵁ U).ι ≫ g) ⁻¹ᵁ V) (x : Γ(Z, V)) (z : Γ(Y, U.ι ''ᵁ U'')) :
    (f ∣_ U).app U'' ((U.ι.appIso U'').hom z) = ((f ⁻¹ᵁ U).ι ≫ g).appLE V _ h x ↔
      f.app (U.ι ''ᵁ U'') z = g.appLE V _ (f.preimage_ι_image_le_of_morphismRestrict h) x := by
  have e := image_morphismRestrict_preimage f U U''
  rw [Scheme.Opens.ι_appIso, morphismRestrict_app', Scheme.Hom.comp_appLE, CommRingCat.comp_apply,
    ← (X.presheaf.map_homOfLE_injective_of_eq e).eq_iff]
  -- `U.ι.appIso U''` is the identity by `AlgebraicGeometry.Scheme.Opens.ι_appIso`. Both sides
  -- restrict sections of `X` from `f ⁻¹ᵁ (U.ι ''ᵁ U'')`: the right-hand side through the sections
  -- of the open subscheme `f ⁻¹ᵁ U`, which are those of `X` over the image.
  change X.presheaf.map (homOfLE e.le).op (f.app _ z) =
    (X.presheaf.map (homOfLE _).op ≫ X.presheaf.map (homOfLE _).op) (g.app V x) ↔ _
  rw [← Functor.map_comp, Scheme.Hom.appLE, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply (X.presheaf.map _), ← Functor.map_comp]
  -- The two composites of restrictions are the same morphism of the thin category of opens.
  rfl

/-- On global sections of open subschemes, the restriction `f.resLE U V e : V ⟶ U` is the section
map `f.appLE U V e`, read through the identifications `Scheme.Opens.topIso`. -/
theorem Scheme.Hom.resLE_appTop_topIso_inv (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) (r : Γ(Y, U)) :
    (f.resLE U V e).appTop (U.topIso.inv r) = V.topIso.inv (f.appLE U V e r) := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.comp_apply,
    CommRingCat.comp_apply, Iso.inv_hom_id_apply]

/-- The structure-sheaf map of a morphism of schemes `f : X ⟶ Y`, as a morphism from the
structure sheaf of `Y` to the direct image of the structure sheaf of `X`. -/
def Scheme.Hom.sheafMap (f : X ⟶ Y) : Y.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj X.sheaf :=
  ⟨f.c⟩

/-- On an open `U`, the structure-sheaf map of `f` is the pullback of sections `f.app U`. -/
@[simp]
theorem Scheme.Hom.sheafMap_app (f : X ⟶ Y) (U : Y.Opens) :
    f.sheafMap.hom.app (Opposite.op U) = f.app U :=
  (rfl)

/-- On an open `U` of `Z`, the direct image along `g : Y ⟶ Z` of the structure-sheaf map of `f` is
the pullback of sections `f.app (g ⁻¹ᵁ U)`. -/
theorem Scheme.Hom.pushforward_map_sheafMap_app (f : X ⟶ Y) {Z : Scheme.{u}} (g : Y ⟶ Z)
    (U : Z.Opens) :
    ((TopCat.Sheaf.pushforward _ g.base).map f.sheafMap).hom.app (Opposite.op U) =
      f.app (g ⁻¹ᵁ U) := by
  rw [TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app']
  exact f.sheafMap_app (g ⁻¹ᵁ U)

/-- Pullback along a restricted morphism commutes with restriction of global sections. -/
lemma appTop_morphismRestrict_homOfLE_apply {Z S : Scheme.{u}} (q : S ⟶ Z) {U V : Z.Opens}
    (h : U ≤ V) (x : Γ(V.toScheme, ⊤)) :
    (q ∣_ U).appTop ((Z.homOfLE h).appTop x) =
      (S.homOfLE (q.preimage_mono h)).appTop ((q ∣_ V).appTop x) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    morphismRestrict_homOfLE q U V h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

end Sections

namespace Scheme.Hom

/-! ### Functions pulled back along a composite -/

variable {T Y Z : Scheme.{u}}

/-- Pulling a function back along `b` and then along `a` is pulling it back along any `c` equal
to `a ≫ b`. -/
theorem appLE_appLE_of_comp_eq {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {V : Y.Opens} {W : T.Opens} (e₁ : V ≤ b ⁻¹ᵁ U)
    (e₂ : W ≤ a ⁻¹ᵁ V) (e₃ : W ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appLE V W e₂ (b.appLE U V e₁ r) = c.appLE U W e₃ r := by
  subst h
  rw [← CommRingCat.comp_apply, appLE_comp_appLE]

/-- Pulling a function back along `b` to all of `Y` and then along `a` is pulling it back along any
`c` equal to `a ≫ b`. -/
theorem appTop_appLE_of_comp_eq {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} (e₁ : ⊤ ≤ b ⁻¹ᵁ U) (e₂ : ⊤ ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appTop (b.appLE U ⊤ e₁ r) = c.appLE U ⊤ e₂ r :=
  -- `appTop` is `app ⊤`, and the preimage of `⊤` is `⊤` by definition
  (ConcreteCategory.congr_hom (appLE_eq_app a (U := ⊤)).symm _).trans
    (appLE_appLE_of_comp_eq h _ _ _ r)

/-- Applying `g.appLE U V` and then `f.appLE V ((f ≫ g) ⁻¹ᵁ U)` to a section is applying
`(f ≫ g).app U`. -/
theorem appLE_appLE_eq_app (f : T ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : (f ≫ g) ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) (x : Γ(Z, U)) :
    f.appLE V ((f ≫ g) ⁻¹ᵁ U) e₂ (g.appLE U V e₁ x) = (f ≫ g).app U x :=
  (appLE_appLE_of_comp_eq rfl e₁ e₂ le_rfl x).trans (by rw [appLE_eq_app])

/-- If `a ≫ b = c`, an open that `c` maps into `U` is mapped into `b⁻¹ U` by `a`. -/
theorem le_preimage_preimage_of_comp_eq {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {W : T.Opens} (e : W ≤ c ⁻¹ᵁ U) : W ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U) := by
  rwa [← comp_preimage, h]

/-- Pulling a function back along `b` and then along `a` is pulling it back along any `c` equal to
`a ≫ b`, over every open that `c` maps into the domain of the function. -/
theorem appLE_app_of_comp_eq {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {W : T.Opens} (e : W ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appLE (b ⁻¹ᵁ U) W (le_preimage_preimage_of_comp_eq h e) (b.app U r) = c.appLE U W e r := by
  rw [app_eq_appLE]
  exact appLE_appLE_of_comp_eq h le_rfl _ e r

/-- If `a ≫ b = c`, the pullback along `b` of a function that `c` pulls back to zero is pulled back
to zero by `a`. -/
theorem app_mem_ker_app_of_comp_eq {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {r : Γ(Z, U)} (hr : r ∈ RingHom.ker (c.app U).hom) :
    b.app U r ∈ RingHom.ker (a.app (b ⁻¹ᵁ U)).hom := by
  subst h
  exact (ConcreteCategory.congr_hom (comp_app a b U) r).symm.trans hr

/-- The restriction to a smaller open of a function that `φ` pulls back to zero is pulled back to
zero by `φ`. -/
theorem map_mem_ker_app (φ : Y ⟶ Z) {U U' : Z.Opens} (k : U' ⟶ U) {r : Γ(Z, U)}
    (hr : r ∈ RingHom.ker (φ.app U).hom) :
    Z.presheaf.map k.op r ∈ RingHom.ker (φ.app U').hom := by
  rw [RingHom.mem_ker] at hr ⊢
  exact (ConcreteCategory.congr_hom (φ.naturality k.op) r).trans
    ((congrArg (Y.presheaf.map _) hr).trans (map_zero (Y.presheaf.map _).hom))

/-- For an open `V` equal to `φ⁻¹ U`, the maps `φ.appLE U V` and `φ.app U` have the same kernel. -/
theorem ker_appLE_of_eq (φ : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} (hV : V = φ ⁻¹ᵁ U) :
    RingHom.ker (φ.appLE U V hV.le).hom = RingHom.ker (φ.app U).hom := by
  subst hV
  rw [app_eq_appLE]

end Scheme.Hom

end AlgebraicGeometry

/-! ### Commutative and cartesian squares of schemes -/

namespace CategoryTheory

open AlgebraicGeometry

/-- Containment on the bases of a commutative square induces containment on inverse images. -/
lemma CommSq.preimage_le_preimage_of_le {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (H : CommSq g' f' f g) {U : Y.Opens} {V : Y'.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U :=
  inf_eq_right.mp (Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w hVU).symm

/-- Restricting a cartesian square `g' ≫ f = f' ≫ g` of schemes over an open `U` of the base `Y`
and an open `V ≤ g⁻¹ U` of `Y'` gives a cartesian square whose vertical maps are the restrictions
`f' ∣_ V` and `f ∣_ U`. -/
lemma IsPullback.restrictTarget {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (H : IsPullback g' f' f g) {U : Y.Opens} {V : Y'.Opens} (hVU : V ≤ g ⁻¹ᵁ U) :
    IsPullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) (H.toCommSq.preimage_le_preimage_of_le hVU))
      (f' ∣_ V) (f ∣_ U) (g.resLE U V hVU) := by
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using Scheme.Hom.isPullback_resLE H hVU le_rfl
    (Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w hVU)

/-- The two paths around a commutative square of schemes give the same inverse image of
an open of the target. -/
theorem CommSq.preimage_preimage_eq {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : CommSq i j f g) (U : Z.Opens) : i ⁻¹ᵁ f ⁻¹ᵁ U = j ⁻¹ᵁ g ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]

/-- The two paths around a commutative square induce the same map between
sections on any compatible choices of opens. -/
theorem CommSq.appLE_comp_appLE_eq {P Q S T : Scheme.{u}} {a : P ⟶ Q} {b : Q ⟶ T} {c : P ⟶ S}
    {d : S ⟶ T} (h : CommSq a c b d) (U : T.Opens) (V : Q.Opens) (V' : S.Opens) (L : P.Opens)
    (ha hb hc hd) :
    b.appLE U V hb ≫ a.appLE V L ha = d.appLE U V' hd ≫ c.appLE V' L hc := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact Scheme.Hom.congr_appLE _ h.w _ _ _ _

/-- The two paths around a commutative square give the same pullback of sections, with
`appLE` presenting the second composite on the first path's inverse-image open. -/
theorem CommSq.app_comp_app_eq_app_comp_appLE {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : CommSq i j f g) (U : Z.Opens) :
    f.app U ≫ i.app (f ⁻¹ᵁ U) =
      g.app U ≫ j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    h.appLE_comp_appLE_eq U (f ⁻¹ᵁ U) (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U)
      le_rfl le_rfl (h.preimage_preimage_eq U).le le_rfl

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The structure-sheaf map along the right edge of a commutative square, pushed to its
bottom vertex and transported to the double pushforward along the left path. -/
noncomputable def CommSq.rightSheafMap (h : CommSq i j f g) :
    (TopCat.Sheaf.pushforward _ g.base).obj Y.sheaf ⟶
      (TopCat.Sheaf.pushforward _ f.base).obj
        ((TopCat.Sheaf.pushforward _ i.base).obj W.sheaf) :=
  (TopCat.Sheaf.pushforward _ g.base).map j.sheafMap ≫
    ⟨(TopCat.Presheaf.Pushforward.comp j.base g.base W.presheaf).inv ≫
      (TopCat.Presheaf.pushforwardEq
        (Scheme.Hom.base_comp_base_eq_base_comp_base h.w.symm) W.presheaf).hom ≫
      (TopCat.Presheaf.Pushforward.comp i.base f.base W.presheaf).hom⟩

/-- The transported structure-sheaf map on an open is the pullback on sections along the
right edge, restricted to the inverse image along the left path. -/
@[simp]
theorem CommSq.rightSheafMap_app (h : CommSq i j f g) (U : Z.Opens) :
    h.rightSheafMap.hom.app (Opposite.op U) =
      j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le := by
  have htrans : ((TopCat.Presheaf.Pushforward.comp j.base g.base W.presheaf).inv ≫
      (TopCat.Presheaf.pushforwardEq
        (Scheme.Hom.base_comp_base_eq_base_comp_base h.w.symm) W.presheaf).hom ≫
      (TopCat.Presheaf.Pushforward.comp i.base f.base W.presheaf).hom).app (Opposite.op U) =
      W.presheaf.map (homOfLE (h.preimage_preimage_eq U).le).op := by
    simp only [NatTrans.comp_app, TopCat.Presheaf.Pushforward.comp_inv_app,
      TopCat.Presheaf.pushforwardEq_hom_app, TopCat.Presheaf.Pushforward.comp_hom_app]
    -- The outer factors are identities of `Γ(W, _)`, whose object is written there as a value of a
    -- pushforward presheaf; the middle factor is the restriction between equal opens of `W`.
    exact (Category.id_comp _).trans ((Category.comp_id _).trans
      (congrArg W.presheaf.map (Subsingleton.elim _ _)))
  rw [CommSq.rightSheafMap, TopCat.Sheaf.comp_app, Scheme.Hom.pushforward_map_sheafMap_app,
    Scheme.Hom.appLE]
  exact congrArg (j.app (g ⁻¹ᵁ U) ≫ ·) htrans

/-- The structure-sheaf maps around a commutative square of schemes, as maps of sheaves on its
bottom vertex, form a commutative square: the left path is `f.sheafMap` followed by the direct
image of `i.sheafMap`, and the right path is `g.sheafMap` followed by `h.rightSheafMap`. -/
theorem CommSq.sheafMap_comp_map_sheafMap (h : CommSq i j f g) :
    f.sheafMap ≫ (TopCat.Sheaf.pushforward _ f.base).map i.sheafMap =
      g.sheafMap ≫ h.rightSheafMap := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
  induction U with | op U => ?_
  simp only [TopCat.Sheaf.comp_app, Scheme.Hom.sheafMap_app,
    Scheme.Hom.pushforward_map_sheafMap_app, rightSheafMap_app]
  exact h.app_comp_app_eq_app_comp_appLE U

/-- The section square of a commutative square of schemes over an open `U` of `Z`, written with
`Scheme.Hom.appLE` for opens equal to `U` and to its inverse images, is a pullback exactly when the
square written with `Scheme.Hom.app` is. -/
theorem CommSq.isPullback_appLE_iff (h : CommSq i j f g) {U U' : Z.Opens} {U₁ : X.Opens}
    {U₂ : Y.Opens} {U₀ : W.Opens} (hU : U' = U) (h₁ : U₁ = f ⁻¹ᵁ U) (h₂ : U₂ = g ⁻¹ᵁ U)
    (h₀ : U₀ = i ⁻¹ᵁ f ⁻¹ᵁ U) :
    IsPullback (f.appLE U' U₁ (by subst hU h₁; exact le_rfl))
        (g.appLE U' U₂ (by subst hU h₂; exact le_rfl))
        (i.appLE U₁ U₀ (by subst h₁ h₀; exact le_rfl))
        (j.appLE U₂ U₀ (by subst h₂ h₀; exact (h.preimage_preimage_eq U).le)) ↔
      IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
        (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) := by
  subst hU h₁ h₂ h₀
  simp only [Scheme.Hom.app_eq_appLE]

/-- **Section squares are pullbacks once they are on a basis.** For a commutative square of
schemes, if the square of section rings over each open of a basis of `Z` and its inverse images
is a pullback, then so is the square over every open of `Z`. -/
theorem CommSq.isPullback_app_of_isBasis (h : CommSq i j f g) {ι : Type*} {B : ι → Z.Opens}
    (hB : Opens.IsBasis (Set.range B))
    (hsec : ∀ k, IsPullback (f.app (B k)) (g.app (B k)) (i.app (f ⁻¹ᵁ B k))
      (j.appLE (g ⁻¹ᵁ B k) (i ⁻¹ᵁ f ⁻¹ᵁ B k) (h.preimage_preimage_eq (B k)).le))
    (U : Z.Opens) :
    IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) := by
  -- The section squares are the components of one square of sheaves on `Z`.
  have hsq := TopCat.Sheaf.isPullback_of_isBasis h.sheafMap_comp_map_sheafMap hB fun k ↦ by
    simp only [Scheme.Hom.sheafMap_app, Scheme.Hom.pushforward_map_sheafMap_app, rightSheafMap_app]
    exact hsec k
  rw [← f.sheafMap_app U, ← g.sheafMap_app U, ← i.pushforward_map_sheafMap_app f U,
    ← h.rightSheafMap_app]
  -- `TopCat.Sheaf.forget` sends a morphism of sheaves `α` to `α.hom`, so its image of the square
  -- has these components.
  exact (hsq.map (TopCat.Sheaf.forget CommRingCat _)).app (Opposite.op U)

/-- The restrictions of a commutative square of schemes over an open `U` of `Z` form a
commutative square. -/
theorem CommSq.restrict (h : CommSq i j f g) (U : Z.Opens) :
    CommSq (i ∣_ f ⁻¹ᵁ U) (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)
      (f ∣_ U) (g ∣_ U) where
  w := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      Scheme.Hom.resLE_comp_ι_assoc, h.w]

/-- For an open `V` of the open subscheme `U` of `Z`, the section square over `V` of the
restriction `CategoryTheory.CommSq.restrict` of a commutative square over `U` is a pullback exactly
when the section square of the original square over the image `U'` of `V` in `Z` is. -/
theorem CommSq.isPullback_app_restrict_iff (h : CommSq i j f g) (U : Z.Opens)
    {V : U.toScheme.Opens} {U' : Z.Opens} (hV : U.ι ''ᵁ V = U') :
    IsPullback ((f ∣_ U).app V) ((g ∣_ U).app V) ((i ∣_ f ⁻¹ᵁ U).app ((f ∣_ U) ⁻¹ᵁ V))
        ((j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).appLE
          ((g ∣_ U) ⁻¹ᵁ V) ((i ∣_ f ⁻¹ᵁ U) ⁻¹ᵁ (f ∣_ U) ⁻¹ᵁ V)
          ((h.restrict U).preimage_preimage_eq V).le) ↔
      IsPullback (f.app U') (g.app U') (i.app (f ⁻¹ᵁ U'))
        (j.appLE (g ⁻¹ᵁ U') (i ⁻¹ᵁ f ⁻¹ᵁ U') (h.preimage_preimage_eq U').le) := by
  simp only [morphismRestrict_app', Scheme.Hom.resLE_appLE]
  refine h.isPullback_appLE_iff hV ?_ ?_ ?_
  · rw [image_morphismRestrict_preimage, hV]
  · rw [image_morphismRestrict_preimage, hV]
  · rw [image_morphismRestrict_preimage, image_morphismRestrict_preimage, hV]

/-- The global-sections square of the restriction of a commutative square over an open `U` is a
pullback if and only if the section square over `U` is. -/
theorem CommSq.isPullback_appTop_restrict_iff (h : CommSq i j f g) (U : Z.Opens) :
    IsPullback (f ∣_ U).appTop (g ∣_ U).appTop (i ∣_ f ⁻¹ᵁ U).appTop
        (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).appTop ↔
      IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
        (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le) := by
  simpa only [Scheme.Hom.appTop, Scheme.Hom.preimage_top,
    Scheme.Hom.app_eq_appLE (j.resLE _ _ _)] using
    h.isPullback_app_restrict_iff U (V := ⊤) (U' := U) (by simp)

end CategoryTheory

/-! ### Preimage squares and irreducible components as open subschemes -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- In a commutative square `g' ≫ f = f' ≫ g` of schemes, the two sides of the square have the
same preimages of opens of the base `S`. -/
theorem preimage_preimage_eq_of_comp_eq {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (h : g' ≫ f = f' ≫ g) (V : S.Opens) :
    f' ⁻¹ᵁ g ⁻¹ᵁ V = g' ⁻¹ᵁ f ⁻¹ᵁ V :=
  (CommSq.mk h).preimage_preimage_eq V |>.symm

/-- In a commutative square `g' ≫ f = f' ≫ g` of schemes, taking preimages of opens of the base
`S` along the two sides of the square gives isomorphic functors. -/
noncomputable def preimageSquareIso {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (h : g' ≫ f = f' ≫ g) :
    (Opens.map f.base).op ⋙ (Opens.map g'.base).op ≅
      (Opens.map g.base).op ⋙ (Opens.map f'.base).op :=
  NatIso.ofComponents (fun U ↦ eqToIso (congrArg op
    (preimage_preimage_eq_of_comp_eq h U.unop).symm)) (fun _ ↦ Subsingleton.elim _ _)

/-- The components of `preimageSquareIso` are the identifications of the two preimages. -/
@[simp]
lemma preimageSquareIso_hom_app {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (h : g' ≫ f = f' ≫ g) (U : S.Opensᵒᵖ) :
    (preimageSquareIso h).hom.app U =
      eqToHom (congrArg op (preimage_preimage_eq_of_comp_eq h U.unop).symm) :=
  (rfl)

/-- If `i` is surjective and `i ≫ b = a`, an open whose preimage under `i` lies in `a ⁻¹ᵁ V` lies in
`b ⁻¹ᵁ V`. -/
theorem le_preimage_of_preimage_le_of_comp_eq {X T T' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X}
    {b : T' ⟶ X} (hb : i ≫ b = a) [Surjective i] {V : X.Opens} {U : T'.Opens}
    (h : i ⁻¹ᵁ U ≤ a ⁻¹ᵁ V) : U ≤ b ⁻¹ᵁ V := by
  intro x hx
  obtain ⟨t, rfl⟩ := i.surjective x
  subst hb
  exact h hx

/-- An irreducible component as an open subscheme of a scheme whose irreducible components are
open. -/
def irreducibleComponentAsOpen {Z : Scheme.{u}} (hOpen : ∀ c ∈ irreducibleComponents Z, IsOpen c)
    (c : irreducibleComponents Z.carrier) : Z.Opens :=
  ⟨c, hOpen c c.property⟩

/-- The underlying set of a component open is the given irreducible component. -/
@[simp] theorem coe_irreducibleComponentAsOpen {Z : Scheme.{u}}
    (hOpen : ∀ c ∈ irreducibleComponents Z, IsOpen c)
    (c : irreducibleComponents Z.carrier) : (irreducibleComponentAsOpen hOpen c : Set Z) = c :=
  (rfl)

/-- A point belongs to a component open exactly when it belongs to its underlying component. -/
@[simp] theorem mem_irreducibleComponentAsOpen {Z : Scheme.{u}}
    (hOpen : ∀ c ∈ irreducibleComponents Z, IsOpen c)
    (c : irreducibleComponents Z.carrier) {x : Z} :
    x ∈ irreducibleComponentAsOpen hOpen c ↔ x ∈ (c : Set Z) :=
  Iff.rfl

/-- If the irreducible components of a scheme are open, the component opens cover the scheme. -/
theorem iSup_irreducibleComponentAsOpen_eq_top {Z : Scheme.{u}}
    (hOpen : ∀ c ∈ irreducibleComponents Z, IsOpen c) :
    ⨆ c, irreducibleComponentAsOpen hOpen c = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    ⟨irreducibleComponentOf x, (mem_irreducibleComponentAsOpen hOpen _).mpr
      (mem_irreducibleComponentOf x)⟩

/-- If the irreducible components of a scheme are open, distinct component opens are disjoint. -/
theorem pairwise_disjoint_irreducibleComponentAsOpen {Z : Scheme.{u}}
    (hOpen : ∀ c ∈ irreducibleComponents Z, IsOpen c) :
    Pairwise (Function.onFun Disjoint (irreducibleComponentAsOpen hOpen)) := by
  intro v w hvw
  apply TopologicalSpace.Opens.coe_disjoint.mp
  rw [coe_irreducibleComponentAsOpen, coe_irreducibleComponentAsOpen]
  exact pairwiseDisjoint_irreducibleComponents_of_isOpen hOpen v.property w.property
    (Subtype.coe_ne_coe.mpr hvw)

/-- If the irreducible components of a scheme are open, the open subscheme on each of them is
irreducible. -/
theorem irreducibleSpace_irreducibleComponentAsOpen {Z : Scheme.{u}}
    (hOpen : ∀ c ∈ irreducibleComponents Z, IsOpen c) (c : irreducibleComponents Z.carrier) :
    IrreducibleSpace (irreducibleComponentAsOpen hOpen c) :=
  Subtype.irreducibleSpace ((coe_irreducibleComponentAsOpen hOpen c).symm ▸ c.property.1)

end TauCeti.AlgebraicGeometry
