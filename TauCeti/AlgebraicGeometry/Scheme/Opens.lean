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
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.CategoryTheory.Thin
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
* `TauCeti.AlgebraicGeometry.irreducibleComponentAsOpen`: in a scheme whose irreducible components
  are open, the open subscheme on a component. These opens cover the scheme, are pairwise disjoint
  and irreducible (`TauCeti.AlgebraicGeometry.iSup_irreducibleComponentAsOpen_eq_top`,
  `TauCeti.AlgebraicGeometry.pairwise_disjoint_irreducibleComponentAsOpen` and
  `TauCeti.AlgebraicGeometry.irreducibleSpace_irreducibleComponentAsOpen`).
* `AlgebraicGeometry.IsAffineOpen.presheaf_map_fromSpec_appIso_hom` identifies restriction of
  structure-sheaf sections along the affine chart `Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Hom.disjoint_preimage` and
  `AlgebraicGeometry.Scheme.Hom.pairwise_disjoint_preimage`: inverse images of (pairwise) disjoint
  opens are (pairwise) disjoint.
* `AlgebraicGeometry.Scheme.Hom.preimage_finset_inf` and
  `AlgebraicGeometry.Scheme.Hom.preimage_finite_product`: inverse images commute with finite
  intersections, written as `Finset.inf` or as finite products of opens.
* `AlgebraicGeometry.Scheme.Hom.isAffineOpen_finset_inf_preimage`: along an affine morphism, the
  inverse images of a family of opens with affine nonempty finite intersections, such as the covers
  used to compute cohomology by Čech complexes, again have affine nonempty finite intersections.
* `AlgebraicGeometry.Scheme.Opens.isAffineOpen_ι_preimage_iff`: the inverse image of `V` in an
  open subscheme `U` is affine exactly when `V ⊓ U` is.
* `AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_of_le`: the inverse image of an open
  with affine inclusion is affine if it lies in an affine open of the source.
* `AlgebraicGeometry.Scheme.Hom.iSup_affineOpens_le_preimage_eq_top`: the affine opens of `X`
  which a morphism `X ⟶ Y` maps into an affine open of `Y` cover `X`.
* `AlgebraicGeometry.Scheme.toSpecΓ_morphismRestrict_comp_basicOpenIsoSpecAway_hom`:
  restricting `toSpecΓ` to the basic open of a global section, as the map induced by a ring map out
  of the localization extending the restriction.
* `AlgebraicGeometry.Scheme.Hom.appLE_eq_id_of_eq_id` identifies the restriction maps of a scheme
  endomorphism equal to the identity.
* `AlgebraicGeometry.Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq`: in a commutative square, the
  preimage under `f'` of an open of the base lying over `W` lies in the preimage under `g'` of
  `f⁻¹ W`.
* `CategoryTheory.IsPullback.restrictTarget`: restricting a cartesian square of schemes over
  opens of the two bases gives a cartesian square of restrictions.
* `TauCeti.AlgebraicGeometry.preimage_preimage_eq_of_comp_eq` and
  `TauCeti.AlgebraicGeometry.preimageSquareIso`: the two sides of a commutative square of schemes
  have the same preimages of opens of the base.
* `AlgebraicGeometry.Scheme.forall_affineOpens_map_of_le`: a condition on the restrictions of a
  section over `V` to all affine opens inside `V` is inherited by its restriction to any smaller
  open.
* `AlgebraicGeometry.Scheme.Opens.isoOfLE_inv_preimage_ι`: for opens `U' ≤ U`, the inclusion
  `U' ⟶ U` factors through the inverse image of `U'` in the open subscheme `U`.
* `AlgebraicGeometry.Scheme.Opens.le_iSup_affineOpens`: every open is covered by the affine opens
  contained in it.
* `AlgebraicGeometry.Scheme.existsUnique_gluing_affineOpens`: sections over the affine opens,
  compatible with restriction, glue to a unique global section.
* `AlgebraicGeometry.Scheme.eq_of_forall_affineOpens_map_eq`: global sections are determined by
  their restrictions to the affine opens, and
  `AlgebraicGeometry.Scheme.presheaf_map_homOfLE_comp` composes restriction homomorphisms.
* `AlgebraicGeometry.Scheme.sheaf_map_apply`: restriction in `X.sheaf` is that in `X.presheaf`.
* `AlgebraicGeometry.Scheme.isUnit_res_of_le_basicOpen`: a section restricts to a unit on any
  open contained in its basic open, and `AlgebraicGeometry.Scheme.isUnit_basicOpen_ι_appTop`: a
  global function pulls back to a unit on the open subscheme where it is invertible.
* `AlgebraicGeometry.Scheme.Opens.toSpecΓ_SpecMap_inj`: a morphism from an open subscheme to
  `Spec R` is determined by the ring homomorphism from `R` to its functions.
* `AlgebraicGeometry.Scheme.restrictionAlgebra`: for opens `V ≤ U`, `Γ(X, V)` as a
  `Γ(X, U)`-algebra through restriction of functions.
* `AlgebraicGeometry.Scheme.algebraMap_section_basicOpen`: the algebra map from `Γ(X, U)` to the
  sections over a basic open is restriction of functions.
* `AlgebraicGeometry.Scheme.exists_finite_affineOpens_cover`: a quasi-compact open is covered by
  finitely many affine opens contained in it, in the form used by sheaf gluing.
* `AlgebraicGeometry.IsAffineOpen.fromSpec_appLE_self` and
  `AlgebraicGeometry.Scheme.Hom.appLE_ΓSpecIso_hom_naturality` compute the global sections of
  affine charts `Spec R ⟶ X` and their precomposites with `Spec.map φ`.
* `AlgebraicGeometry.Spec.map_appLE_basicOpen_algebraMap`: the section map of a spectral
  morphism on principal opens sends a numerator to its ring-map image.
* `CategoryTheory.CommSq.appLE_comp_appLE_eq`: restriction along either path of a
  commutative square gives the same map for compatible opens.
* `AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq`: composing maps `appLE` of `b` and `a`
  gives the map `appLE` of any `c` equal to `a ≫ b`;
  `AlgebraicGeometry.Scheme.Hom.appLE_app_of_comp_eq` is the case of the full preimage under `b`,
  and `AlgebraicGeometry.Scheme.Hom.appLE_appLE_eq_app` the case with value `(a ≫ b).app`.
* `AlgebraicGeometry.Scheme.Hom.app_mem_ker_app_of_comp_eq` and
  `AlgebraicGeometry.Scheme.Hom.map_mem_ker_app`: functions that pull back to zero are stable under
  pullback and under restriction.
* `AlgebraicGeometry.Scheme.Hom.congr_appLE`: equal scheme morphisms induce equal section maps.
* `AlgebraicGeometry.Scheme.Hom.isIso_appLE`: the section map to an open equal to the inverse
  image is an isomorphism if the section map to the inverse image is.
* `AlgebraicGeometry.Scheme.Hom.isIso_app_of_disjoint`: for disjoint opens `U` and `W`, a
  morphism that is an isomorphism on the sections over `U ⊔ W` is one on the sections over `U`.
* `AlgebraicGeometry.Scheme.Hom.isIso_app_of_isClosed` and
  `AlgebraicGeometry.Scheme.Hom.isIso_app_preimage_of_isLocallyConstant`: a morphism that is an
  isomorphism on global sections is one on the sections over every open and closed subset of the
  target, for instance over the inverse image of an open under a locally constant morphism.
* `AlgebraicGeometry.Scheme.Hom.resLE_appTop_topIso_inv`: on global sections, the restriction
  `f.resLE U V e` of a morphism to open subschemes is the section map `f.appLE U V e`.
* `AlgebraicGeometry.Scheme.Opens.inf_preimage_eq_ι_image`: the part of `f ⁻¹ᵁ V` in an open `U`
  is the image of the preimage of `V` under the restriction of `f` to `U`.
* `AlgebraicGeometry.Scheme.Hom.compactSpace_of_isCompact_opensRange`,
  `AlgebraicGeometry.Scheme.Hom.isAffine_of_isAffineOpen_opensRange` and
  `AlgebraicGeometry.Scheme.Hom.preimage_eq_top_of_opensRange_le`: an open immersion with
  quasi-compact, respectively affine, image has quasi-compact, respectively affine, source, and
  pulls back an open containing its image to the whole source.
* `AlgebraicGeometry.Scheme.opensRange_homOfLE_sup_eq_top`: if `T ≤ V ⊔ W` for opens
  `V, W ≤ T`, the inclusions of `V` and `W` into `T` cover `T`.
* `CategoryTheory.CommSq.preimage_preimage_eq` and
  `CategoryTheory.CommSq.app_comp_app_eq_app_comp_appLE`: the two paths around a commutative
  square induce equal inverse images and equal section maps.
* `CategoryTheory.CommSq.rightSheafMap` and `CategoryTheory.CommSq.rightSheafMap_app`: the
  transported structure-sheaf map across an arbitrary commutative square and its components.
* `AlgebraicGeometry.Scheme.Hom.sheafMap` and
  `CategoryTheory.CommSq.sheafMap_comp_map_sheafMap`: the structure-sheaf map of a morphism of
  schemes as a map of sheaves, and the commutative square of sheaves around a commutative square
  of schemes whose components are its section squares.
* `CategoryTheory.CommSq.isPullback_app_of_isBasis`: for a commutative square of schemes, the
  section squares over all opens of the bottom vertex are pullbacks once those over a basis of
  opens are; `CategoryTheory.CommSq.isPullback_appLE_iff` restates a section square with opens
  equal to the inverse images.
* `CategoryTheory.CommSq.restrict` and `CategoryTheory.CommSq.isPullback_app_restrict_iff`: a
  commutative square of schemes restricts to a commutative square over an open of its bottom
  vertex, whose section squares are those of the original square.
* `AlgebraicGeometry.Scheme.Hom.base_comp_base_eq_base_comp_base` and
  `AlgebraicGeometry.Scheme.Hom.mem_range_preimage_ι`: equal composites of schemes have equal
  composites of underlying maps, and the open subscheme `f ⁻¹ᵁ U` is the set of points `f` maps
  into `U`.
* `AlgebraicGeometry.IsAffineOpen.span_restrict_basicOpen_le_eq_top`: for affine opens `V ≤ U`,
  the restrictions of the functions on `U` whose basic open lies in `V` generate the unit ideal of
  `Γ(X, V)`.
* `AlgebraicGeometry.IsAffineOpen.exists_finset_sup_basicOpen_eq`: a quasi-compact open inside an
  affine open `U` is a finite union of basic opens of `U` contained in it.
* `AlgebraicGeometry.Scheme.Opens.exists_fin_iSup_basicOpen_eq_of_isCompact`: a quasi-compact open
  of `Spec A` is the union of the basic opens of finitely many elements of `A`.
* `AlgebraicGeometry.Scheme.inf_mem_range_basicOpen` and
  `AlgebraicGeometry.IsAffineOpen.exists_mem_range_basicOpen_le_sup`: the basic opens of `U` are
  closed under intersections, and for `U` affine, a basic open covered by a basic open `A` and
  finitely many basic opens `V i` is covered by `A` and one basic open inside the union of the
  `V i`.
* `AlgebraicGeometry.IsAffineOpen.isAffineHom_ι`: an affine open in a scheme with affine
  diagonal has affine inclusion.
* `AlgebraicGeometry.Scheme.exists_basicOpen_eq_of_isCompl`: an open and closed subset of a
  scheme is the basic open of a global function, namely the one that is `1` on it and `0` on its
  complement.
* `AlgebraicGeometry.IsAffineOpen.finset_inf`: on a scheme with affine diagonal, nonempty finite
  intersections of affine opens are affine.
* `AlgebraicGeometry.Scheme.exists_finite_linearOrder_cover_isAffineOpen_inf`: a quasi-compact
  scheme with affine diagonal has a finite ordered open cover with affine finite intersections.
* `AlgebraicGeometry.Scheme.OpenCover.dense_of_forall_dense_subset`: a subset of a scheme is dense
  if its preimage in every chart of an open cover contains a dense subset.
* `AlgebraicGeometry.Scheme.Hom.top_le_preimage` and
  `AlgebraicGeometry.Scheme.Hom.basicOpen_appLE_eq_bot`: if a morphism `f` maps every point to `x`,
  every open neighbourhood of `x` pulls back to the whole source, and a section whose basic open
  misses `x` pulls back to a global section with empty basic open.
* `AlgebraicGeometry.Scheme.Hom.exists_comp_ι_eq_of_preimage_eq_top`,
  `AlgebraicGeometry.Scheme.Hom.preimage_eq_top_of_comp_of_surjective` and
  `AlgebraicGeometry.Scheme.Hom.exists_comp_ι_eq_of_comp_eq_comp_ι`: a morphism whose preimage
  of an open `U` is everything factors through the open subscheme `U`, and this can be tested
  after composition with a surjective morphism.
* `TauCeti.AlgebraicGeometry.le_preimage_of_preimage_le_of_comp_eq`: whether an open lies in the
  preimage of another one can be tested after pulling back along a surjective morphism.
* `AlgebraicGeometry.Scheme.notMem_closure_basicOpen_of_isNilpotent_germ`: a section with
  nilpotent germ at `y` has basic open whose closure misses `y`.
* `AlgebraicGeometry.Scheme.exists_mem_opens_appTop_eq_of_germ_eq`: two global sections with the
  same germ at `x` have the same restriction to some open neighbourhood of `x`.
-/

open TopologicalSpace AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

public section

open _root_.CategoryTheory Opposite

noncomputable section

variable {X : Scheme.{u}} {U : X.Opens}

/-- Pullback along an inclusion of open subschemes restricts the corresponding ambient
structure-sheaf section. -/
theorem _root_.AlgebraicGeometry.Scheme.homOfLE_appTop_topIso_inv
    {U V : X.Opens} (h : U ≤ V) (a : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv a) =
      U.topIso.inv (X.presheaf.map (homOfLE h).op a) := by
  simp only [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv]
  exact X.presheaf.map_map_apply_eq_map_map_apply _ _ _ _ a

/-- The preimages of two opens covering the target cover the source. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.preimage_sup_eq_top {Y : Scheme.{u}}
    (f : X ⟶ Y) {U V : Y.Opens} (hUV : U ⊔ V = ⊤) :
    f ⁻¹ᵁ U ⊔ f ⁻¹ᵁ V = ⊤ := by
  rw [← f.preimage_sup, hUV, f.preimage_top]

/-- A scheme covered by two affine opens with quasi-compact intersection is quasi-separated. -/
theorem _root_.AlgebraicGeometry.Scheme.quasiSeparatedSpace_of_two_affine_opens
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsCompact ((U : Set X) ∩ V)) (hUV : U ⊔ V = ⊤) : QuasiSeparatedSpace X := by
  let W (b : Bool) : X.Opens := cond b U V
  refine _root_.AlgebraicGeometry.Scheme.quasiSeparatedSpace_of_isOpenCover W (.mk ?_) ?_ ?_
  · simpa [iSup_bool_eq, W] using hUV
  · intro i
    cases i
    · exact hV
    · exact hU
  · intro i j
    cases i <;> cases j
    · simpa [W] using hV.isCompact
    · simpa [W, Set.inter_comm] using hInter
    · exact hInter
    · simpa [W] using hU.isCompact

/-- An affine morphism pulls a cover by two affine opens back to such a cover. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_two_affine_opens_of_isAffineHom
    {Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (h : ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  exact ⟨f ⁻¹ᵁ U, f ⁻¹ᵁ V, hU.preimage f, hV.preimage f, f.preimage_sup_eq_top hUV⟩

/-- Preimages of disjoint opens are disjoint. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.disjoint_preimage {Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} (hUV : Disjoint U V) : Disjoint (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) := by
  rw [disjoint_iff, ← f.preimage_inf, disjoint_iff.mp hUV, f.preimage_bot]

open scoped Function in
/-- Preimages of pairwise disjoint opens are pairwise disjoint. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pairwise_disjoint_preimage {Y : Scheme.{u}}
    (f : X ⟶ Y) {ι : Type*} {U : ι → Y.Opens} (hU : Pairwise (Disjoint on U)) :
    Pairwise (Disjoint on fun i ↦ f ⁻¹ᵁ U i) :=
  fun _ _ hij ↦ f.disjoint_preimage (hU hij)

/-- Taking inverse images under a morphism of schemes commutes with finite intersections. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.preimage_finset_inf {Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type*} (s : Finset ι) (U : ι → Y.Opens) :
    f ⁻¹ᵁ s.inf U = s.inf fun i ↦ f ⁻¹ᵁ U i :=
  Finset.apply_inf_eq_inf_comp (f ⁻¹ᵁ ·) (fun _ _ ↦ rfl) rfl

open Limits in
/-- Taking inverse images under a morphism of schemes commutes with finite products of opens,
which are their intersections. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.preimage_finite_product {Y : Scheme.{u}} (f : X ⟶ Y)
    {J : Type*} [Finite J] (U : J → Y.Opens) :
    f ⁻¹ᵁ ∏ᶜ U = ∏ᶜ fun j ↦ f ⁻¹ᵁ U j := by
  have := Fintype.ofFinite J
  rw [CompleteLattice.finite_product_eq_finset_univ_inf, f.preimage_finset_inf,
    CompleteLattice.finite_product_eq_finset_univ_inf]

/-- Along an affine morphism, the inverse images of a family of opens whose nonempty finite
intersections are affine again have affine nonempty finite intersections. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.isAffineOpen_finset_inf_preimage {Y : Scheme.{u}}
    (f : X ⟶ Y) [IsAffineHom f] {ι : Type*} {U : ι → Y.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (s : Finset ι) (hs : s.Nonempty) :
    IsAffineOpen (s.inf fun i ↦ f ⁻¹ᵁ U i) :=
  f.preimage_finset_inf s U ▸ (hU s hs).preimage f

/-- For a morphism `f : X ⟶ Y`, the affine opens of `X` which `f` maps into an affine open of `Y`
cover `X`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.iSup_affineOpens_le_preimage_eq_top {Y : Scheme.{u}}
    (f : X ⟶ Y) :
    ⨆ V : {V : X.affineOpens // ∃ U : Y.affineOpens, V.val ≤ f ⁻¹ᵁ U.val}, V.val.val = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).is_open'
  exact Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩

/-- The inverse image of an open `V` under the inclusion of an open `U` is affine exactly when the
intersection `V ⊓ U` is. -/
lemma _root_.AlgebraicGeometry.Scheme.Opens.isAffineOpen_ι_preimage_iff (U V : X.Opens) :
    IsAffineOpen (U.ι ⁻¹ᵁ V) ↔ IsAffineOpen (V ⊓ U) := by
  rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_comm]

/-- A preimage under a scheme morphism is affine if the inclusion of the target open is
affine and the preimage is contained in an affine open of the source. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_of_le {Y : Scheme.{u}}
    (f : Y ⟶ X) {U : Y.Opens} {W : X.Opens} (hU : IsAffineOpen U)
    (hle : f ⁻¹ᵁ W ≤ U) [IsAffineHom W.ι] : IsAffineOpen (f ⁻¹ᵁ W) := by
  let V := f ⁻¹ᵁ W
  have : IsAffineHom V.ι :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_morphismRestrict f W)
      inferInstance
  have hVU : V ≤ U := hle
  simpa only [inf_eq_right.mpr hVU] using (V.isAffineOpen_ι_preimage_iff U).mp (hU.preimage V.ι)

/-- An affine open in a scheme with affine diagonal has affine inclusion. -/
lemma _root_.AlgebraicGeometry.IsAffineOpen.isAffineHom_ι (hU : IsAffineOpen U)
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] : IsAffineHom U.ι :=
  ⟨fun V hV ↦ U.ι.isAffineOpen_iff_of_isOpenImmersion.mp (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact hU.inf hV)⟩

/-- On a scheme with affine diagonal, for instance a separated one, a nonempty finite intersection
of affine opens is affine. -/
lemma _root_.AlgebraicGeometry.IsAffineOpen.finset_inf
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {U : ι → X.Opens} (hU : ∀ i ∈ s, IsAffineOpen (U i)) :
    IsAffineOpen (s.inf U) := by
  rw [Finset.inf_eq_iInf]
  exact IsAffineOpen.biInf _ s.finite_toSet hs hU

variable (X) in
/-- A quasi-compact scheme with affine diagonal has a finite, linearly ordered open cover whose
nonempty finite intersections are affine: a finite subcover of its affine open cover, ordered
through a bijection with `Fin n`. Such covers compute cohomology by ordered Čech complexes. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_finite_linearOrder_cover_isAffineOpen_inf
    [CompactSpace X]
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] :
    ∃ (ι : Type u) (_ : Finite ι) (_ : LinearOrder ι) (U : ι → X.Opens),
      (∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) ∧ ⨆ i, U i = ⊤ := by
  -- A finite affine open cover has affine finite intersections, as `X` has affine diagonal.
  let 𝒰 := X.affineCover.finiteSubcover
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  exact ⟨𝒰.I₀, inferInstance, inferInstance, fun i ↦ (𝒰.f i).opensRange,
    fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i),
    𝒰.iSup_opensRange⟩

/-- Applying the identity to a smaller open is the restriction map. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.id_appLE (X : Scheme.{u}) {U V : X.Opens}
    (h : V ≤ U) : (𝟙 X : X ⟶ X).appLE U V h = X.presheaf.map (homOfLE h).op := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Category.id_comp _

/-- If an endomorphism `f` of `X` equals the identity, then so does each of its restriction maps
`Γ(X, U) ⟶ Γ(X, U)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.appLE_eq_id_of_eq_id {f : X ⟶ X}
    (hf : f = 𝟙 X) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ U) : f.appLE U U e = 𝟙 _ := by
  subst hf
  rw [Scheme.Hom.id_appLE X (le_refl U)]
  exact X.presheaf.map_id _

/-- Pulling a section to a nested open and identifying its top sections is restriction to
that open. -/
lemma _root_.AlgebraicGeometry.Scheme.Opens.topIso_hom_appLE {X : Scheme.{u}}
    (U V : X.Opens) (s : Γ(X, V))
    (he : (⊤ : (U.ι ⁻¹ᵁ V).toScheme.Opens) ≤
      ((U.ι ⁻¹ᵁ V).ι ≫ U.ι) ⁻¹ᵁ V) :
    (U.ι ⁻¹ᵁ V).topIso.hom
      (((U.ι ⁻¹ᵁ V).ι ≫ U.ι).appLE V ⊤ he s) = U.ι.app V s := by
  let W := U.ι ⁻¹ᵁ V
  have hcomp : (W.ι ≫ U.ι).appLE V ⊤ he =
      U.ι.app V ≫ W.ι.appLE W ⊤ W.ι_preimage_self.ge :=
    Scheme.Hom.comp_appLE W.ι U.ι V ⊤ he
  have heq : W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ W.topIso.hom =
      𝟙 Γ(U.toScheme, W) := by
    -- The appLE/topIso components are the presheaf restrictions on definitionally equal
    -- opens; their composite is the restriction along the unique identity inclusion.
    erw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    convert U.toScheme.presheaf.map_id (Opposite.op W) using 1
  rw [hcomp, CommRingCat.comp_apply]
  exact ConcreteCategory.congr_hom heq (U.ι.app V s)

/-- In a commutative square `g' ≫ f = f' ≫ g`, for an open `W' ⊆ g⁻¹ W` of the base `S'`, the
preimage `f'⁻¹ W'` lies inside `g'⁻¹ (f⁻¹ W)`, so it equals its intersection with it. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq
    {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
    (hw : g' ≫ f = f' ≫ g) {W : S.Opens} {W' : S'.Opens} (h : W' ≤ g ⁻¹ᵁ W) :
    f' ⁻¹ᵁ W' = g' ⁻¹ᵁ (f ⁻¹ᵁ W) ⊓ f' ⁻¹ᵁ W' := by
  refine (inf_eq_right.mpr ?_).symm
  rw [← Scheme.Hom.comp_preimage, hw, Scheme.Hom.comp_preimage]
  exact f'.preimage_mono h

/-- Containment on the bases of a commutative square induces containment on inverse images. -/
lemma _root_.CategoryTheory.CommSq.preimage_le_preimage_of_le
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (H : CommSq g' f' f g) {U : Y.Opens} {V : Y'.Opens} (hVU : V ≤ g ⁻¹ᵁ U) :
    f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U :=
  inf_eq_right.mp (Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w hVU).symm

/-- Restricting a cartesian square `g' ≫ f = f' ≫ g` of schemes over an open `U` of the base `Y`
and an open `V ≤ g⁻¹ U` of `Y'` gives a cartesian square whose vertical maps are the restrictions
`f' ∣_ V` and `f ∣_ U`. -/
lemma _root_.CategoryTheory.IsPullback.restrictTarget
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) {U : Y.Opens} {V : Y'.Opens} (hVU : V ≤ g ⁻¹ᵁ U) :
    IsPullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) (H.toCommSq.preimage_le_preimage_of_le hVU))
      (f' ∣_ V) (f ∣_ U) (g.resLE U V hVU) := by
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using Scheme.Hom.isPullback_resLE H hVU le_rfl
    (Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w hVU)

/-- In a commutative square `g' ≫ f = f' ≫ g` of schemes, the two sides of the square have the
same preimages of opens of the base `S`. -/
theorem preimage_preimage_eq_of_comp_eq {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (h : g' ≫ f = f' ≫ g) (V : S.Opens) :
    f' ⁻¹ᵁ g ⁻¹ᵁ V = g' ⁻¹ᵁ f ⁻¹ᵁ V :=
  (congrArg (fun φ : X' ⟶ S ↦ φ ⁻¹ᵁ V) h).symm

/-- In a commutative square `g' ≫ f = f' ≫ g` of schemes, taking preimages of opens of the base
`S` along the two sides of the square gives isomorphic functors. -/
def preimageSquareIso {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}
    {g' : X' ⟶ X} (h : g' ≫ f = f' ≫ g) :
    (Opens.map f.base).op ⋙ (Opens.map g'.base).op ≅
      (Opens.map g.base).op ⋙ (Opens.map f'.base).op :=
  NatIso.ofComponents (fun U ↦ eqToIso (congrArg op
    (congrArg (fun φ : X' ⟶ S ↦ φ ⁻¹ᵁ U.unop) h))) (fun _ ↦ rfl)

/-- The components of `preimageSquareIso` are the identifications of the two preimages. -/
@[simp]
lemma preimageSquareIso_hom_app {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (h : g' ≫ f = f' ≫ g) (U : S.Opensᵒᵖ) :
    (preimageSquareIso h).hom.app U =
      eqToHom (congrArg op (congrArg (fun φ : X' ⟶ S ↦ φ ⁻¹ᵁ U.unop) h)) :=
  (rfl)

/-- A condition imposed on the restrictions of a section `b` over `V` to all affine opens inside `V`
is inherited by the restriction of `b` to any smaller open `V'`. -/
theorem _root_.AlgebraicGeometry.Scheme.forall_affineOpens_map_of_le {V V' : X.Opens}
    (hV'V : V' ≤ V) {b : Γ(X, V)} {P : ∀ W : X.affineOpens, Γ(X, W) → Prop}
    (h : ∀ (W : X.affineOpens) (hWV : W.val ≤ V), P W (X.presheaf.map (homOfLE hWV).op b))
    (W : X.affineOpens) (hWV' : W.val ≤ V') :
    P W (X.presheaf.map (homOfLE hWV').op (X.presheaf.map (homOfLE hV'V).op b)) := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  exact h W (hWV'.trans hV'V)

/-- Every open of a scheme is covered by the affine opens contained in it. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.le_iSup_affineOpens (V : X.Opens) :
    V ≤ ⨆ W : {W : X.affineOpens // W.val ≤ V}, W.val.val := fun x hx ↦ by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWV⟩, hxW⟩

/-- **Sections glue along the affine opens.** A family of sections `s U ∈ Γ(X, U)`, one over each
affine open `U` of `X`, compatible with restriction from an affine open to a smaller one, consists
of the restrictions of a unique global section. -/
theorem _root_.AlgebraicGeometry.Scheme.existsUnique_gluing_affineOpens (X : Scheme.{u})
    (s : ∀ U : X.affineOpens, Γ(X, U.val))
    (hs : ∀ (U V : X.affineOpens) (h : V.val ≤ U.val), X.presheaf.map (homOfLE h).op (s U) = s V) :
    ∃! t : Γ(X, ⊤), ∀ U : X.affineOpens, X.presheaf.map (homOfLE le_top).op t = s U := by
  refine X.sheaf.existsUnique_gluing' (fun U : X.affineOpens ↦ U.val) ⊤ (fun _ ↦ homOfLE le_top)
    (iSup_affineOpens_eq_top X).ge s fun U U' ↦ ?_
  -- on `U ⊓ U'`, the two restrictions agree on every affine open `W ⊆ U ⊓ U'`
  refine X.sheaf.eq_of_locally_eq' (fun W : {W : X.affineOpens // W.val ≤ U.val ⊓ U'.val} ↦
      W.val.val) _
    (fun W ↦ homOfLE W.property) (Scheme.Opens.le_iSup_affineOpens _) _ _ fun W ↦ ?_
  -- stated through `X.presheaf`, the underlying presheaf of `X.sheaf`
  have h₁ : X.presheaf.map (homOfLE W.property).op (X.presheaf.map (Opens.infLELeft U.val U'.val).op
      (s U)) =
      s W.val := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hs U W.val (W.property.trans inf_le_left)
  have h₂ :
      X.presheaf.map (homOfLE W.property).op (X.presheaf.map (Opens.infLERight U.val U'.val).op
          (s U')) =
        s W.val := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hs U' W.val (W.property.trans inf_le_right)
  exact h₁.trans h₂.symm

/-- Restriction of sections from `W` to `U` followed by restriction to `V ≤ U` is restriction from
`W` to `V`, as a composite of ring homomorphisms. -/
theorem _root_.AlgebraicGeometry.Scheme.presheaf_map_homOfLE_comp {V U W : X.Opens} (hVU : V ≤ U)
    (hUW : U ≤ W) :
    (X.presheaf.map (homOfLE hVU).op).hom.comp (X.presheaf.map (homOfLE hUW).op).hom =
      (X.presheaf.map (homOfLE (hVU.trans hUW)).op).hom := by
  rw [← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

/-- A section restricts to a unit on any open contained in its basic open. -/
lemma _root_.AlgebraicGeometry.Scheme.isUnit_res_of_le_basicOpen (X : Scheme.{u})
    {U V : X.Opens} (r : Γ(X, U)) (h : V ≤ X.basicOpen r) :
    IsUnit (X.presheaf.map (homOfLE (h.trans (X.basicOpen_le r))).op r) := by
  have hu : IsUnit (X.presheaf.map (homOfLE h).op
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r)) :=
    (X.toRingedSpace.isUnit_res_basicOpen r).map (X.presheaf.map (homOfLE h).op).hom
  simpa only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] using hu

/-- The pullback of a global function `t` to the open where it is invertible is a unit. -/
lemma _root_.AlgebraicGeometry.Scheme.isUnit_basicOpen_ι_appTop (t : Γ(X, ⊤)) :
    IsUnit ((X.basicOpen t).ι.appTop t) := by
  rw [Scheme.Opens.ι_appTop]
  exact X.isUnit_res_of_le_basicOpen t (Scheme.Opens.ι_image_top _).le

/-- A morphism from an open subscheme `V` to an affine scheme `Spec R` is determined by the ring
homomorphism from `R` to the functions on `V`. -/
lemma _root_.AlgebraicGeometry.Scheme.Opens.toSpecΓ_SpecMap_inj {V : X.Opens}
    {R : CommRingCat.{u}} {φ φ' : R ⟶ Γ(X, V)} :
    V.toSpecΓ ≫ Spec.map φ = V.toSpecΓ ≫ Spec.map φ' ↔ φ = φ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality_assoc, Scheme.ΓSpecIso_naturality_assoc, cancel_epi,
    cancel_mono] at h'
  exact h'

/-- `Γ(X, V)` as a `Γ(X, U)`-algebra through restriction of functions, for opens `V ≤ U`. -/
abbrev _root_.AlgebraicGeometry.Scheme.restrictionAlgebra {V : X.Opens} (hVU : V ≤ U) :
    Algebra Γ(X, U) Γ(X, V) :=
  (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra

/-- The algebra map of `Scheme.restrictionAlgebra` is restriction of functions. -/
theorem _root_.AlgebraicGeometry.Scheme.algebraMap_restrictionAlgebra {V : X.Opens}
    (hVU : V ≤ U) :
    letI := Scheme.restrictionAlgebra hVU
    algebraMap Γ(X, U) Γ(X, V) = (X.presheaf.map (homOfLE hVU).op).hom :=
  RingHom.algebraMap_toAlgebra _

/-- The algebra map of Mathlib's instance
`AlgebraicGeometry.Scheme.algebra_section_section_basicOpen` is restriction of functions from `U`
to the basic open of `r`. -/
theorem _root_.AlgebraicGeometry.Scheme.algebraMap_section_basicOpen (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(X, X.basicOpen r) =
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom :=
  RingHom.algebraMap_toAlgebra _

/-- **Global sections are determined by their restrictions to the affine opens.** -/
theorem _root_.AlgebraicGeometry.Scheme.eq_of_forall_affineOpens_map_eq (X : Scheme.{u})
    {x y : Γ(X, ⊤)}
    (h : ∀ U : X.affineOpens, X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op x =
      X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op y) :
    x = y :=
  (X.existsUnique_gluing_affineOpens (fun U ↦ X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op y)
    fun _ _ hVU ↦ congrArg (· y)
      (congrArg DFunLike.coe (Scheme.presheaf_map_homOfLE_comp (X := X) hVU le_top))).unique h
    fun _ ↦ rfl

/-- A quasi-compact open `U` is covered by finitely many affine opens contained in it. This is
`AlgebraicGeometry.isCompact_iff_finite_and_eq_biUnion_affineOpens` stated as a family of opens
below `U` whose supremum contains `U`, the form taken by the sheaf gluing lemmas
`TopCat.Sheaf.eq_of_locally_eq'` and `TopCat.Sheaf.existsUnique_gluing'`. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_finite_affineOpens_cover
    (hU : IsCompact (U : Set X)) :
    ∃ (s : Set X.affineOpens) (_ : Finite s), (∀ i : s, (i.val : X.Opens) ≤ U) ∧
      U ≤ ⨆ i : s, (i.val : X.Opens) := by
  obtain ⟨s, hs, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  exact ⟨s, hs.to_subtype, fun i ↦ e ▸ le_biSup (fun j : X.affineOpens ↦ (j : X.Opens)) i.property,
    by rw [e, iSup_subtype']⟩

/-- A compact open admits a finite affine refinement whose members map into affine
opens of the target of a given scheme morphism. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_finite_affine_refinement
    {Y S : Scheme.{u}} (p : Y ⟶ S) (V : Y.Opens) (hV : IsCompact (V : Set Y)) :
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
    (fun x ↦ (U x).isOpen) (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  exact ⟨U, hU, hUV, W, hW, hUW, t, ht⟩

/-- Along the open immersion `hU.fromSpec : Spec Γ(X, U) ⟶ X` onto an affine open `U`,
restricting a section of `𝒪_X` from `U` to the image of an open `V` and transporting it to `V`
gives the restriction to `V` of the corresponding global section of `Spec Γ(X, U)`. -/
@[reassoc]
theorem _root_.AlgebraicGeometry.IsAffineOpen.presheaf_map_fromSpec_appIso_hom
    (hU : IsAffineOpen U) (V : (Spec Γ(X, U)).Opens) :
    X.presheaf.map (homOfLE (by
        simpa [hU.opensRange_fromSpec] using hU.fromSpec.image_le_opensRange V)).op ≫
      (hU.fromSpec.appIso V).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op := by
  rw [← hU.fromSpec.appLE_appIso_inv (by simp [hU.fromSpec_preimage_self]), Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
    ← Functor.map_comp]
  rfl

/-- Pulling a section over an affine open `U` back to all of `Spec Γ(X, U)` along `hU.fromSpec`
is the inverse of the global-sections isomorphism of `Spec`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.fromSpec_appLE_self (hU : IsAffineOpen U)
    (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  exact (congrArg _ ((congrArg _ (Subsingleton.elim _ _)).trans
    ((Spec Γ(X, U)).presheaf.map_id _))).trans (Category.comp_id _)

/-- For affine opens `V ≤ U`, the restrictions to `V` of the functions on `U` whose basic open lies
in `V` generate the unit ideal of `Γ(X, V)`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.span_restrict_basicOpen_le_eq_top {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    Ideal.span {g : Γ(X, V) | ∃ f : Γ(X, U), X.basicOpen f ≤ V ∧
      X.presheaf.map (homOfLE hVU).op f = g} = ⊤ := by
  refine (hV.self_le_iSup_basicOpen_iff).mp fun x hx ↦ ?_
  obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hVU hx)
  refine Opens.mem_iSup.mpr ⟨⟨_, f, hfV, rfl⟩, ?_⟩
  rw [Scheme.basicOpen_res]
  exact ⟨hx, hxf⟩

/-- A quasi-compact open `W` contained in an affine open `U` is the union of finitely many basic
opens of `U` contained in `W`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_finset_sup_basicOpen_eq (hU : IsAffineOpen U)
    {W : X.Opens} (hW : IsCompact (W : Set X)) (hWU : W ≤ U) :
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
theorem _root_.AlgebraicGeometry.Scheme.Opens.exists_fin_iSup_basicOpen_eq_of_isCompact
    {A : CommRingCat.{u}} (W : (Spec A).Opens) (hW : IsCompact (W : Set (Spec A))) :
    ∃ (r : ℕ) (f : Fin r → A), ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i)) = W := by
  obtain ⟨s, hs⟩ := (isAffineOpen_top (Spec A)).exists_finset_sup_basicOpen_eq hW le_top
  refine ⟨s.card, fun i ↦ (Scheme.ΓSpecIso A).hom (s.equivFin.symm i).val.val, Eq.trans ?_ hs⟩
  rw [Finset.sup_eq_iSup, iSup_subtype', ← s.equivFin.symm.iSup_comp]
  simp only [Iso.hom_inv_id_apply]

/-- The basic opens `X.basicOpen f` of sections `f` over an open `U` are closed under binary
intersections. -/
theorem _root_.AlgebraicGeometry.Scheme.inf_mem_range_basicOpen :
    ∀ V ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f,
      ∀ W ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f,
        V ⊓ W ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f := by
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f * g, Scheme.basicOpen_mul _ _ _⟩

/-- Let `U` be an affine open. If a basic open `Y` of `U` lies in the union of a basic open `A`
and of finitely many basic opens `V i`, `i ∈ s`, of `U`, then it lies in the union of `A` and of a
single basic open of `U` contained in the union of the `V i`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_mem_range_basicOpen_le_sup
    (hU : IsAffineOpen U) {Y A : X.Opens} (hY : Y ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f)
    (hA : A ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f) {ι : Type*} (V : ι → X.Opens)
    (hV : ∀ i, V i ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f) (s : Finset ι)
    (h : Y ≤ A ⊔ s.sup V) : ∃ W ∈ Set.range fun f : Γ(X, U) ↦ X.basicOpen f,
      Y ≤ A ⊔ W ∧ W ≤ s.sup V := by
  classical
  obtain ⟨g, rfl⟩ := hY
  obtain ⟨f, rfl⟩ := hA
  choose f' hf' using hV
  beta_reduce at h hf'
  let r : Γ(X, U) → Γ(X, X.basicOpen g) := fun a ↦ X.presheaf.map (homOfLE (X.basicOpen_le g)).op a
  have hr (a : Γ(X, U)) : X.basicOpen (r a) = X.basicOpen g ⊓ X.basicOpen a :=
    Scheme.basicOpen_res _ _ _
  let T : Set Γ(X, X.basicOpen g) := (fun i ↦ r (f' i)) '' ↑s
  -- the restrictions of `f` and of the `f' i` to `D(g)` generate the unit ideal there
  have hspan : Ideal.span (insert (r f) T) = ⊤ := by
    refine ((hU.basicOpen g).self_le_iSup_basicOpen_iff (s := insert (r f) T)).1 ?_
    intro x hx
    rcases Opens.mem_sup.1 (h hx) with hxf | hxs
    · exact Opens.mem_iSup.2 ⟨⟨r f, Set.mem_insert _ _⟩, by rw [hr]; exact ⟨hx, hxf⟩⟩
    · rw [Finset.sup_eq_iSup] at hxs
      obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 hxs
      obtain ⟨hi, hxi⟩ := Opens.mem_iSup.1 hxi
      exact Opens.mem_iSup.2 ⟨⟨r (f' i), Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩⟩,
        by rw [hr, hf']; exact ⟨hx, hxi⟩⟩
  obtain ⟨a, z, hz, haz⟩ := Ideal.mem_span_insert.1
    (hspan ▸ Submodule.mem_top : (1 : Γ(X, X.basicOpen g)) ∈ Ideal.span (insert (r f) T))
  obtain ⟨h', hh'⟩ := hU.basicOpen_basicOpen_is_basicOpen g z
  refine ⟨X.basicOpen h', ⟨h', rfl⟩, ?_, ?_⟩
  · rw [hh']
    calc X.basicOpen g = X.basicOpen (a * r f + z) := by rw [← haz, Scheme.basicOpen_one]
      _ ≤ X.basicOpen (a * r f) ⊔ X.basicOpen z := X.basicOpen_add_le _ _
      _ ≤ X.basicOpen f ⊔ X.basicOpen z := by
        refine sup_le_sup_right ?_ _
        rw [Scheme.basicOpen_mul, hr]
        exact inf_le_right.trans inf_le_right
  · -- a point of `D(z)` outside every `V i` would lie in the zero locus of the span of `T`
    rw [hh']
    intro x hx
    by_contra hxs
    have hxT : x ∈ X.zeroLocus T := by
      rw [Scheme.mem_zeroLocus_iff]
      rintro _ ⟨i, hi, rfl⟩ hxi
      rw [hr, hf'] at hxi
      exact hxs (Finset.le_sup (f := V) hi hxi.2)
    rw [← Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at hxT
    exact hxT z hz hx

/-- A clopen piece of a scheme is a basic open: if `V` and `W` are complementary opens of `X`,
the global function that is `1` on `V` and `0` on `W` has basic open `V`. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_basicOpen_eq_of_isCompl (X : Scheme.{u})
    {V W : X.Opens}
    (h : IsCompl V W) : ∃ e : Γ(X, ⊤), X.basicOpen e = V := by
  obtain ⟨a, hV, hW⟩ : ∃ a : Γ(X, V ⊔ W),
      X.presheaf.map (homOfLE le_sup_left : V ⟶ V ⊔ W).op a = 1 ∧
      X.presheaf.map (homOfLE le_sup_right : W ⟶ V ⊔ W).op a = 0 :=
    X.sheaf.exists_section_sup_of_disjoint h.disjoint 1 0
  refine ⟨X.presheaf.map (homOfLE h.sup_eq_top.ge).op a, ?_⟩
  have h1 := congrArg X.basicOpen hV
  have h0 := congrArg X.basicOpen hW
  rw [Scheme.basicOpen_res, Scheme.basicOpen_one] at h1
  rw [Scheme.basicOpen_res, Scheme.basicOpen_zero] at h0
  rw [Scheme.basicOpen_res, top_inf_eq]
  calc X.basicOpen a = (V ⊔ W) ⊓ X.basicOpen a := (inf_eq_right.mpr (X.basicOpen_le a)).symm
    _ = V := by rw [inf_sup_right, h1, h0, sup_bot_eq]

/-- Global sections of an affine chart `f : Spec R ⟶ Y` are natural in `R`: precomposing `f` with
`Spec.map φ` turns the induced map `Γ(Y, V) ⟶ R` into its composite with `φ`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.appLE_ΓSpecIso_hom_naturality {R S : CommRingCat.{u}}
    {Y : Scheme.{u}} (f : Spec R ⟶ Y) {q : Spec S ⟶ Y} (φ : R ⟶ S) (h : q = Spec.map φ ≫ f)
    {V : Y.Opens} (e : ⊤ ≤ f ⁻¹ᵁ V) (e' : ⊤ ≤ q ⁻¹ᵁ V) :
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
lemma _root_.AlgebraicGeometry.Scheme.toSpecΓ_morphismRestrict_comp_basicOpenIsoSpecAway_hom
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
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [hl]
  exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top (X.basicOpen s)).symm

/-- If `f` maps every point to `x`, the preimage of any open neighbourhood of `x` is everything. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.top_le_preimage {Y : Scheme.{u}} (f : Y ⟶ X) {x : X}
    (hf : ∀ y, f y = x) (hxU : x ∈ U) : ⊤ ≤ f ⁻¹ᵁ U :=
  fun y _ ↦ f.mem_preimage.mpr (hf y ▸ hxU)

/-- A morphism whose preimage of an open `U` is everything factors through the open subscheme
`U`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_comp_ι_eq_of_preimage_eq_top {Y : Scheme.{u}}
    (f : Y ⟶ X) (h : f ⁻¹ᵁ U = ⊤) : ∃ g : Y ⟶ U.toScheme, g ≫ U.ι = f :=
  ⟨IsOpenImmersion.lift U.ι f (by
    rintro _ ⟨y, rfl⟩
    rw [U.range_ι]
    exact h.ge (Opens.mem_top y)), IsOpenImmersion.lift_fac _ _ _⟩

/-- If `i` is surjective and the preimage of an open `U` under `i ≫ f` is everything, then so is
the preimage of `U` under `f`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.preimage_eq_top_of_comp_of_surjective
    {Y Z : Scheme.{u}} (i : Z ⟶ Y) [Surjective i] (f : Y ⟶ X) (h : (i ≫ f) ⁻¹ᵁ U = ⊤) :
    f ⁻¹ᵁ U = ⊤ := by
  refine top_le_iff.mp fun y _ ↦ ?_
  obtain ⟨z, rfl⟩ := i.surjective y
  exact h.ge (Opens.mem_top z)

/-- If `i` is surjective and `i ≫ b = a`, an open whose preimage under `i` lies in `a ⁻¹ᵁ V` lies in
`b ⁻¹ᵁ V`. -/
theorem le_preimage_of_preimage_le_of_comp_eq {T T' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X}
    {b : T' ⟶ X} (hb : i ≫ b = a) [Surjective i] {V : X.Opens} {U : T'.Opens}
    (h : i ⁻¹ᵁ U ≤ a ⁻¹ᵁ V) : U ≤ b ⁻¹ᵁ V := by
  intro x hx
  obtain ⟨t, rfl⟩ := i.surjective x
  subst hb
  exact h hx

/-- If `i` is surjective and `i ≫ f` factors through the open subscheme `U` as `g ≫ U.ι`, then `f`
factors through `U` as `w ≫ U.ι` with `i ≫ w = g`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_comp_ι_eq_of_comp_eq_comp_ι
    {Y Z : Scheme.{u}} (i : Z ⟶ Y) [Surjective i] (f : Y ⟶ X) (g : Z ⟶ U.toScheme)
    (h : i ≫ f = g ≫ U.ι) : ∃ w : Y ⟶ U.toScheme, w ≫ U.ι = f ∧ i ≫ w = g := by
  obtain ⟨w, rfl⟩ := f.exists_comp_ι_eq_of_preimage_eq_top (U := U)
    (i.preimage_eq_top_of_comp_of_surjective f (by rw [h]; simp))
  exact ⟨w, rfl, (cancel_mono U.ι).1 (by rw [Category.assoc, h])⟩

/-- If `f` maps every point to `x` and the basic open of `s` misses `x`, the pullback of `s` to
the global sections of `Y` has empty basic open. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.basicOpen_appLE_eq_bot {Y : Scheme.{u}} (f : Y ⟶ X)
    {x : X} (hf : ∀ y, f y = x) (e : ⊤ ≤ f ⁻¹ᵁ U) {s : Γ(X, U)} (hs : x ∉ X.basicOpen s) :
    Y.basicOpen (f.appLE U ⊤ e s) = ⊥ := by
  rw [Scheme.basicOpen_appLE, eq_bot_iff]
  rintro y ⟨-, hy⟩
  exact hs (hf y ▸ hy)

/-- If the germ at `y` of a section `t` is nilpotent, then `t` is nilpotent on a neighbourhood
of `y`, so its basic open misses that neighbourhood and `y` is not in the closure of the basic
open of `t`. -/
theorem _root_.AlgebraicGeometry.Scheme.notMem_closure_basicOpen_of_isNilpotent_germ {y : X}
    (hy : y ∈ U) {t : Γ(X, U)} (h : IsNilpotent (X.presheaf.germ U y hy t)) :
    y ∉ closure (X.basicOpen t : Set X) := by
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
theorem _root_.AlgebraicGeometry.Scheme.exists_mem_opens_appTop_eq_of_germ_eq {x : X}
    {a b : Γ(X, ⊤)} (h : X.presheaf.germ ⊤ x trivial a = X.presheaf.germ ⊤ x trivial b) :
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

end

end

namespace Scheme

/-- Let `𝒰` be an open cover of `X`. A subset `U` of `X` is dense if its preimage in every chart
of `𝒰` contains a dense subset. -/
public theorem _root_.AlgebraicGeometry.Scheme.OpenCover.dense_of_forall_dense_subset
    {X : Scheme.{u}} {U : Set X} (𝒰 : X.OpenCover) {s : ∀ i, Set (𝒰.X i)}
    (hs : ∀ i, Dense (s i)) (hsU : ∀ i, s i ⊆ 𝒰.f i ⁻¹' U) : Dense U := by
  refine dense_iff_inter_open.mpr fun V hV ⟨x, hxV⟩ ↦ ?_
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨z, hzV, hzs⟩ := (hs i).inter_open_nonempty _ (hV.preimage (𝒰.f i).continuous) ⟨y, hxV⟩
  exact ⟨_, hzV, hsU i hzs⟩

end Scheme

end AlgebraicGeometry

end TauCeti

public section

universe u

namespace AlgebraicGeometry

open CategoryTheory

/-- An open subscheme of a preirreducible scheme is preirreducible. -/
instance Scheme.Opens.preirreducibleSpace {X : Scheme.{u}} [PreirreducibleSpace X] (U : X.Opens) :
    PreirreducibleSpace U :=
  U.ι.isOpenEmbedding.preirreducibleSpace

/-- A nonempty open subscheme of an irreducible scheme is irreducible. -/
instance Scheme.Opens.irreducibleSpace {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens)
    [Nonempty U] : IrreducibleSpace U :=
  U.ι.isOpenEmbedding.irreducibleSpace

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image is the whole source exactly when the range lies in the open. -/
lemma Scheme.Hom.preimage_eq_top_iff_range_subset (U : Y.Opens) :
    f ⁻¹ᵁ U = ⊤ ↔ Set.range f ⊆ U := by
  rw [← SetLike.coe_set_eq, Scheme.Hom.coe_preimage, TopologicalSpace.Opens.coe_top,
    Set.preimage_eq_univ_iff]

/-- The inverse image is empty exactly when the range misses the open. -/
lemma Scheme.Hom.preimage_eq_bot_iff_disjoint_range (U : Y.Opens) :
    f ⁻¹ᵁ U = ⊥ ↔ Disjoint (Set.range f) (U : Set Y) := by
  rw [← SetLike.coe_set_eq, Scheme.Hom.coe_preimage, TopologicalSpace.Opens.coe_bot,
    Set.preimage_eq_empty_iff, disjoint_comm]

/-- An open with quasi-compact inclusion is closed if it contains or misses each member
of a closed cover. In fact, the cover makes the open stable under specialization. -/
lemma Scheme.Opens.isClosed_of_preimage_eq_bot_or_top {ι : Type*} {Z : ι → Scheme.{u}}
    (g : ∀ i, Z i ⟶ Y)
    (hc : ∀ i, IsClosed (Set.range (g i)))
    (hcover : ∀ y : Y, ∃ i, y ∈ Set.range (g i))
    (U : Y.Opens) [QuasiCompact U.ι] (hU : ∀ i, g i ⁻¹ᵁ U = ⊥ ∨ g i ⁻¹ᵁ U = ⊤) :
    IsClosed (U : Set Y) := by
  rw [← U.range_ι]
  apply IsClosedMap.isClosed_range
  rw [isClosedMap_iff_specializingMap]
  intro x y hxy
  obtain ⟨i, hi⟩ := hcover (U.ι x)
  have hx : U.ι x ∈ (U : Set Y) := x.property
  rcases hU i with h | h
  · exact (Set.disjoint_left.mp ((Scheme.Hom.preimage_eq_bot_iff_disjoint_range _ _).mp h)
      hi hx).elim
  have hy := ((Scheme.Hom.preimage_eq_top_iff_range_subset _ _).mp h)
    ((hc i).stableUnderSpecialization hxy hi)
  rw [← U.range_ι] at hy
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, U.ι.isOpenEmbedding.isInducing.specializes_iff.mp hxy, rfl⟩

/-- The maps on sections induced by `f` and its section `s` compose to the identity
on any pair of opens on which both maps restrict. -/
lemma Scheme.Hom.appLE_comp_appLE_eq_id_of_comp_eq_id {S : Scheme.{u}} (s : S ⟶ X)
    {f : X ⟶ S} (hs : s ≫ f = 𝟙 S)
    {W : S.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ W) (hsV : W ≤ s ⁻¹ᵁ V) :
    f.appLE W V e ≫ s.appLE V W hsV = 𝟙 _ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_id_of_eq_id hs _ _

/-- If a function pulls back to one, its basic open pulls back to the whole inverse image of
the open on which it is defined. -/
lemma Scheme.Hom.preimage_basicOpen_eq_of_appLE_eq_one {S : Scheme.{u}} (s : S ⟶ X)
    {W : S.Opens} {V : X.Opens}
    (hsV : s ⁻¹ᵁ V = W) {r : Γ(X, V)} (hr : s.appLE V W hsV.ge r = 1) :
    s ⁻¹ᵁ X.basicOpen r = W := by
  have he := Scheme.basicOpen_appLE s W V hsV.ge r
  rw [hr, S.basicOpen_of_isUnit isUnit_one] at he
  exact le_antisymm ((s.preimage_mono (X.basicOpen_le r)).trans_eq hsV)
    (he.le.trans inf_le_right)

/-- On principal opens, the section map of `Spec.map f` sends a numerator `x` to `f x`.
The section rings use the native structure-sheaf presentation, so their canonical localization
algebra structures agree with those used by `StructureSheaf.comap_basicOpen`. -/
theorem Spec.map_appLE_basicOpen_algebraMap {R S : CommRingCat.{u}} (f : R ⟶ S)
    (a : R) (b : S) (hab : f a = b)
    (e : PrimeSpectrum.basicOpen b ≤ Spec.map f ⁻¹ᵁ PrimeSpectrum.basicOpen a) (x : R) :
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
theorem Scheme.Hom.congr_appLE {g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens) (hf hg) :
    f.appLE U V hf = g.appLE U V hg := by
  subst e
  rfl

/-- An open immersion with quasi-compact image has quasi-compact source. -/
theorem Scheme.Hom.compactSpace_of_isCompact_opensRange {T : Scheme.{u}} (j : T ⟶ X)
    [IsOpenImmersion j] (h : IsCompact (j.opensRange : Set X)) : CompactSpace T :=
  ⟨j.isOpenEmbedding.isCompact_iff.2 (by rwa [Set.image_univ])⟩

/-- An open immersion with affine image has affine source. -/
theorem Scheme.Hom.isAffine_of_isAffineOpen_opensRange {T : Scheme.{u}} (j : T ⟶ X)
    [IsOpenImmersion j] (h : IsAffineOpen j.opensRange) : IsAffine T :=
  have : IsAffine j.opensRange.toScheme := h
  IsAffine.of_isIso j.isoOpensRange.hom

/-- The inverse image under an open immersion of an open containing its range is everything. -/
theorem Scheme.Hom.preimage_eq_top_of_opensRange_le {T : Scheme.{u}} (j : T ⟶ X)
    [IsOpenImmersion j] {W : X.Opens} (h : j.opensRange ≤ W) : j ⁻¹ᵁ W = ⊤ :=
  top_le_iff.1 (j.preimage_opensRange.symm.trans_le (j.preimage_mono h))

/-- The section map `Γ(Y, U) ⟶ Γ(X, V)` of a morphism `f : X ⟶ Y` is an isomorphism if `V` is the
inverse image of `U` and the section map `Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ U)` is an isomorphism. -/
theorem Scheme.Hom.isIso_appLE {U : Y.Opens} {V : X.Opens} (h : V = f ⁻¹ᵁ U) [IsIso (f.app U)] :
    IsIso (f.appLE U V h.le) := by
  subst h
  rwa [Scheme.Hom.appLE_eq_app]

/-- If `T ≤ V ⊔ W` for opens `V, W ≤ T`, the inclusions of `V` and `W` into `T` cover `T`. -/
lemma Scheme.opensRange_homOfLE_sup_eq_top {T V W : X.Opens} (hV : V ≤ T) (hW : W ≤ T)
    (h : T ≤ V ⊔ W) : (X.homOfLE hV).opensRange ⊔ (X.homOfLE hW).opensRange = ⊤ := by
  simpa only [Scheme.opensRange_homOfLE, ← Scheme.Hom.preimage_sup, Scheme.Opens.ι_preimage_self,
    top_le_iff] using T.ι.preimage_mono h

/-- The inclusion of the open subscheme `⊤` is an isomorphism. -/
instance Scheme.Opens.isIso_ι_top : IsIso (⊤ : X.Opens).ι :=
  X.topIso.isIso_hom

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

/-- The part of a preimage lying in an open `U` is the image of the preimage under the restriction
of the morphism to `U`. -/
theorem Scheme.Opens.inf_preimage_eq_ι_image (U : X.Opens) (f : X ⟶ Y) (V : Y.Opens) :
    U ⊓ f ⁻¹ᵁ V = U.ι ''ᵁ (U.ι ≫ f) ⁻¹ᵁ V := by
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]

/-- Restriction in the structure sheaf is restriction in the structure presheaf. -/
theorem Scheme.sheaf_map_apply {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    X.sheaf.obj.map i.op a = X.presheaf.map i.op a := rfl

/-- A pointwise form of `AlgebraicGeometry.Scheme.Hom.naturality`: pulling back along `f` the
restriction of a section of `Y` is restricting its pullback. -/
theorem Scheme.Hom.app_presheaf_map_apply {U₁ U₂ : Y.Opens} (hU : U₂ ≤ U₁) (s : Γ(Y, U₁)) :
    f.app U₂ (Y.presheaf.map (homOfLE hU).op s) =
      X.presheaf.map (homOfLE (f.preimage_mono hU)).op (f.app U₁ s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
  -- `(Opens.map f.base).map (homOfLE hU)` and `homOfLE (f.preimage_mono hU)` are both the unique
  -- morphism `f ⁻¹ᵁ U₂ ⟶ f ⁻¹ᵁ U₁` of the thin category of opens.
  rfl

/-- If `U` and `W` are disjoint opens of `Y` and `f : X ⟶ Y` induces an isomorphism on sections over
`U ⊔ W`, then it induces an isomorphism on sections over `U`. -/
theorem Scheme.Hom.isIso_app_of_disjoint {U W : Y.Opens} (hd : Disjoint U W)
    [IsIso (f.app (U ⊔ W))] : IsIso (f.app U) := by
  have hf := ConcreteCategory.bijective_of_isIso (f.app (U ⊔ W))
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_, fun b ↦ ?_⟩
  · -- Extend `s` by zero to `t`. Then `f^* t` vanishes over `U` and over `W`, so `t = 0`.
    obtain ⟨t, rfl, ht⟩ := Y.sheaf.exists_section_sup_of_disjoint hd s 0
    have h0 : f.app (U ⊔ W) t = 0 := by
      refine X.sheaf.eq_of_locally_eq₂ (homOfLE (f.preimage_mono le_sup_left))
        (homOfLE (f.preimage_mono le_sup_right)) f.preimage_sup.le _ _ ?_ ?_
      · exact (f.app_presheaf_map_apply le_sup_left t).symm.trans (hs.trans (map_zero _).symm)
      · exact (f.app_presheaf_map_apply le_sup_right t).symm.trans
          ((congrArg _ ht).trans ((map_zero _).trans (map_zero _).symm))
    rw [hf.1 (h0.trans (map_zero _).symm), map_zero]
  · -- Extend `b` by zero to `f⁻¹ U ⊔ f⁻¹ W = f⁻¹ (U ⊔ W)`; the extension is a pullback.
    obtain ⟨t, rfl, -⟩ := X.sheaf.exists_section_sup_of_disjoint (f.disjoint_preimage hd) b 0
    obtain ⟨r, hr⟩ := hf.2 (X.presheaf.map (homOfLE f.preimage_sup.le).op t)
    refine ⟨Y.presheaf.map (homOfLE le_sup_left).op r, ?_⟩
    rw [f.app_presheaf_map_apply, hr]
    exact congr($(Scheme.presheaf_map_homOfLE_comp (f.preimage_mono le_sup_left)
      f.preimage_sup.le) t)

/-- If `f : X ⟶ Y` induces an isomorphism on global sections, then it induces an isomorphism on
sections over every open `U` of `Y` which is also closed. -/
theorem Scheme.Hom.isIso_app_of_isClosed {U : Y.Opens} (hU : IsClosed (U : Set Y))
    [IsIso f.appTop] : IsIso (f.app U) := by
  let W : Y.Opens := ⟨(U : Set Y)ᶜ, hU.isOpen_compl⟩
  have hd : Disjoint U W := TopologicalSpace.Opens.coe_disjoint.mp disjoint_compl_right
  have hUW : U ⊔ W = ⊤ := TopologicalSpace.Opens.ext (Set.union_compl_self (U : Set Y))
  have : IsIso (f.app (U ⊔ W)) := by rwa [hUW]
  exact f.isIso_app_of_disjoint hd

/-- Let `g : Y ⟶ Z` be a morphism whose underlying map is locally constant, and let `f : X ⟶ Y`
induce an isomorphism on global sections. Then `f` induces an isomorphism on sections over the
inverse image under `g` of every open `U` of `Z`: this inverse image is open and closed. -/
theorem Scheme.Hom.isIso_app_preimage_of_isLocallyConstant {Z : Scheme.{u}} (g : Y ⟶ Z)
    (hg : IsLocallyConstant g) [IsIso f.appTop] (U : Z.Opens) :
    IsIso (f.app (g ⁻¹ᵁ U)) := by
  refine f.isIso_app_of_isClosed ?_
  rw [← isOpen_compl_iff, Scheme.Hom.coe_preimage, ← Set.preimage_compl]
  exact hg _

/-- If the pullback along `f` of a section `s` of `Y` over `U₁` is the pullback `g^* x` of a
section `x` of `Z`, then so is the pullback of the restriction of `s` to `U₂ ≤ U₁`. -/
theorem Scheme.Hom.app_presheaf_map_eq_appLE {Z : Scheme.{u}} {g : X ⟶ Z} {V : Z.Opens}
    {U₁ U₂ : Y.Opens} (hU : U₂ ≤ U₁) (h₁ : f ⁻¹ᵁ U₁ ≤ g ⁻¹ᵁ V) (h₂ : f ⁻¹ᵁ U₂ ≤ g ⁻¹ᵁ V)
    {x : Γ(Z, V)} {s : Γ(Y, U₁)} (hs : f.app U₁ s = g.appLE V _ h₁ x) :
    f.app U₂ (Y.presheaf.map (homOfLE hU).op s) = g.appLE V _ h₂ x := by
  rw [f.app_presheaf_map_apply, hs, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

/-- An open `U' ≤ U` of `X` is contained in the image of its preimage in the open subscheme
`U`. -/
theorem Scheme.Opens.le_ι_image_ι_preimage (U : X.Opens) {U' : X.Opens} (hU' : U' ≤ U) :
    U' ≤ U.ι ''ᵁ U.ι ⁻¹ᵁ U' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact le_inf hU' le_rfl

/-- For opens `U' ≤ U` of `X`, the inclusion `U' ⟶ U` is the isomorphism of `U'` with its inverse
image in the open subscheme `U`, followed by the inclusion of that inverse image. -/
@[reassoc (attr := simp)]
theorem Scheme.Opens.isoOfLE_inv_preimage_ι {U U' : X.Opens} (hU' : U' ≤ U) :
    (Scheme.Opens.isoOfLE hU').inv ≫ (U.ι ⁻¹ᵁ U').ι = X.homOfLE hU' := by
  rw [← cancel_mono U.ι]
  simp

/-- Pulling a section of `X` over `U' ≤ U` back to the open subscheme `U` and pushing it forward
again gives back the section. -/
theorem Scheme.Opens.appIso_inv_map_app (U : X.Opens) {U' : X.Opens} (hU' : U' ≤ U)
    (z : Γ(X, U')) :
    ((U.ι.appIso (U.ι ⁻¹ᵁ U')).inv ≫
      X.presheaf.map (homOfLE (U.le_ι_image_ι_preimage hU')).op) (U.ι.app U' z) = z := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.app_appIso_inv_assoc]
  -- `AlgebraicGeometry.Scheme.Hom.app_appIso_inv` states its restriction with `homOfLE` between the
  -- underlying sets; restate it between the opens to compose the two restrictions.
  change (X.presheaf.map (homOfLE (U.ι.image_preimage_le U')).op ≫
    X.presheaf.map (homOfLE (U.le_ι_image_ι_preimage hU')).op) z = z
  rw [← Functor.map_comp]
  exact congr($(X.presheaf.map_id _) z)

/-- The part of `X` over the image of an open `U''` of `U` lies over an open `V` of `Z` along `g`
when the part of `U''` in `f ⁻¹ᵁ U` does along the restriction of `g`. -/
theorem Scheme.Hom.preimage_ι_image_le_of_morphismRestrict {Z : Scheme.{u}} {g : X ⟶ Z}
    {U : Y.Opens} {V : Z.Opens} {U'' : U.toScheme.Opens}
    (h : (f ∣_ U) ⁻¹ᵁ U'' ≤ ((f ⁻¹ᵁ U).ι ≫ g) ⁻¹ᵁ V) : f ⁻¹ᵁ (U.ι ''ᵁ U'') ≤ g ⁻¹ᵁ V := by
  rw [← image_morphismRestrict_preimage]
  exact ((f ⁻¹ᵁ U).ι.image_mono h).trans ((f ⁻¹ᵁ U).ι.image_preimage_le (g ⁻¹ᵁ V))

/-- The part in `f ⁻¹ᵁ U` of the preimage in `U` of an open `U'` of `Y` lies over an open `V` of
`Z` along the restriction of `g` when the part of `U'` in `X` does along `g`. -/
theorem Scheme.Hom.morphismRestrict_preimage_ι_preimage_le {Z : Scheme.{u}} {g : X ⟶ Z}
    {U : Y.Opens} {V : Z.Opens} {U' : Y.Opens} (h : f ⁻¹ᵁ U' ≤ g ⁻¹ᵁ V) :
    (f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U') ≤ ((f ⁻¹ᵁ U).ι ≫ g) ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage]
  exact (f ⁻¹ᵁ U).ι.preimage_mono h

/-- A section of `Y` over the image of an open `U''` of `U` pulls back along `f` to `g^* x`
exactly when, as a section of `U`, it pulls back along `f ∣_ U` to the pullback of `x` along the
restriction of `g`. -/
theorem Scheme.Hom.morphismRestrict_app_appIso_hom_eq_appLE_iff {Z : Scheme.{u}} {g : X ⟶ Z}
    {U : Y.Opens} {V : Z.Opens} {U'' : U.toScheme.Opens}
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
theorem Scheme.Hom.resLE_appTop_topIso_inv {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (r : Γ(Y, U)) :
    (f.resLE U V e).appTop (U.topIso.inv r) = V.topIso.inv (f.appLE U V e r) := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.comp_apply,
    CommRingCat.comp_apply, Iso.inv_hom_id_apply]

/-- The structure-sheaf map of a morphism of schemes `f : X ⟶ Y`, as a morphism from the
structure sheaf of `Y` to the direct image of the structure sheaf of `X`. -/
def Scheme.Hom.sheafMap : Y.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj X.sheaf :=
  ⟨f.c⟩

/-- On an open `U`, the structure-sheaf map of `f` is the pullback of sections `f.app U`. -/
@[simp]
theorem Scheme.Hom.sheafMap_app (U : Y.Opens) : f.sheafMap.hom.app (Opposite.op U) = f.app U :=
  (rfl)

/-- On an open `U` of `Z`, the direct image along `g : Y ⟶ Z` of the structure-sheaf map of `f` is
the pullback of sections `f.app (g ⁻¹ᵁ U)`. -/
theorem Scheme.Hom.pushforward_map_sheafMap_app {Z : Scheme.{u}} (g : Y ⟶ Z) (U : Z.Opens) :
    ((TopCat.Sheaf.pushforward _ g.base).map f.sheafMap).hom.app (Opposite.op U) =
      f.app (g ⁻¹ᵁ U) := by
  rw [TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app']
  exact f.sheafMap_app (g ⁻¹ᵁ U)

/-- The maps of underlying spaces of two composites of schemes agree when the composites do. -/
theorem Scheme.Hom.base_comp_base_eq_base_comp_base {A B C D : Scheme.{u}} {a : A ⟶ B}
    {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d) :
    a.base ≫ b.base = c.base ≫ d.base := by
  rw [← Scheme.Hom.comp_base, e, Scheme.Hom.comp_base]

/-- A point of `X` lies in the open subscheme `f ⁻¹ᵁ U` exactly when `f` maps it into the open
subscheme `U`, both stated as ranges of the open immersions `Scheme.Opens.ι`. -/
theorem Scheme.Hom.mem_range_preimage_ι {U : Y.Opens} {x : X} :
    x ∈ Set.range (f ⁻¹ᵁ U).ι.base ↔ f x ∈ Set.range U.ι.base := by
  simp only [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage]

/-- Pullback along a restricted morphism commutes with restriction of global sections. -/
lemma appTop_morphismRestrict_homOfLE_apply {Z S : Scheme.{u}} (q : S ⟶ Z)
    {U V : Z.Opens} (h : U ≤ V) (x : Γ(V.toScheme, ⊤)) :
    (q ∣_ U).appTop ((Z.homOfLE h).appTop x) =
      (S.homOfLE (q.preimage_mono h)).appTop ((q ∣_ V).appTop x) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    morphismRestrict_homOfLE q U V h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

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

namespace CategoryTheory

open AlgebraicGeometry

/-- The two paths around a commutative square of schemes give the same inverse image of
an open of the target. -/
theorem CommSq.preimage_preimage_eq {W X Y Z : Scheme.{u}}
    {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : CommSq i j f g) (U : Z.Opens) : i ⁻¹ᵁ f ⁻¹ᵁ U = j ⁻¹ᵁ g ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]

/-- The two paths around a commutative square induce the same map between
sections on any compatible choices of opens. -/
theorem CommSq.appLE_comp_appLE_eq {P Q S T : Scheme.{u}}
    {a : P ⟶ Q} {b : Q ⟶ T} {c : P ⟶ S} {d : S ⟶ T}
    (h : CommSq a c b d) (U : T.Opens) (V : Q.Opens) (V' : S.Opens) (L : P.Opens)
    (ha hb hc hd) :
    b.appLE U V hb ≫ a.appLE V L ha = d.appLE U V' hd ≫ c.appLE V' L hc := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact Scheme.Hom.congr_appLE _ h.w _ _ _ _

/-- The two paths around a commutative square give the same pullback of sections, with
`appLE` presenting the second composite on the first path's inverse-image open. -/
theorem CommSq.app_comp_app_eq_app_comp_appLE {W X Y Z : Scheme.{u}}
    {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : CommSq i j f g) (U : Z.Opens) :
    f.app U ≫ i.app (f ⁻¹ᵁ U) =
      g.app U ≫ j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    h.appLE_comp_appLE_eq U (f ⁻¹ᵁ U) (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U)
      le_rfl le_rfl (h.preimage_preimage_eq U).le le_rfl

variable {W X Y Z : Scheme.{u}}
    {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The structure-sheaf map along the right edge of a commutative square, pushed to its
bottom vertex and transported to the double pushforward along the left path. -/
noncomputable def CommSq.rightSheafMap (h : CommSq i j f g) :
    (TopCat.Sheaf.pushforward _ g.base).obj Y.sheaf ⟶
      (TopCat.Sheaf.pushforward _ f.base).obj
        ((TopCat.Sheaf.pushforward _ i.base).obj W.sheaf) :=
  ⟨(TopCat.Presheaf.pushforward _ g.base).map j.c ≫
    (TopCat.Presheaf.Pushforward.comp j.base g.base W.presheaf).inv ≫
    (TopCat.Presheaf.pushforwardEq
      (congrArg (fun k : W ⟶ Z ↦ k.base) h.w.symm) W.presheaf).hom ≫
    (TopCat.Presheaf.Pushforward.comp i.base f.base W.presheaf).hom⟩

/-- The transported structure-sheaf map on an open is the pullback on sections along the
right edge, restricted to the inverse image along the left path. -/
@[simp]
theorem CommSq.rightSheafMap_app (h : CommSq i j f g) (U : Z.Opens) :
    h.rightSheafMap.hom.app (Opposite.op U) =
      j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le := by
  -- Evaluate the underlying presheaf morphism through the sheaf wrapper.
  change ((TopCat.Presheaf.pushforward _ g.base).map j.c ≫ _ ≫ _ ≫ _).app _ = _
  simp only [NatTrans.comp_app, TopCat.Presheaf.Pushforward.comp_inv_app,
    TopCat.Presheaf.pushforward_map_app']
  -- Use the native scheme section-ring presentation for the appLE composition law.
  change j.app (g ⁻¹ᵁ U) ≫ 𝟙 _ ≫ W.presheaf.map
    (homOfLE (h.preimage_preimage_eq U).le).op ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]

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

/-- A pullback on sections of an open gives a pullback on global sections of the restrictions. -/
theorem CommSq.isPullback_appTop_restrict (h : CommSq i j f g) (U : Z.Opens)
    (hp : IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)) :
    IsPullback (f ∣_ U).appTop (g ∣_ U).appTop (i ∣_ f ⁻¹ᵁ U).appTop
      (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).appTop := by
  have hs := (h.isPullback_app_restrict_iff U (V := ⊤) (by simp)).mpr hp
  simp only [Scheme.Hom.preimage_top] at hs
  convert hs using 1
  exact (j.resLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le).app_eq_appLE

end CategoryTheory
