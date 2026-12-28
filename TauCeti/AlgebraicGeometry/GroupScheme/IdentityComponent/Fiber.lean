/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# The identity component of a closed fibre

Let `G` be a group scheme locally of finite type over a scheme `S`, and let `s` be a closed point
of `S`. The fibre `G_s` of `G` over `s` is a group scheme over the residue field of `s`, and has an
identity component `G_s⁰`. Removing from `G` the points of `G_s` outside `G_s⁰` leaves an open
subscheme, because `G_s` is closed in `G` and `G_s⁰` is open in `G_s`. This open subscheme is an
open subgroup scheme `G.identityComponentAt hs` of `G`. It agrees with `G` away from `s`, and its
fibre over `s` is the identity component of the fibre of `G`.

Over a discrete valuation ring with closed point `s`, and for `G` whose generic fibre is
connected, such as the Néron model of an abelian variety, this is the identity component of `G`:
the open subgroup scheme whose fibres are the identity components of the fibres of `G`.

The construction is functorial: a homomorphism `G ⟶ H` maps `G.identityComponentAt hs` into
`H.identityComponentAt hs`.

## Main declarations

* `CategoryTheory.Grp.identityComponentAt`: the open subgroup scheme, with its inclusion
  `CategoryTheory.Grp.identityComponentAtι`.
* `CategoryTheory.Grp.mem_identityComponentAtOpens_iff`: a point of `G` lies in it exactly when
  every point of the fibre over `s` above it lies in the connected component of the identity.
* `CategoryTheory.Grp.identityComponentAtLift`: a homomorphism to `G` with image in
  `G.identityComponentAtOpens hs` factors through `G.identityComponentAt hs`.
* `CategoryTheory.Grp.isIso_pullback_map_identityComponentAtι`: after base change to a scheme
  with no point over `s`, the inclusion becomes an isomorphism.
* `CategoryTheory.Grp.identityComponentAtFiberIso`: the fibre over `s` is the identity component
  of the fibre of `G`.
* `CategoryTheory.Grp.isIso_identityComponentAtι`: if the fibre of `G` over `s` is connected, the
  inclusion is an isomorphism.
* `CategoryTheory.Grp.identityComponentAtMap`: functoriality in homomorphisms.

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, Exposé IX in *Groupes de monodromie en
  géométrie algébrique* (SGA 7 I), Lecture Notes in Math. 288, Springer, 1972, §1.1.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.Grp

universe u

noncomputable section

variable {S : Scheme.{u}} (G : Grp (Over S)) {s : S}

/-- The points of the connected component of the identity of the fibre of `G` over `s`. -/
private abbrev fiberIdentitySet (s : S) :
    Set ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X.left :=
  connectedComponent (Over.pointValue (k := S.residueField s)
    η[((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X])

variable [LocallyOfFiniteType G.X.hom]

private theorem isOpen_fiberIdentitySet (s : S) : IsOpen (G.fiberIdentitySet s) := by
  rw [fiberIdentitySet, ← range_identityComponentι (k := S.residueField s)]
  exact (Scheme.Hom.isOpenEmbedding _).isOpen_range

/-- The open subset of `G` obtained by removing the points of the fibre over the closed point `s`
that lie outside the connected component of the identity of that fibre. -/
def identityComponentAtOpens (hs : IsClosed ({s} : Set S)) : G.X.left.Opens where
  -- The fibre of `G` over `s` is by definition the underlying scheme of its base change to the
  -- residue field, so `fiberι` is the projection from the latter to `G`.
  carrier := (G.X.hom.fiberι s '' (G.fiberIdentitySet s)ᶜ)ᶜ
  is_open' := by
    refine isOpen_compl_iff.mpr ?_
    have hrange : IsClosed (Set.range (G.X.hom.fiberι s)) := by
      rw [Scheme.Hom.range_fiberι]
      exact hs.preimage G.X.hom.continuous
    exact (Topology.IsClosedEmbedding.mk (G.X.hom.fiberι s).isEmbedding hrange).isClosedMap _
      (G.isOpen_fiberIdentitySet s).isClosed_compl

variable (hs : IsClosed ({s} : Set S))

/-- A point of `G` lies in `G.identityComponentAtOpens hs` exactly when every point of the fibre
over `s` above it lies in the connected component of the identity of that fibre. -/
theorem mem_identityComponentAtOpens_iff (x : G.X.left) :
    x ∈ G.identityComponentAtOpens hs ↔
      ∀ c : ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X.left,
        pullback.fst G.X.hom (S.fromSpecResidueField s) c = x →
          c ∈ connectedComponent (Over.pointValue (k := S.residueField s)
            η[((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X]) := by
  simp only [identityComponentAtOpens, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_mk,
    Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
  exact forall_congr' fun c ↦ ⟨fun h hc ↦ not_not.mp fun h' ↦ h h' hc, fun h h' hc ↦ h' (h hc)⟩

/-- A point of `G` that does not lie over `s` lies in `G.identityComponentAtOpens hs`. -/
theorem mem_identityComponentAtOpens_of_ne {x : G.X.left} (hx : G.X.hom x ≠ s) :
    x ∈ G.identityComponentAtOpens hs :=
  (G.mem_identityComponentAtOpens_iff hs x).mpr fun c hc ↦
    (hx (by rw [← hc]; exact (G.X.hom.range_fiberι s).subset ⟨c, rfl⟩)).elim

/-- A point of the fibre of `G` over `s` lies in `G.identityComponentAtOpens hs` exactly when it
lies in the connected component of the identity of the fibre. -/
theorem fst_mem_identityComponentAtOpens_iff
    (c : ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X.left) :
    pullback.fst G.X.hom (S.fromSpecResidueField s) c ∈ G.identityComponentAtOpens hs ↔
      c ∈ connectedComponent (Over.pointValue (k := S.residueField s)
        η[((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X]) := by
  rw [mem_identityComponentAtOpens_iff]
  exact ⟨fun h ↦ h c rfl, fun h c' hc' ↦ (G.X.hom.fiberι s).isEmbedding.injective hc' ▸ h⟩

/-- A point of the base change of `G` to the residue field at `s` has image in the connected
component of the identity exactly when the corresponding point of `G` has image in
`G.identityComponentAtOpens hs`. -/
private theorem range_subset_fiberIdentitySet_iff {T : Over (Spec (S.residueField s))}
    (a : T ⟶ ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X) :
    Set.range a.left ⊆ G.fiberIdentitySet s ↔
      Set.range
          (TauCeti.GroupScheme.baseChangePointMulEquiv (S.fromSpecResidueField s) G T a).left ⊆
        G.identityComponentAtOpens hs := by
  have h : (TauCeti.GroupScheme.baseChangePointMulEquiv (S.fromSpecResidueField s) G T a).left =
      a.left ≫ pullback.fst G.X.hom (S.fromSpecResidueField s) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ _
  rw [h, Set.range_subset_iff, Set.range_subset_iff]
  exact forall_congr' fun t ↦ (G.fst_mem_identityComponentAtOpens_iff hs (a.left t)).symm

/-- A point of `G` has image in `G.identityComponentAtOpens hs` exactly when its restriction over
the fibre at `s`, a point of the base change of `G`, has image in the connected component of the
identity. -/
private theorem range_subset_identityComponentAtOpens_iff {T : Over S} (a : T ⟶ G.X) :
    Set.range a.left ⊆ G.identityComponentAtOpens hs ↔
      Set.range ((TauCeti.GroupScheme.baseChangePointMulEquiv (S.fromSpecResidueField s) G
          ((Over.pullback (S.fromSpecResidueField s)).obj T)).symm
          ((Over.mapPullbackAdj (S.fromSpecResidueField s)).counit.app T ≫ a)).left ⊆
        G.fiberIdentitySet s := by
  rw [G.range_subset_fiberIdentitySet_iff hs, MulEquiv.apply_symm_apply, Over.comp_left]
  have hc : ((Over.mapPullbackAdj (S.fromSpecResidueField s)).counit.app T).left =
      pullback.fst T.hom (S.fromSpecResidueField s) := by
    simp
  rw [hc]
  constructor
  · intro h
    exact (Scheme.Hom.range_comp_subset_range _ _).trans h
  · rintro h _ ⟨t, rfl⟩
    by_cases ht : T.hom t = s
    · obtain ⟨y, hy⟩ : s ∈ Set.range (S.fromSpecResidueField s) := by
        rw [Scheme.range_fromSpecResidueField]
        rfl
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom)
        (g := S.fromSpecResidueField s) t y (ht.trans hy.symm)
      exact h ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩
    · refine G.mem_identityComponentAtOpens_of_ne hs ?_
      rwa [← Scheme.Hom.comp_apply, Over.w]

/-- Removing from `G` the points of its fibre over `s` outside the identity component of the fibre
leaves an open subgroup scheme. -/
theorem isOpenSubgroup_identityComponentAtOpens :
    G.IsOpenSubgroup (G.identityComponentAtOpens hs) := by
  -- The connected component of the identity of the fibre is an open subgroup scheme of the fibre.
  have hF := isOpenSubgroup_of_coe_eq_connectedComponent (k := S.residueField s)
    ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G)
    (U := ⟨G.fiberIdentitySet s, G.isOpen_fiberIdentitySet s⟩) rfl
  refine ⟨?_, fun {T a b} ha hb ↦ ?_, fun {T a} ha ↦ ?_⟩
  · rw [MonObj.one_eq_one, G.range_subset_identityComponentAtOpens_iff hs, MonObj.comp_one,
      map_one, Hom.one_def, Over.comp_left]
    exact (Scheme.Hom.range_comp_subset_range _ _).trans hF.range_one_subset
  · rw [G.range_subset_identityComponentAtOpens_iff hs] at ha hb ⊢
    rw [MonObj.comp_mul, map_mul]
    exact hF.range_mul_subset ha hb
  · rw [G.range_subset_identityComponentAtOpens_iff hs] at ha ⊢
    rw [GrpObj.comp_inv, map_inv]
    exact hF.range_inv_subset ha

/-- The open subgroup scheme of `G` obtained by removing the points of the fibre over the closed
point `s` that lie outside the identity component of that fibre. It agrees with `G` away from `s`,
and its fibre over `s` is the identity component of the fibre of `G`. -/
def identityComponentAt : Grp (Over S) :=
  G.openSubgroup (G.isOpenSubgroup_identityComponentAtOpens hs)

/-- The inclusion of `G.identityComponentAt hs` into `G`. -/
def identityComponentAtι : G.identityComponentAt hs ⟶ G :=
  G.openSubgroupι _

instance isOpenImmersion_identityComponentAtι :
    IsOpenImmersion (G.identityComponentAtι hs).hom.hom.left :=
  G.isOpenImmersion_openSubgroupι _

instance mono_identityComponentAtι : Mono (G.identityComponentAtι hs) :=
  G.mono_openSubgroupι _

/-- The image of the inclusion is `G.identityComponentAtOpens hs`. -/
@[simp]
theorem range_identityComponentAtι :
    Set.range (G.identityComponentAtι hs).hom.hom.left = G.identityComponentAtOpens hs :=
  G.range_openSubgroupι _

private theorem identityComponentAtι_hom_hom_left_comp :
    (G.identityComponentAtι hs).hom.hom.left ≫ G.X.hom = (G.identityComponentAt hs).X.hom :=
  Over.w _

instance isCommMonObj_identityComponentAt [IsCommMonObj G.X] :
    IsCommMonObj (G.identityComponentAt hs).X :=
  G.isCommMonObj_openSubgroup _

instance locallyOfFiniteType_identityComponentAt :
    LocallyOfFiniteType (G.identityComponentAt hs).X.hom :=
  G.identityComponentAtι_hom_hom_left_comp hs ▸ inferInstance

instance smooth_identityComponentAt [Smooth G.X.hom] :
    Smooth (G.identityComponentAt hs).X.hom :=
  G.identityComponentAtι_hom_hom_left_comp hs ▸ inferInstance

instance isSeparated_identityComponentAt [IsSeparated G.X.hom] :
    IsSeparated (G.identityComponentAt hs).X.hom :=
  G.identityComponentAtι_hom_hom_left_comp hs ▸ inferInstance

instance quasiCompact_identityComponentAt [QuasiCompact G.X.hom] [IsLocallyNoetherian G.X.left] :
    QuasiCompact (G.identityComponentAt hs).X.hom :=
  G.identityComponentAtι_hom_hom_left_comp hs ▸ inferInstance

/-- A morphism to `G` factors through `G.identityComponentAt hs` when its image lies in
`G.identityComponentAtOpens hs`. Uniqueness follows by cancelling the monomorphism
`identityComponentAtι`. -/
def identityComponentAtLiftOfRange {T : Over S} (a : T ⟶ G.X)
    (ha : Set.range a.left ⊆ G.identityComponentAtOpens hs) :
    T ⟶ (G.identityComponentAt hs).X :=
  G.openSubgroupLiftOfRange _ a ha

/-- Composing the lift with the inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem identityComponentAtLiftOfRange_identityComponentAtι {T : Over S} (a : T ⟶ G.X)
    (ha : Set.range a.left ⊆ G.identityComponentAtOpens hs) :
    G.identityComponentAtLiftOfRange hs a ha ≫ (G.identityComponentAtι hs).hom.hom = a :=
  G.openSubgroupLiftOfRange_openSubgroupι _ a ha

/-- A homomorphism to `G` factors through `G.identityComponentAt hs` when its image lies in
`G.identityComponentAtOpens hs`. Uniqueness follows by cancelling the monomorphism
`identityComponentAtι`. -/
def identityComponentAtLift {K : Grp (Over S)} (f : K ⟶ G)
    (hf : Set.range f.hom.hom.left ⊆ G.identityComponentAtOpens hs) :
    K ⟶ G.identityComponentAt hs :=
  G.openSubgroupLift _ f hf

/-- Composing the lift with the inclusion recovers the original homomorphism. -/
@[reassoc (attr := simp)]
theorem identityComponentAtLift_identityComponentAtι {K : Grp (Over S)} (f : K ⟶ G)
    (hf : Set.range f.hom.hom.left ⊆ G.identityComponentAtOpens hs) :
    G.identityComponentAtLift hs f hf ≫ G.identityComponentAtι hs = f :=
  G.openSubgroupLift_openSubgroupι _ f hf

section BaseChange

variable {Y : Scheme.{u}} (φ : Y ⟶ S)

/-- The image of the base change of the inclusion of `G.identityComponentAt hs` consists of the
points whose projection to `G` lies in `G.identityComponentAtOpens hs`. -/
theorem range_pullback_map_identityComponentAtι :
    Set.range ((Over.pullback φ).mapGrp.map (G.identityComponentAtι hs)).hom.hom.left =
      pullback.fst G.X.hom φ ⁻¹' G.identityComponentAtOpens hs := by
  have h : ((Over.pullback φ).map (G.identityComponentAtι hs).hom.hom).left =
      pullback.map _ φ G.X.hom φ (G.identityComponentAtι hs).hom.hom.left (𝟙 Y) (𝟙 S)
        (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  have hY : Set.range (𝟙 Y : Y ⟶ Y) = Set.univ := Set.range_eq_univ.mpr fun y ↦ ⟨y, rfl⟩
  -- The base change of the inclusion is by definition the image under `Over.pullback φ` of its
  -- underlying morphism over `S`.
  exact (congrArg Set.range (congrArg (⇑) h)).trans (by
    rw [Scheme.Pullback.range_map, hY, Set.preimage_univ, Set.inter_univ,
      range_identityComponentAtι])

/-- After base change along a morphism whose image avoids `s`, the inclusion of
`G.identityComponentAt hs` becomes an isomorphism. -/
theorem isIso_pullback_map_identityComponentAtι (hφ : s ∉ Set.range φ) :
    IsIso ((Over.pullback φ).mapGrp.map (G.identityComponentAtι hs)) := by
  have : Surjective ((Over.pullback φ).mapGrp.map (G.identityComponentAtι hs)).hom.hom.left := by
    refine ⟨fun z ↦ ?_⟩
    rw [← Set.mem_range, range_pullback_map_identityComponentAtι]
    refine G.mem_identityComponentAtOpens_of_ne hs fun h ↦ ?_
    have hz : pullback.fst G.X.hom φ z ∈ Set.range (pullback.fst G.X.hom φ) := ⟨z, rfl⟩
    rw [Scheme.Pullback.range_fst] at hz
    obtain ⟨y, hy⟩ := hz
    exact hφ ⟨y, hy.trans h⟩
  exact isIso_of_isOpenImmersion_of_surjective _

/-- The image of the base change of the inclusion of `G.identityComponentAt hs` to the residue
field at `s` is the connected component of the identity of the fibre of `G`. -/
theorem range_pullback_fromSpecResidueField_map_identityComponentAtι :
    Set.range ((Over.pullback (S.fromSpecResidueField s)).mapGrp.map
        (G.identityComponentAtι hs)).hom.hom.left =
      connectedComponent (Over.pointValue (k := S.residueField s)
        η[((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X]) := by
  rw [range_pullback_map_identityComponentAtι]
  ext c
  exact G.fst_mem_identityComponentAtOpens_iff hs c

instance connectedSpace_fiber_identityComponentAt :
    ConnectedSpace ((G.identityComponentAt hs).X.hom.fiber s) := by
  -- The fibre over `s` is by definition the underlying scheme of the base change to the residue
  -- field.
  change ConnectedSpace ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj
    (G.identityComponentAt hs)).X.left
  have h : _root_.IsConnected (Set.range ((Over.pullback (S.fromSpecResidueField s)).mapGrp.map
      (G.identityComponentAtι hs)).hom.hom.left) := by
    rw [range_pullback_fromSpecResidueField_map_identityComponentAtι]
    exact isConnected_connectedComponent
  obtain ⟨_, x, -⟩ := h.nonempty
  rw [← Set.image_univ] at h
  exact connectedSpace_iff_univ.mpr ⟨⟨x, Set.mem_univ x⟩,
    ((Scheme.Hom.isOpenEmbedding _).isInducing.isPreconnected_image).mp h.isPreconnected⟩

/-- The base change of `G.identityComponentAt hs` to the residue field at `s` is connected. This
restates `connectedSpace_fiber_identityComponentAt` in the base-change form used by the field-level
API, such as `Grp.identityComponentLift`. -/
instance connectedSpace_pullback_fromSpecResidueField_identityComponentAt :
    ConnectedSpace ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj
      (G.identityComponentAt hs)).X.left :=
  -- The fibre over `s` is by definition the underlying scheme of the base change to the residue
  -- field.
  inferInstanceAs (ConnectedSpace ((G.identityComponentAt hs).X.hom.fiber s))

/-- The fibre of `G.identityComponentAt hs` over `s` is the identity component of the fibre of
`G` over `s`. -/
def identityComponentAtFiberIso :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.obj (G.identityComponentAt hs) ≅
      Grp.identityComponent (k := S.residueField s)
        ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G) :=
  -- Instance search does not find `isIso_identityComponentLift` here on its own: it has to
  -- identify the base `Spec (S.residueField s)` with `Spec (.of (S.residueField s))`, so the field
  -- is supplied explicitly.
  haveI := Grp.isIso_identityComponentLift (k := S.residueField s) _
    ((Over.pullback (S.fromSpecResidueField s)).mapGrp.map (G.identityComponentAtι hs))
  asIso (Grp.identityComponentLift (k := S.residueField s) _
    ((Over.pullback (S.fromSpecResidueField s)).mapGrp.map (G.identityComponentAtι hs)))

/-- The isomorphism `identityComponentAtFiberIso` identifies the base change of the inclusion of
`G.identityComponentAt hs` with the inclusion of the identity component of the fibre. -/
@[reassoc (attr := simp)]
theorem identityComponentAtFiberIso_hom_identityComponentι :
    (G.identityComponentAtFiberIso hs).hom ≫
        Grp.identityComponentι (k := S.residueField s)
          ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G) =
      (Over.pullback (S.fromSpecResidueField s)).mapGrp.map (G.identityComponentAtι hs) := by
  rw [identityComponentAtFiberIso, asIso_hom]
  exact Grp.identityComponentLift_identityComponentι (k := S.residueField s) _ _

/-- The inverse of `identityComponentAtFiberIso` identifies the inclusion of the identity component
of the fibre with the base change of the inclusion of `G.identityComponentAt hs`. -/
@[reassoc (attr := simp)]
theorem identityComponentAtFiberIso_inv_map_identityComponentAtι :
    (G.identityComponentAtFiberIso hs).inv ≫
        (Over.pullback (S.fromSpecResidueField s)).mapGrp.map (G.identityComponentAtι hs) =
      Grp.identityComponentι (k := S.residueField s)
        ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G) := by
  rw [Iso.inv_comp_eq, identityComponentAtFiberIso_hom_identityComponentι]

end BaseChange

/-- If the fibre of `G` over `s` is preconnected, then `G.identityComponentAt hs` is all of `G`.
This applies when `G` is geometrically connected over `S`, for instance to an abelian scheme. -/
theorem isIso_identityComponentAtι [PreconnectedSpace (G.X.hom.fiber s)] :
    IsIso (G.identityComponentAtι hs) := by
  -- The fibre of `G` over `s` is by definition the underlying scheme of its base change to the
  -- residue field.
  have : PreconnectedSpace ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X.left :=
    ‹PreconnectedSpace (G.X.hom.fiber s)›
  have : Surjective (G.identityComponentAtι hs).hom.hom.left := by
    refine ⟨fun x ↦ ?_⟩
    rw [← Set.mem_range, range_identityComponentAtι, SetLike.mem_coe,
      mem_identityComponentAtOpens_iff]
    intro c _
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ c
  exact isIso_of_isOpenImmersion_of_surjective _

section Functoriality

variable {G} {H K : Grp (Over S)} [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]

/-- A homomorphism of group schemes maps `G.identityComponentAt hs` into
`H.identityComponentAt hs`. -/
theorem range_identityComponentAtι_comp_subset (f : G ⟶ H) :
    Set.range (G.identityComponentAtι hs ≫ f).hom.hom.left ⊆ H.identityComponentAtOpens hs := by
  rw [Grp.comp_hom_hom, H.range_subset_identityComponentAtOpens_iff hs]
  -- The restriction of the inclusion of `G.identityComponentAt hs` over the fibre at `s` lands in
  -- the identity component of the fibre of `G`, and its composite with `f` is the restriction of
  -- the inclusion followed by the fibre of `f`.
  have hQ := (G.range_subset_identityComponentAtOpens_iff hs (G.identityComponentAtι hs).hom.hom).mp
    (by rw [range_identityComponentAtι])
  have h : (TauCeti.GroupScheme.baseChangePointMulEquiv (S.fromSpecResidueField s) H
      ((Over.pullback (S.fromSpecResidueField s)).obj (G.identityComponentAt hs).X)).symm
      ((Over.mapPullbackAdj (S.fromSpecResidueField s)).counit.app (G.identityComponentAt hs).X ≫
        (G.identityComponentAtι hs).hom.hom ≫ f.hom.hom) =
      (TauCeti.GroupScheme.baseChangePointMulEquiv (S.fromSpecResidueField s) G
        ((Over.pullback (S.fromSpecResidueField s)).obj (G.identityComponentAt hs).X)).symm
        ((Over.mapPullbackAdj (S.fromSpecResidueField s)).counit.app (G.identityComponentAt hs).X ≫
          (G.identityComponentAtι hs).hom.hom) ≫
        (Over.pullback (S.fromSpecResidueField s)).map f.hom.hom := by
    apply (TauCeti.GroupScheme.baseChangePointMulEquiv _ H _).injective
    rw [MulEquiv.apply_symm_apply]
    exact ((TauCeti.GroupScheme.baseChangePointMulEquiv_naturality_right _ _ f.hom.hom _).trans
      (by rw [MulEquiv.apply_symm_apply, Category.assoc])).symm
  rw [h]
  rintro _ ⟨t, rfl⟩
  -- The point `(Q ≫ (Over.pullback _).map f.hom.hom).left t` is by definition the image of
  -- `Q.left t` under the fibre of `f`; the two objects of the composite differ by unfolding
  -- `Functor.mapGrp`, which blocks rewriting with `Over.comp_left`.
  exact apply_mem_connectedComponent (k := S.residueField s) _
    ((Over.pullback (S.fromSpecResidueField s)).mapGrp.map f) (hQ ⟨t, rfl⟩)

/-- The homomorphism `G.identityComponentAt hs ⟶ H.identityComponentAt hs` induced by a
homomorphism `G ⟶ H`. -/
def identityComponentAtMap (f : G ⟶ H) : G.identityComponentAt hs ⟶ H.identityComponentAt hs :=
  H.identityComponentAtLift hs (G.identityComponentAtι hs ≫ f)
    (range_identityComponentAtι_comp_subset hs f)

/-- The homomorphism induced by `f` is the restriction of `f`. -/
@[reassoc (attr := simp)]
theorem identityComponentAtMap_identityComponentAtι (f : G ⟶ H) :
    identityComponentAtMap hs f ≫ H.identityComponentAtι hs = G.identityComponentAtι hs ≫ f :=
  H.identityComponentAtLift_identityComponentAtι hs _ _

/-- The identity of `G` induces the identity of `G.identityComponentAt hs`. -/
@[simp]
theorem identityComponentAtMap_id : identityComponentAtMap hs (𝟙 G) = 𝟙 _ := by
  rw [← cancel_mono (G.identityComponentAtι hs)]
  simp

/-- The construction `identityComponentAtMap` is compatible with composition. -/
@[reassoc (attr := simp)]
theorem identityComponentAtMap_comp (f : G ⟶ H) (g : H ⟶ K) :
    identityComponentAtMap hs f ≫ identityComponentAtMap hs g =
      identityComponentAtMap hs (f ≫ g) := by
  rw [← cancel_mono (K.identityComponentAtι hs)]
  simp

end Functoriality

end

end CategoryTheory.Grp
