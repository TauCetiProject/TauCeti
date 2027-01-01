/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.OpenImmersion
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing

/-!
# Adic spaces and open adic subspaces

An *adic space* is an object of `𝒱`, a pre-adic space whose structure presheaf is a sheaf, that
admits an open cover by affinoid adic spaces; since the restriction of a sheaf to an open subspace
is a sheaf, this is the condition that the object is sheafy and locally affinoid. Their full
subcategory of `𝒱^pre` is Wedhorn's category `(Adic)`, here `TauCeti.AdicSpace`.

This file proves that the adic-space structure passes to open subspaces. The open affinoid
subspaces of a restriction `X|_U` are the open affinoid subspaces of `X` contained in `U`: the
restriction of `X|_U` to an open `V` of `U` is the restriction of `X` to the image of `V`, since
both are open subspaces of `X` with the same image (`restrictRestrictIso`). From this and the fact
that rational subsets are open affinoid subspaces of an affinoid pre-adic space, the open affinoid
subspaces of a locally affinoid object form a basis of its topology (`isBasis_affinoidOpens`), so
the restriction of a locally affinoid object to an open is locally affinoid, and the restriction of
an adic space to an open, or more generally the source of an open immersion into an adic space, is
an adic space: the *open adic subspaces*.

In `(Adic)` the open adic subspace `X.restrict U` comes with its inclusion `X.ofRestrict U`, and a
morphism `f : X ⟶ Y` restricts to `restrictPreimage f V : f⁻¹(V) ⟶ V` over each open `V ⊆ Y`.
A morphism of adic spaces factors through an open immersion exactly when its image lies in the
image of the open immersion (`liftOfIsOpenImmersion`), and a commutative square with an open
immersion opposite a monomorphism is a pullback once the preimage of the image of the monomorphism
lies in the image of the open immersion (`isPullback_of_isOpenImmersion`). As for pre-adic
spaces, this follows Mathlib's scheme-level `AlgebraicGeometry.IsOpenImmersion.isPullback`, and
`restrictPreimage_id` and `restrictPreimage_comp` follow `AlgebraicGeometry.morphismRestrict_id`
and `AlgebraicGeometry.morphismRestrict_comp`.

The basis theorem also discharges the basis hypothesis of
`TauCeti.PreAdicSpace.isSheafy_of_isAdapted_of_isSheaf_affinoidOpens`: a pre-adic space in
Wedhorn's sense is sheafy exactly when its structure presheaf is a sheaf on its open affinoid
subspaces (`isPreAdic.isSheafy_iff`), the mechanism of Wedhorn's Remark 8.27.

## Main definitions

* `TauCeti.PreAdicSpace.isAdic`: the adic spaces among the objects of `𝒱^pre`.
* `TauCeti.AdicSpace`: Wedhorn's category `(Adic)`, the full subcategory of `𝒱^pre` of adic
  spaces.
* `TauCeti.AdicSpace.liftOfIsOpenImmersion`: the factorisation of a morphism of adic spaces
  through an open immersion whose image contains the image of the morphism.
* `TauCeti.AdicSpace.restrict`, `TauCeti.AdicSpace.ofRestrict`,
  `TauCeti.AdicSpace.restrictPreimage`, `TauCeti.AdicSpace.liftRestrict`: open adic subspaces
  `X.restrict U`, their canonical open immersions `X.ofRestrict U`, and restrictions of morphisms
  in `AdicSpace`.

## Main results

* `TauCeti.PreAdicSpace.isBasis_affinoidOpens`: the open affinoid subspaces of a locally affinoid
  object form a basis of its topology.
* `TauCeti.PreAdicSpace.isLocallyAffinoid_restrict`, `TauCeti.PreAdicSpace.isSheafy_restrict`,
  `TauCeti.PreAdicSpace.isAdic_restrict`: being locally affinoid, sheafy, or adic passes to
  restrictions to opens, and `TauCeti.PreAdicSpace.isAdic_of_isOpenImmersion`: to the source of
  an open immersion.
* `TauCeti.PreAdicSpace.isSheafy_restrict_of_range_subset`: if the restriction of `X` to an open
  is sheafy, so is its restriction to every smaller open.
* `TauCeti.AdicSpace.isOpenImmersion_of_comp`: cancellation for open immersions.
* `TauCeti.AdicSpace.isPullback_of_isOpenImmersion`: a commutative square of adic spaces with an
  open immersion opposite a monomorphism is a pullback once the preimage of the image of the
  monomorphism lies in the image of the open immersion.
* `TauCeti.PreAdicSpace.isPreAdic_restrict`: the restriction of a pre-adic space to an open is
  pre-adic.
* `TauCeti.PreAdicSpace.isLocallyAffinoid_of_jointly_surjective`: an object covered by open
  immersions from locally affinoid objects is locally affinoid.
* `TauCeti.PreAdicSpace.isPreAdic.isSheafy_iff`: a pre-adic space is sheafy exactly when its
  structure presheaf is a sheaf on its open affinoid subspaces.
* `TauCeti.PreAdicSpace.isPreAdic.isSheafy_of_forall_exists_le`,
  `TauCeti.PreAdicSpace.isPreAdic.isSheafy_of_directed`: a pre-adic space is sheafy if each open
  affinoid subspace lies in a sheafy open, for instance if it is exhausted by a directed family of
  sheafy opens.
* `TauCeti.ValuationSpectrum.isAdic_presentationLimitPreAdicSpace` and
  `TauCeti.ValuationSpectrum.isAdic_presentationLimitPreAdicSpace_of_isSheafyRing`: `Spa(A, A⁺)`
  with a sheaf structure presheaf — in particular, the adic spectrum of a sheafy Huber pair — is
  an adic space.
* `isSheafy_presentationLimitPreAdicSpace_restrict_of_isSheafyRing_completion`, in the namespace
  `TauCeti.ValuationSpectrum`: `Spa(A, A⁺)` is sheafy over every open contained in a rational
  subset `R(T/s)` for which `A⟨T/s⟩` is a sheafy ring.
* `TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_completionLocalization`: if the
  structure presheaf of `Spa(A, A⁺)` is a sheaf, so is that of every rational localisation
  `Spa(A⟨T/s⟩, A_U⁺)`.
* `TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_rationalLocalizationPair`: the same,
  for the rational localisation as a pair.
* `TauCeti.Huber.isSheafyForEveryPresentation_rationalLocalizationPair`: rational localisation
  preserves `TauCeti.Huber.IsSheafyForEveryPresentation`.
* `TauCeti.PreAdicSpace.isSheaf_of_restrict_iso`, `TauCeti.AdicSpace.isSheaf_of_restrict_iso`:
  transferring sheafiness from an open subspace across a chart isomorphism.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 8.22, Definition 8.26, Remark 8.27
  and §8.2.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace TauCeti

universe u

namespace PreAdicSpace

/-! ### Open subspaces of locally affinoid and sheafy objects -/

/-- **The open affinoid subspaces of a locally affinoid object form a basis of its topology.**
Every point lies in an open affinoid subspace `U`, which is isomorphic to some `Spa(A, A⁺)`, and
the open affinoid subspaces of `Spa(A, A⁺)` form a basis of its topology; they are carried to open
affinoid subspaces of `X` contained in `U`. -/
theorem isBasis_affinoidOpens {X : PreAdicSpace.{u}} (hX : isLocallyAffinoid X) :
    Opens.IsBasis X.affinoidOpens :=
  isBasis_propOpens isAffinoid (fun _ hY ↦
    let ⟨_, _, _, _, _, S, P, hP, ⟨e⟩⟩ := (isAffinoid_iff _).mp hY
    isBasis_propOpens_of_iso isAffinoid e
      (ValuationSpectrum.isBasis_affinoidOpens_presentationLimitPreAdicSpace P S.plus _ hP)) hX

variable {U : TopCat.{u}} {X : PreAdicSpace.{u}} {f : U ⟶ X.toTopCat} (h : IsOpenEmbedding f)

/-- The restriction of a locally affinoid object of `𝒱^pre` to an open is locally affinoid: the
open affinoid subspaces of `X` contained in the image of the open cover it. -/
theorem isLocallyAffinoid_restrict (hX : isLocallyAffinoid X) :
    isLocallyAffinoid (X.restrict h) :=
  exists_mem_propOpens_restrict h isAffinoid (isBasis_affinoidOpens hX)

/-- The restriction of a sheafy object of `𝒱^pre` to an open is sheafy, since the restriction of a
sheaf to an open subspace is a sheaf. -/
theorem isSheafy_restrict (hX : isSheafy X) : isSheafy (X.restrict h) := by
  unfold isSheafy
  rw [restrict_toPresheafedSpace, PresheafedSpace.restrict_presheaf]
  exact TopCat.Presheaf.isSheaf_of_isOpenEmbedding h hX

/-- If the restriction of `X` along an open embedding `g` is sheafy, then so is its restriction
along every open embedding `f` whose image lies in the image of `g`: `X|_f` is the restriction of
`X|_g` to the preimage of the image of `f`. -/
theorem isSheafy_restrict_of_range_subset {V : TopCat.{u}} {g : V ⟶ X.toTopCat}
    (hg : IsOpenEmbedding g) (hfg : Set.range f ⊆ Set.range g) (hX : isSheafy (X.restrict hg)) :
    isSheafy (X.restrict h) := by
  let W : Opens (X.restrict hg) := ⟨g ⁻¹' Set.range f, h.isOpenMap.isOpen_range.preimage
      g.hom.continuous_toFun⟩
  -- the image of `W` in `X` is the image of `f`; the open `W` of the restriction is an open of
  -- `V` only up to unfolding, so the image is compared pointwise rather than rewritten
  have hW : Set.range (Opens.inclusion' (hg.isOpenMap.functor.obj W)) = Set.range f := by
    rw [Opens.set_range_inclusion']
    ext y
    refine ⟨fun ⟨_, hv, hy⟩ ↦ hy ▸ hv, fun hy ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hfg hy
    exact ⟨v, hy, rfl⟩
  exact ObjectProperty.prop_of_iso isSheafy
    (restrictRestrictIso X hg W ≪≫ X.restrictIsoOfRangeEq _ h hW)
    (isSheafy_restrict W.isOpenEmbedding hX)

/-- **The restriction of a pre-adic space to an open is pre-adic.** It is locally affinoid, and its
open affinoid subspaces are the opens whose images are open affinoid subspaces of `X`, to which
the restricted structure presheaf is adapted (`TopCat.Presheaf.IsAdapted.restrict`). -/
theorem isPreAdic_restrict (hX : isPreAdic X) : isPreAdic (X.restrict h) := by
  refine ⟨isLocallyAffinoid_restrict h hX.isLocallyAffinoid, ?_⟩
  rw [show (X.restrict h).affinoidOpens = h.functor.obj ⁻¹' X.affinoidOpens from
    Set.ext (mem_propOpens_restrict_iff X h isAffinoid)]
  -- the structure presheaf of `X.restrict h` is `h.functor.op ⋙ X.presheaf` by definition
  -- (`PresheafedSpace.restrict_presheaf`); rewriting with it is blocked by the dependence of the
  -- family of opens on the carrier
  exact hX.isAdapted.restrict h

/-- The source of an open immersion into a locally affinoid object is locally affinoid. -/
theorem isLocallyAffinoid_of_isOpenImmersion {Y : PreAdicSpace.{u}} (hX : isLocallyAffinoid X)
    (f : Y ⟶ X) [IsOpenImmersion f] : isLocallyAffinoid Y :=
  ObjectProperty.prop_of_iso isLocallyAffinoid (IsOpenImmersion.isoRestrict f).symm
    (isLocallyAffinoid_restrict f.isOpenEmbedding hX)

/-- **An object of `𝒱^pre` covered by open immersions from locally affinoid objects is locally
affinoid.** A point `x = f i y` has an open affinoid neighbourhood in `U i`, which `f i` identifies
with an open affinoid subspace of `X` containing `x`. -/
theorem isLocallyAffinoid_of_jointly_surjective {ι : Type*} {U : ι → PreAdicSpace.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)] (hU : ∀ i, isLocallyAffinoid (U i))
    (hf : ∀ x : X, ∃ (i : ι) (y : U i), (f i).base y = x) : isLocallyAffinoid X := by
  intro x
  obtain ⟨i, y, rfl⟩ := hf x
  obtain ⟨V, hV, hyV⟩ := ObjectProperty.prop_of_iso isLocallyAffinoid
    (IsOpenImmersion.isoRestrict (f i)) (hU i) y
  exact ⟨_, (mem_propOpens_restrict_iff X (f i).isOpenEmbedding isAffinoid V).mp hV, y, hyV, rfl⟩

/-- The source of an open immersion into a sheafy object is sheafy. -/
theorem isSheafy_of_isOpenImmersion {Y : PreAdicSpace.{u}} (hX : isSheafy X) (f : Y ⟶ X)
    [IsOpenImmersion f] : isSheafy Y :=
  ObjectProperty.prop_of_iso isSheafy (IsOpenImmersion.isoRestrict f).symm
    (isSheafy_restrict f.isOpenEmbedding hX)

/-- **A pre-adic space is sheafy exactly when its structure presheaf is a sheaf on its open
affinoid subspaces**, for the topology restricted to them: the open affinoid subspaces form a basis
to which the structure presheaf is adapted. This is the mechanism of Wedhorn's Remark 8.27, which
produces adic spaces from pre-adic spaces covered by sheafy affinoids. -/
theorem isPreAdic.isSheafy_iff (hX : isPreAdic X) :
    isSheafy X ↔ Presheaf.IsSheaf
      ((inducedFunctor (Subtype.val : X.affinoidOpens → Opens X)).restrictedTopology
        (Opens.grothendieckTopology X))
      ((inducedFunctor (Subtype.val : X.affinoidOpens → Opens X)).op ⋙
        X.toPresheafedSpace.presheaf) :=
  TopCat.Presheaf.isSheaf_iff_of_isAdapted _ _ (isBasis_affinoidOpens hX.isLocallyAffinoid)
    hX.isAdapted

/-- **A pre-adic space is sheafy if each open affinoid subspace lies in a sheafy open.** If every
open affinoid subspace `V` of the pre-adic space `X` is contained in an open `U` with `X|_U`
sheafy, then `X` is sheafy. The structure presheaf is determined by its values on the open affinoid
subspaces, and the sheaf condition for a cover of `V` by open affinoid subspaces holds inside the
sheafy open `U`. -/
theorem isPreAdic.isSheafy_of_forall_exists_le (hX : isPreAdic X)
    (h : ∀ V ∈ X.affinoidOpens, ∃ U : Opens X, V ≤ U ∧ isSheafy (X.restrict U.isOpenEmbedding)) :
    isSheafy X :=
  -- `X|_U` is sheafy when `U.isOpenEmbedding.functor.op ⋙ X.presheaf` is a sheaf, by definition of
  -- the presheaf of a restriction (`PresheafedSpace.restrict_presheaf`)
  TopCat.Presheaf.isSheaf_of_isAdapted_of_forall_exists_le _ _
    (isBasis_affinoidOpens hX.isLocallyAffinoid) hX.isAdapted h

/-- **A pre-adic space exhausted by sheafy opens is sheafy.** If a directed family of opens `U i`
covers the pre-adic space `X` and every `X|_{U i}` is sheafy, then `X` is sheafy: an open affinoid
subspace is quasi-compact, so it lies in a single `U i`. -/
theorem isPreAdic.isSheafy_of_directed {ι : Type*} [Nonempty ι] (hX : isPreAdic X)
    {U : ι → Opens X} (hU : Directed (· ≤ ·) U) (hcov : iSup U = ⊤)
    (h : ∀ i, isSheafy (X.restrict (U i).isOpenEmbedding)) : isSheafy X := by
  refine hX.isSheafy_of_forall_exists_le fun V hV ↦ ?_
  obtain ⟨i, hi⟩ := (isCompact_of_mem_affinoidOpens hV).elim_directed_cover
    (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen)
    (by rw [← Opens.coe_iSup, hcov]; exact Set.subset_univ _)
    fun i j ↦ hU i j
  exact ⟨U i, hi, h i⟩

/-! ### Adic spaces -/

/-- **Adic spaces** (Wedhorn, Definition 8.22): the objects of `𝒱`, the sheafy objects of
`𝒱^pre`, that admit an open cover by affinoid adic spaces. Since the restriction of a sheafy object
to an open is sheafy (`isSheafy_restrict`), an open cover by affinoid adic spaces is the same as an
open cover by open affinoid subspaces: an adic space is a sheafy locally affinoid object of
`𝒱^pre`. Their full subcategory of `𝒱^pre` is Wedhorn's category `(Adic)`, `TauCeti.AdicSpace`. -/
def isAdic : ObjectProperty PreAdicSpace.{u} :=
  fun X ↦ isSheafy X ∧ isLocallyAffinoid X

theorem isAdic_iff : isAdic X ↔ isSheafy X ∧ isLocallyAffinoid X := Iff.rfl

theorem isAdic.isSheafy (hX : isAdic X) : isSheafy X := hX.1

theorem isAdic.isLocallyAffinoid (hX : isAdic X) : isLocallyAffinoid X := hX.2

theorem isAdic_le_isSheafy : isAdic.{u} ≤ isSheafy := fun _ hX ↦ hX.1

theorem isAdic_le_isLocallyAffinoid : isAdic.{u} ≤ isLocallyAffinoid := fun _ hX ↦ hX.2

/-- Being an adic space is invariant under isomorphism in `𝒱^pre`. -/
instance isAdic.instIsClosedUnderIsomorphisms : isAdic.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX :=
    ⟨ObjectProperty.prop_of_iso PreAdicSpace.isSheafy e hX.1,
      ObjectProperty.prop_of_iso PreAdicSpace.isLocallyAffinoid e hX.2⟩

/-- A sheafy affinoid pre-adic space, an affinoid adic space, is an adic space. -/
theorem isAdic_of_isAffinoid (hX : isAffinoid X) (hs : isSheafy X) : isAdic X :=
  ⟨hs, isLocallyAffinoid_of_isAffinoid hX⟩

/-- **The restriction of an adic space to an open is an adic space**: the open adic subspaces of
an adic space are its open subsets with the restricted structure. -/
theorem isAdic_restrict (hX : isAdic X) : isAdic (X.restrict h) :=
  ⟨isSheafy_restrict h hX.1, isLocallyAffinoid_restrict h hX.2⟩

/-- The source of an open immersion into an adic space is an adic space. -/
theorem isAdic_of_isOpenImmersion {Y : PreAdicSpace.{u}} (hX : isAdic X) (f : Y ⟶ X)
    [IsOpenImmersion f] : isAdic Y :=
  ⟨isSheafy_of_isOpenImmersion hX.1 f, isLocallyAffinoid_of_isOpenImmersion hX.2 f⟩

/-- **Every morphism of sheafy pre-adic spaces out of an empty space is an open immersion.** -/
theorem isOpenImmersion_of_isEmpty {X Y : PreAdicSpace.{u}} (f : Y ⟶ X) [IsEmpty Y]
    (hY : isSheafy Y) (hX : isSheafy X) : IsOpenImmersion f :=
  AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isOpenImmersion_of_isEmpty f.toHom hY hX

end PreAdicSpace

/-- Wedhorn's category `(Adic)` of adic spaces: the full subcategory of `𝒱^pre` whose objects are
the sheafy locally affinoid objects (`PreAdicSpace.isAdic`). -/
abbrev AdicSpace : Type (u + 1) :=
  PreAdicSpace.isAdic.{u}.FullSubcategory

namespace AdicSpace

/-- Adic spaces are objects of `𝒱`: the full inclusion of `(Adic)` into the category of sheafy
pre-adic spaces. -/
abbrev toSheafyPreAdicSpace : AdicSpace.{u} ⥤ SheafyPreAdicSpace.{u} :=
  ObjectProperty.ιOfLE PreAdicSpace.isAdic_le_isSheafy

variable {X Y Z : AdicSpace.{u}}

/-- `ObjectProperty.homMk` preserves open immersions of underlying pre-adic spaces. -/
instance isOpenImmersion_homMk (m : X.obj ⟶ Y.obj) [PreAdicSpace.IsOpenImmersion m] :
    PreAdicSpace.IsOpenImmersion (ObjectProperty.homMk m : X ⟶ Y).hom :=
  inferInstanceAs (PreAdicSpace.IsOpenImmersion m)

/-- Every morphism in `AdicSpace` out of an empty adic space is an open immersion. -/
instance (priority := 100) isOpenImmersion_of_isEmpty (f : Y ⟶ X) [IsEmpty Y.obj] :
    PreAdicSpace.IsOpenImmersion f.hom :=
  PreAdicSpace.isOpenImmersion_of_isEmpty f.hom Y.property.isSheafy X.property.isSheafy

/-- The open subspace `X|_U` of an adic space `X` associated to an open `U : Opens X.obj`, packaged
as an object of `AdicSpace`. Marked `abbrev` so `(X.restrict U).obj` reduces definitionally to
`X.obj.restrict U.isOpenEmbedding`. -/
noncomputable abbrev restrict (X : AdicSpace.{u}) (U : Opens X.obj) : AdicSpace.{u} :=
  ⟨X.obj.restrict U.isOpenEmbedding, PreAdicSpace.isAdic_restrict U.isOpenEmbedding X.property⟩

/-- The underlying pre-adic space of `X.restrict U` is `X.obj.restrict U.isOpenEmbedding`. -/
theorem restrict_obj (X : AdicSpace.{u}) (U : Opens X.obj) :
    (X.restrict U).obj = X.obj.restrict U.isOpenEmbedding :=
  (rfl)

/-- The canonical open immersion `X.restrict U ⟶ X` in `AdicSpace`. -/
noncomputable def ofRestrict (X : AdicSpace.{u}) (U : Opens X.obj) : X.restrict U ⟶ X :=
  ObjectProperty.homMk (X.obj.ofRestrict U.isOpenEmbedding)

@[simp]
theorem ofRestrict_hom (X : AdicSpace.{u}) (U : Opens X.obj) :
    (X.ofRestrict U).hom = X.obj.ofRestrict U.isOpenEmbedding :=
  (rfl)

/-- On underlying topological spaces, `X.ofRestrict U` is the open inclusion `U.inclusion'`. -/
theorem ofRestrict_base (X : AdicSpace.{u}) (U : Opens X.obj) :
    (X.ofRestrict U).hom.base = U.inclusion' := by
  rw [ofRestrict_hom, PreAdicSpace.ofRestrict_base]

/-- On points, `X.ofRestrict U` is the subtype coercion `U → X.obj`. -/
theorem ofRestrict_base_apply (X : AdicSpace.{u}) (U : Opens X.obj) (x : (X.restrict U).obj) :
    (X.ofRestrict U).hom.base x = x.val :=
  (congrArg (fun f ↦ f x) (ofRestrict_base X U)).trans (congrFun Opens.coe_inclusion' x)

instance (X : AdicSpace.{u}) (U : Opens X.obj) :
    PreAdicSpace.IsOpenImmersion (X.ofRestrict U).hom :=
  PreAdicSpace.IsOpenImmersion.ofRestrict X.obj U.isOpenEmbedding

/-- Any morphism in `AdicSpace` whose underlying morphism of pre-adic spaces is an open immersion is
a monomorphism in `AdicSpace`. -/
instance mono_of_isOpenImmersion (i : X ⟶ Y) [PreAdicSpace.IsOpenImmersion i.hom] : Mono i :=
  (ObjectProperty.ι PreAdicSpace.isAdic).mono_of_mono_map (inferInstanceAs (Mono i.hom))

/-- On underlying spaces, composition in `AdicSpace` is function composition. -/
theorem comp_hom_base (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g).hom.base = g.hom.base ∘ f.hom.base := by
  rw [ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.comp_base, TopCat.coe_comp]

/-- On underlying points, composition in `AdicSpace` is function composition. -/
@[simp]
theorem comp_hom_base_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj) :
    (f ≫ g).hom.base x = g.hom.base (f.hom.base x) := by
  rw [comp_hom_base, Function.comp_apply]

/-- The underlying map of an isomorphism of adic spaces is a homeomorphism. -/
theorem isHomeomorph_hom_base_of_isIso (f : X ⟶ Y) [IsIso f] : IsHomeomorph f.hom.base :=
  have : IsIso f.hom := (ObjectProperty.ι PreAdicSpace.isAdic).map_isIso f
  PreAdicSpace.isHomeomorph_base_of_isIso f.hom

/-- The restriction `X|_{f⁻¹(V)} ⟶ Y|_V` of a morphism `f : X ⟶ Y` of adic spaces over an open
`V : Opens Y.obj`. -/
noncomputable def restrictPreimage (f : X ⟶ Y) (V : Opens Y.obj) :
    X.restrict ((Opens.map f.hom.base).obj V) ⟶ Y.restrict V :=
  ObjectProperty.homMk (f.hom.restrictPreimage V)

@[simp]
theorem restrictPreimage_hom (f : X ⟶ Y) (V : Opens Y.obj) :
    (restrictPreimage f V).hom = f.hom.restrictPreimage V :=
  (rfl)

@[reassoc (attr := simp)]
theorem restrictPreimage_ofRestrict (f : X ⟶ Y) (V : Opens Y.obj) :
    restrictPreimage f V ≫ Y.ofRestrict V =
      X.ofRestrict ((Opens.map f.hom.base).obj V) ≫ f := by
  ext1
  exact f.hom.restrictPreimage_ofRestrict V

/-- Uniqueness of `restrictPreimage f V` as the morphism commuting with the open inclusions. -/
theorem restrictPreimage_uniq (f : X ⟶ Y) (V : Opens Y.obj)
    (g : X.restrict ((Opens.map f.hom.base).obj V) ⟶ Y.restrict V)
    (hg : g ≫ Y.ofRestrict V = X.ofRestrict ((Opens.map f.hom.base).obj V) ≫ f) :
    g = restrictPreimage f V := by
  ext1
  exact f.hom.restrictPreimage_uniq V g.hom (congrArg InducedCategory.Hom.hom hg)

/-- On points, `restrictPreimage f V` evaluates as `f.hom.base` with codomain restricted to `V`. -/
theorem restrictPreimage_base_apply (f : X ⟶ Y) (V : Opens Y.obj)
    (x : (X.restrict ((Opens.map f.hom.base).obj V)).obj) :
    (restrictPreimage f V).hom.base x = ⟨f.hom.base x.val, Opens.mem_map.mp x.property⟩ := by
  rw [restrictPreimage_hom, PreAdicSpace.Hom.restrictPreimage_base_apply]

/-- Compatibility of `restrictPreimage` with a commutative square `k ≫ v = u ≫ ι` in `AdicSpace`:
factorizations `vO` and `uO` of `v.hom` and `u.hom` through `Z.obj.ofRestrict O` and
`Z₀.obj.ofRestrict ((Opens.map ι.hom.base).obj O)` satisfy
`k.hom ≫ vO = uO ≫ ι.hom.restrictPreimage O`. -/
theorem comm_restrictPreimage_of_square {W W₀ Z Z₀ : AdicSpace.{u}}
    {k : W₀ ⟶ W} {v : W ⟶ Z} {u : W₀ ⟶ Z₀} {ι : Z₀ ⟶ Z} (hsq : k ≫ v = u ≫ ι)
    (O : Opens Z.obj) {vO : W.obj ⟶ Z.obj.restrict O.isOpenEmbedding}
    (hvO : vO ≫ Z.obj.ofRestrict O.isOpenEmbedding = v.hom)
    {uO : W₀.obj ⟶ Z₀.obj.restrict ((Opens.map ι.hom.base).obj O).isOpenEmbedding}
    (huO : uO ≫ Z₀.obj.ofRestrict ((Opens.map ι.hom.base).obj O).isOpenEmbedding = u.hom) :
    k.hom ≫ vO = uO ≫ ι.hom.restrictPreimage O := by
  refine (cancel_mono (Z.obj.ofRestrict O.isOpenEmbedding)).mp ?_
  simpa only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hvO,
    PreAdicSpace.Hom.restrictPreimage_ofRestrict, reassoc_of% huO] using
    congrArg InducedCategory.Hom.hom hsq

/-- Lifting a morphism `f : X ⟶ Y` restricted to `O ≤ f⁻¹(U)` across `Y.ofRestrict U` in
`AdicSpace`. -/
noncomputable def liftRestrict (f : X ⟶ Y) {O : Opens X.obj} {U : Opens Y.obj}
    (hOU : O ≤ (Opens.map f.hom.base).obj U) :
    X.restrict O ⟶ Y.restrict U :=
  ObjectProperty.homMk (f.hom.liftRestrict hOU)

@[simp]
theorem liftRestrict_hom (f : X ⟶ Y) {O : Opens X.obj} {U : Opens Y.obj}
    (hOU : O ≤ (Opens.map f.hom.base).obj U) :
    (liftRestrict f hOU).hom = f.hom.liftRestrict hOU :=
  (rfl)

@[reassoc (attr := simp)]
theorem liftRestrict_ofRestrict (f : X ⟶ Y) {O : Opens X.obj} {U : Opens Y.obj}
    (hOU : O ≤ (Opens.map f.hom.base).obj U) :
    liftRestrict f hOU ≫ Y.ofRestrict U = X.ofRestrict O ≫ f := by
  ext1
  exact f.hom.liftRestrict_ofRestrict hOU

/-- Uniqueness of `liftRestrict f hOU` as the morphism commuting with the open inclusions. -/
theorem liftRestrict_uniq (f : X ⟶ Y) {O : Opens X.obj} {U : Opens Y.obj}
    (hOU : O ≤ (Opens.map f.hom.base).obj U) (g : X.restrict O ⟶ Y.restrict U)
    (hg : g ≫ Y.ofRestrict U = X.ofRestrict O ≫ f) :
    g = liftRestrict f hOU := by
  ext1
  exact f.hom.liftRestrict_uniq hOU g.hom (congrArg InducedCategory.Hom.hom hg)

/-- On points, `liftRestrict f hOU` evaluates as `f.hom.base` with codomain restricted to `U`. -/
theorem liftRestrict_base_apply (f : X ⟶ Y) {O : Opens X.obj} {U : Opens Y.obj}
    (hOU : O ≤ (Opens.map f.hom.base).obj U) (x : (X.restrict O).obj) :
    (liftRestrict f hOU).hom.base x = ⟨f.hom.base x.val, hOU x.property⟩ := by
  rw [liftRestrict_hom, PreAdicSpace.Hom.liftRestrict_base_apply]

/-- Restrictions of composable morphisms compose to the restriction of the composite. -/
@[reassoc (attr := simp)]
theorem liftRestrict_comp_liftRestrict (f : X ⟶ Y) (g : Y ⟶ Z) {O : Opens X.obj}
    {U : Opens Y.obj} {V : Opens Z.obj} (hOU : O ≤ (Opens.map f.hom.base).obj U)
    (hUV : U ≤ (Opens.map g.hom.base).obj V) :
    liftRestrict f hOU ≫ liftRestrict g hUV =
      liftRestrict (f ≫ g) (hOU.trans ((Opens.map f.hom.base).monotone hUV)) :=
  liftRestrict_uniq _ _ _ (by simp)

/-- If `g` is a left inverse of `f`, then the restriction of `g` is a left inverse of the
restriction of `f`. -/
theorem liftRestrict_comp_liftRestrict_eq_id (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X)
    {O : Opens X.obj} {U : Opens Y.obj} (hOU : O ≤ (Opens.map f.hom.base).obj U)
    (hUO : U ≤ (Opens.map g.hom.base).obj O) :
    liftRestrict f hOU ≫ liftRestrict g hUO = 𝟙 _ := by
  rw [liftRestrict_comp_liftRestrict]
  exact (liftRestrict_uniq _ _ _ (by simp [hfg])).symm

open Limits

/-- Open immersions of adic spaces are stable under composition. -/
instance isOpenImmersion_comp {X Y Z : AdicSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [PreAdicSpace.IsOpenImmersion f.hom] [PreAdicSpace.IsOpenImmersion g.hom] :
    PreAdicSpace.IsOpenImmersion (f ≫ g).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom]
  infer_instance

section Lift

variable {X Y Z : AdicSpace.{u}} (f : X ⟶ Z) [PreAdicSpace.IsOpenImmersion f.hom] (g : Y ⟶ Z)

/-- For a morphism `f : X ⟶ Z` of adic spaces whose underlying morphism is an open immersion and a
morphism `g : Y ⟶ Z` whose image lies in the image of `f`, the morphism `Y ⟶ X` through which `g`
factors. -/
noncomputable def liftOfIsOpenImmersion (H : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    Y ⟶ X :=
  ObjectProperty.homMk (PreAdicSpace.IsOpenImmersion.lift f.hom g.hom H)

/-- The underlying morphism of pre-adic spaces of the factorization through an open immersion. -/
@[simp]
theorem liftOfIsOpenImmersion_hom (H : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    (liftOfIsOpenImmersion f g H).hom = PreAdicSpace.IsOpenImmersion.lift f.hom g.hom H :=
  (rfl)

/-- Composing the factorization with the open immersion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem liftOfIsOpenImmersion_fac (H : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    liftOfIsOpenImmersion f g H ≫ f = g := by
  ext1
  exact PreAdicSpace.IsOpenImmersion.lift_fac _ _ _

/-- The factorization through an open immersion is unique. -/
theorem liftOfIsOpenImmersion_uniq (H : Set.range g.hom.base ⊆ Set.range f.hom.base) (l : Y ⟶ X)
    (hl : l ≫ f = g) : l = liftOfIsOpenImmersion f g H := by
  rw [← cancel_mono f, hl, liftOfIsOpenImmersion_fac]

/-- The factorization of an open immersion through another open immersion is an open
immersion. -/
instance isOpenImmersion_liftOfIsOpenImmersion [PreAdicSpace.IsOpenImmersion g.hom]
    (H : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    PreAdicSpace.IsOpenImmersion (liftOfIsOpenImmersion f g H).hom := by
  rw [liftOfIsOpenImmersion_hom]
  infer_instance

/-- A morphism factors through an open immersion exactly when its image lies in the image of the
open immersion. -/
theorem exists_comp_eq_iff_of_isOpenImmersion :
    (∃ l : Y ⟶ X, l ≫ f = g) ↔ Set.range g.hom.base ⊆ Set.range f.hom.base := by
  refine ⟨?_, fun H ↦ ⟨liftOfIsOpenImmersion f g H, liftOfIsOpenImmersion_fac f g H⟩⟩
  rintro ⟨l, rfl⟩
  rw [comp_hom_base]
  exact Set.range_comp_subset_range _ _

end Lift

/-- **Cancellation for open immersions**: if `f ≫ g` and `g` are open immersions, so is `f`. -/
theorem isOpenImmersion_of_comp {X Y Z : AdicSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [PreAdicSpace.IsOpenImmersion g.hom] [PreAdicSpace.IsOpenImmersion (f ≫ g).hom] :
    PreAdicSpace.IsOpenImmersion f.hom := by
  have H : Set.range (f ≫ g).hom.base ⊆ Set.range g.hom.base :=
    (exists_comp_eq_iff_of_isOpenImmersion g (f ≫ g)).mp ⟨f, rfl⟩
  rw [liftOfIsOpenImmersion_uniq g (f ≫ g) H f rfl]
  infer_instance

/-- **Pullback criterion along an open immersion of adic spaces.** A commutative square of adic
spaces whose left side `iU` is an open immersion and whose right side `iV` is a monomorphism is a
pullback square as soon as every point of `X` mapped by `g` into the image of `iV` lies in the
image of `iU`. This is the analogue of `AlgebraicGeometry.IsOpenImmersion.isPullback` for
schemes. -/
theorem isPullback_of_isOpenImmersion {U V X Y : AdicSpace.{u}} (f : U ⟶ V) (iU : U ⟶ X)
    (iV : V ⟶ Y) (g : X ⟶ Y) [PreAdicSpace.IsOpenImmersion iU.hom] [Mono iV]
    (w : f ≫ iV = iU ≫ g)
    (hrange : g.hom.base ⁻¹' Set.range iV.hom.base ⊆ Set.range iU.hom.base) :
    IsPullback f iU iV g := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) ?_
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  have hs : Set.range s.snd.hom.base ⊆ Set.range iU.hom.base := by
    rintro _ ⟨t, rfl⟩
    exact hrange ⟨s.fst.hom.base t, congrArg (fun φ : s.pt ⟶ Y ↦ φ.hom.base t) s.condition⟩
  refine ⟨liftOfIsOpenImmersion iU s.snd hs, ?_, liftOfIsOpenImmersion_fac _ _ _,
    fun {m} _ hm ↦ liftOfIsOpenImmersion_uniq _ _ _ m hm⟩
  rw [← cancel_mono iV, PullbackCone.mk_fst, Category.assoc, w,
    liftOfIsOpenImmersion_fac_assoc, s.condition]

section Restrict

variable (X : AdicSpace.{u}) (U : Opens X.obj)

/-- The image of the inclusion of an open adic subspace is the open subset. -/
-- Not a simp lemma: `ofRestrict_hom` already simplifies the underlying morphism.
theorem range_ofRestrict : Set.range (X.ofRestrict U).hom.base = U := by
  rw [ofRestrict_hom, PreAdicSpace.ofRestrict_base]
  exact Opens.set_range_inclusion' U

variable {X U} in
/-- The image of an isomorphism onto an open adic subspace, followed by the inclusion, is the open
subset. -/
theorem range_comp_ofRestrict_of_isIso {T : AdicSpace.{u}} (e : T ⟶ X.restrict U) [IsIso e] :
    Set.range (e ≫ X.ofRestrict U).hom.base = U := by
  rw [comp_hom_base, (isHomeomorph_hom_base_of_isIso e).surjective.range_comp, range_ofRestrict]

/-- The open adic subspace on the whole space is the space itself. -/
noncomputable def restrictTopIso : X.restrict ⊤ ≅ X :=
  ObjectProperty.isoMk _ X.obj.restrictTopIso

/-- The isomorphism `restrictTopIso` is the inclusion of the open adic subspace. -/
@[simp]
theorem restrictTopIso_hom : X.restrictTopIso.hom = X.ofRestrict ⊤ := by
  ext1
  exact X.obj.restrictTopIso_hom

/-- The inverse of `restrictTopIso` followed by the inclusion of the open adic subspace on `⊤` is
the identity of `X`. -/
@[reassoc (attr := simp)]
theorem restrictTopIso_inv_ofRestrict : X.restrictTopIso.inv ≫ X.ofRestrict ⊤ = 𝟙 X := by
  rw [← restrictTopIso_hom, Iso.inv_hom_id]

/-- The inclusion of the open adic subspace on `⊤` followed by the inverse of `restrictTopIso` is
the identity of `X.restrict ⊤`. -/
@[reassoc (attr := simp)]
theorem ofRestrict_restrictTopIso_inv : X.ofRestrict ⊤ ≫ X.restrictTopIso.inv = 𝟙 _ := by
  rw [← restrictTopIso_hom, Iso.hom_inv_id]

instance : IsIso (X.ofRestrict ⊤) := by
  rw [← restrictTopIso_hom]
  infer_instance

/-- Restricting an open adic subspace `X|_U` to an open `V` of `U` is restricting `X` to the image
of `V` in `X`. -/
noncomputable def restrictRestrictIso (V : Opens (X.restrict U).obj) :
    (X.restrict U).restrict V ≅ X.restrict (U.isOpenEmbedding.isOpenMap.functor.obj V) :=
  ObjectProperty.isoMk _ (X.obj.restrictRestrictIso U.isOpenEmbedding V)

/-- The underlying isomorphism of pre-adic spaces of `restrictRestrictIso`. -/
@[simp]
theorem restrictRestrictIso_hom_hom (V : Opens (X.restrict U).obj) :
    (X.restrictRestrictIso U V).hom.hom = (X.obj.restrictRestrictIso U.isOpenEmbedding V).hom :=
  (rfl)

/-- The underlying isomorphism of pre-adic spaces of `restrictRestrictIso`. -/
@[simp]
theorem restrictRestrictIso_inv_hom (V : Opens (X.restrict U).obj) :
    (X.restrictRestrictIso U V).inv.hom = (X.obj.restrictRestrictIso U.isOpenEmbedding V).inv :=
  (rfl)

/-- The nested-restriction isomorphism commutes with the inclusions into `X`. -/
@[reassoc (attr := simp)]
theorem restrictRestrictIso_hom_ofRestrict (V : Opens (X.restrict U).obj) :
    (X.restrictRestrictIso U V).hom ≫ X.ofRestrict _ =
      (X.restrict U).ofRestrict V ≫ X.ofRestrict U := by
  ext1
  exact X.obj.restrictRestrictIso_hom_ofRestrict U.isOpenEmbedding V

/-- The inverse nested-restriction isomorphism commutes with the inclusions into `X`. -/
@[reassoc (attr := simp)]
theorem restrictRestrictIso_inv_ofRestrict (V : Opens (X.restrict U).obj) :
    (X.restrictRestrictIso U V).inv ≫ (X.restrict U).ofRestrict V ≫ X.ofRestrict U =
      X.ofRestrict _ := by
  rw [Iso.inv_comp_eq, restrictRestrictIso_hom_ofRestrict]

variable {X} {T : AdicSpace.{u}}

/-- A morphism factors through the open adic subspace on `U` exactly when its image lies in
`U`. -/
theorem exists_comp_ofRestrict_eq_iff (g : T ⟶ X) :
    (∃ l : T ⟶ X.restrict U, l ≫ X.ofRestrict U = g) ↔ Set.range g.hom.base ⊆ U := by
  rw [exists_comp_eq_iff_of_isOpenImmersion, range_ofRestrict]

end Restrict

section RestrictPreimage

variable {X Y Z : AdicSpace.{u}} (f : X ⟶ Y) (V : Opens Y.obj)

/-- Restricting the identity over an open gives the identity. -/
@[simp]
theorem restrictPreimage_id (U : Opens X.obj) : restrictPreimage (𝟙 X) U = 𝟙 _ :=
  (restrictPreimage_uniq _ _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)).symm

/-- Restricting a composite over an open is composing the restrictions. -/
theorem restrictPreimage_comp (g : Y ⟶ Z) (W : Opens Z.obj) :
    restrictPreimage (f ≫ g) W =
      restrictPreimage f ((Opens.map g.hom.base).obj W) ≫ restrictPreimage g W :=
  (restrictPreimage_uniq _ _ _ (by simp)).symm

/-- The restriction of an isomorphism of adic spaces over an open is an isomorphism. -/
instance isIso_restrictPreimage [IsIso f] : IsIso (restrictPreimage f V) := by
  have : IsIso f.hom := inferInstanceAs (IsIso ((ObjectProperty.ι PreAdicSpace.isAdic).map f))
  have : IsIso ((ObjectProperty.ι PreAdicSpace.isAdic).map (restrictPreimage f V)) := by
    rw [ObjectProperty.ι_map, restrictPreimage_hom]
    -- `AdicSpace.restrict` unfolds to `PreAdicSpace.restrict` only at default transparency
    exact inferInstanceAs (IsIso (f.hom.restrictPreimage V))
  exact isIso_of_fully_faithful (ObjectProperty.ι PreAdicSpace.isAdic) _

/-- The restriction of an open immersion of adic spaces over an open is an open immersion. -/
instance isOpenImmersion_restrictPreimage [PreAdicSpace.IsOpenImmersion f.hom] :
    PreAdicSpace.IsOpenImmersion (restrictPreimage f V).hom := by
  rw [restrictPreimage_hom]
  -- `AdicSpace.restrict` unfolds to `PreAdicSpace.restrict` only at default transparency
  exact inferInstanceAs (PreAdicSpace.IsOpenImmersion (f.hom.restrictPreimage V))

end RestrictPreimage

end AdicSpace

namespace ValuationSpectrum

open Huber

section

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
  (hP : P.ringOfDefinition ≤ Aplus)

/-- The presentation-limit pre-adic space of `(A, A⁺)` is sheafy exactly when its
presentation-limit presheaf is a sheaf. -/
theorem isSheafy_presentationLimitPreAdicSpace_iff :
    PreAdicSpace.isSheafy (presentationLimitPreAdicSpace P Aplus hAplus hP) ↔
      Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
        (presentationLimitPresheaf P Aplus) :=
  Iff.rfl

/-- **`Spa(A, A⁺)` with a sheaf structure presheaf is an adic space**, an affinoid adic space: it
is locally affinoid, being a pre-adic space. -/
theorem isAdic_presentationLimitPreAdicSpace
    (hs : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus)) :
    PreAdicSpace.isAdic (presentationLimitPreAdicSpace P Aplus hAplus hP) :=
  ⟨hs, (isPreAdic_presentationLimitPreAdicSpace P Aplus hAplus hP).isLocallyAffinoid⟩

include hAplus hP in
/-- **Rational localisation preserves the sheaf condition**: if the structure presheaf of
`Spa(A, A⁺)` is a sheaf and `T` spans an open ideal, then the structure presheaf of
`Spa(A⟨T/s⟩, A_U⁺)` is a sheaf. By Wedhorn's Remark 8.8
(`presentationLimitPreAdicSpaceLocIso`), `Spa(A⟨T/s⟩, A_U⁺)` is isomorphic in `𝒱^pre` to the
restriction of `Spa(A, A⁺)` to `R(T/s)`, and the restriction of a sheaf to an open is a sheaf. -/
theorem isSheaf_presentationLimitPresheaf_completionLocalization (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hs : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus)) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    Presheaf.IsSheaf
      (Opens.grothendieckTopology ↥(spa (P.completedPlusSubring Aplus T s S hden)))
      (presentationLimitPresheaf (P.completionLocalization T s S hden)
        (P.completedPlusSubring Aplus T s S hden)) :=
  letI := P.locUniformSpace T s S hden
  letI := P.isUniformAddGroup_locUniformSpace T s S hden
  letI := P.isTopologicalRing_locUniformSpace T s S hden
  ObjectProperty.prop_of_iso PreAdicSpace.isSheafy
    (presentationLimitPreAdicSpaceLocIso P Aplus T s S hden hAplus hP hT)
    (PreAdicSpace.isSheafy_restrict _ hs)

end

open Huber.PairOfDefinition PreAdicSpace in
/-- If `T` spans an open ideal and the structure presheaf of `Spa(A, A⁺)` is a sheaf, then so is the
structure presheaf of `Spa` of the rational localisation `(A⟨T/s⟩, A_U⁺)`, as a pair
(`PairOfDefinition.rationalLocalizationPair`). -/
theorem isSheaf_presentationLimitPresheaf_rationalLocalizationPair {A : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus) (T : Finset A) (s : A)
    (L : Type u) [CommRing L] [Algebra A L] [IsLocalization.Away s L]
    (hden : P.HasDenominatorPower T s L) (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa U.plus))
      (presentationLimitPresheaf P U.plus)) :
    letI := P.locUniformSpace T s L hden
    letI := P.isUniformAddGroup_locUniformSpace T s L hden
    letI := P.isTopologicalRing_locUniformSpace T s L hden
    letI := P.isHuberRing_completion_locTopology T s L hden
    Presheaf.IsSheaf
      (Opens.grothendieckTopology ↥(spa (P.rationalLocalizationPair U hP T s L hden).plus))
      (presentationLimitPresheaf (P.completionLocalization T s L hden)
        (P.rationalLocalizationPair U hP T s L hden).plus) := by
  let _ := P.locUniformSpace T s L hden
  have _ := P.isUniformAddGroup_locUniformSpace T s L hden
  have _ := P.isTopologicalRing_locUniformSpace T s L hden
  have _ := P.isHuberRing_completion_locTopology T s L hden
  rw [rationalLocalizationPair_plus]
  exact isSheaf_presentationLimitPresheaf_completionLocalization P U.plus
    U.isRingOfIntegralElements.isPowerBounded_of_mem hP T s L hden hT hsheaf

/-- Rational localisation preserves `TauCeti.Huber.IsSheafyForEveryPresentation`. -/
theorem _root_.TauCeti.Huber.isSheafyForEveryPresentation_rationalLocalizationPair {A : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (P : PairOfDefinition A)
    (S : Pair A) (hP : P.ringOfDefinition ≤ S.plus) (T : Finset A) (s : A) (L : Type u)
    [CommRing L] [Algebra A L] [IsLocalization.Away s L] (hden : P.HasDenominatorPower T s L)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (hS : IsSheafyForEveryPresentation S.plus) :
    letI := P.locUniformSpace T s L hden
    haveI := P.isUniformAddGroup_locUniformSpace T s L hden
    haveI := P.isTopologicalRing_locUniformSpace T s L hden
    haveI := P.isHuberRing_completion_locTopology T s L hden
    IsSheafyForEveryPresentation (P.rationalLocalizationPair S hP T s L hden).plus :=
  letI := P.locUniformSpace T s L hden
  haveI := P.isUniformAddGroup_locUniformSpace T s L hden
  haveI := P.isTopologicalRing_locUniformSpace T s L hden
  haveI := P.isHuberRing_completion_locTopology T s L hden
  (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf _).mpr
    ⟨(P.rationalLocalizationPair S hP T s L hden).isRingOfIntegralElements,
      isSheaf_presentationLimitPresheaf_rationalLocalizationPair P S hP T s L hden hT
        (hS.isSheaf P hP)⟩

/-- **The adic spectrum of a sheafy Huber pair is an affinoid adic space.** The ring need not be
complete, Hausdorff, or Tate. -/
theorem isAdic_presentationLimitPreAdicSpace_of_isSheafyRing {A : Type u} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsHuberRing A]
    (P : PairOfDefinition A) {Aplus : Subring A} (hAplus : IsRingOfIntegralElements Aplus)
    (hP : P.ringOfDefinition ≤ Aplus) (hA : IsSheafyRing A) :
    PreAdicSpace.isAdic
      (presentationLimitPreAdicSpace P Aplus hAplus.isPowerBounded_of_mem hP) :=
  isAdic_presentationLimitPreAdicSpace P Aplus hAplus.isPowerBounded_of_mem hP
    (isSheaf_presentationLimitPresheaf_of_isSheafyRing P hAplus hP hA)

/-- **`Spa(A, A⁺)` is sheafy over a rational subset whose localisation is a sheafy ring**: if `T`
spans an open ideal and `A⟨T/s⟩`, the completion of a localisation `S` of `A` away from `s`, is a
sheafy Huber ring, then the restriction of `Spa(A, A⁺)` along any open embedding with image in
`R(T/s)` is sheafy. The sheaf condition on `Spa(A, A⁺)` itself is not assumed. -/
theorem isSheafy_presentationLimitPreAdicSpace_restrict_of_isSheafyRing_completion {A : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (P : PairOfDefinition A)
    {Aplus : Subring A} (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) {T : Finset A} {s : A} (S : Type u) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : P.HasDenominatorPower T s S)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hS : letI := P.locUniformSpace T s S hden
      haveI := P.isUniformAddGroup_locUniformSpace T s S hden
      haveI := P.isTopologicalRing_locUniformSpace T s S hden
      haveI := P.isHuberRing_completion_locTopology T s S hden
      IsSheafyRing (UniformSpace.Completion S))
    {U : TopCat.{u}} {f : U ⟶ TopCat.of (spa Aplus)} (hf : IsOpenEmbedding f)
    (hfT : ∀ x, (f x).val ∈ rationalSubset Aplus T s) :
    PreAdicSpace.isSheafy
      ((presentationLimitPreAdicSpace P Aplus hAplus hP).restrict hf) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isHuberRing_completion_locTopology T s S hden
  have hplus := P.isRingOfIntegralElements_completedPlusSubring Aplus
    (fun j _ ↦ hP j.property) hAplus T s S hden
  have hrange : Set.range f ⊆ Set.range (spaComapLocHom P Aplus T s S hden) := by
    rw [coe_spaComapLocHom, range_spaComapLoc P Aplus hP]
    rintro _ ⟨x, rfl⟩
    exact mem_spaBasicOpen.mpr (hfT x)
  exact PreAdicSpace.isSheafy_restrict_of_range_subset hf
    (isOpenEmbedding_spaComapLocHom P Aplus hP T s S hden) hrange
    (ObjectProperty.prop_of_iso PreAdicSpace.isSheafy
      (presentationLimitPreAdicSpaceLocIso P Aplus T s S hden hAplus hP hT).symm
      (isAdic_presentationLimitPreAdicSpace_of_isSheafyRing _ hplus
        (P.completionLocalization_ringOfDefinition_le_completedPlusSubring Aplus hP T s _ hden)
        hS).isSheafy)

end ValuationSpectrum

namespace PreAdicSpace

open Huber ValuationSpectrum

/-- Transfer sheafiness from a sheafy pre-adic space `X` restricted to `V` across a `PreAdicSpace`
chart isomorphism `X.restrict V ≅ Spa(A, A⁺)`. -/
theorem isSheaf_of_restrict_iso {X : PreAdicSpace.{u}} {V : Opens X} (hX : isSheafy X)
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {SA : Pair A} (PA : PairOfDefinition A) (hPA : PA.ringOfDefinition ≤ SA.plus)
    (eV₀ : X.restrict V.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PA SA.plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        hPA) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa SA.plus))
      (presentationLimitPresheaf PA SA.plus) :=
  (isSheafy_presentationLimitPreAdicSpace_iff PA SA.plus _ hPA).mp
    (ObjectProperty.prop_of_iso PreAdicSpace.isSheafy eV₀
      (PreAdicSpace.isSheafy_restrict V.isOpenEmbedding hX))

end PreAdicSpace

namespace AdicSpace

open Huber PreAdicSpace ValuationSpectrum

/-- Transfer sheafiness from an open adic subspace `S.restrict V` across a `PreAdicSpace` chart
isomorphism `S.obj.restrict V ≅ Spa(A, A⁺)`. -/
theorem isSheaf_of_restrict_iso {S : AdicSpace.{u}} {V : Opens S.obj}
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {SA : Pair A} (PA : PairOfDefinition A) (hPA : PA.ringOfDefinition ≤ SA.plus)
    (eV₀ : S.obj.restrict V.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PA SA.plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        hPA) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa SA.plus))
      (presentationLimitPresheaf PA SA.plus) :=
  PreAdicSpace.isSheaf_of_restrict_iso S.property.isSheafy PA hPA eV₀

end AdicSpace

end TauCeti

end
