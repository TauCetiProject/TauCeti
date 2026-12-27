/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ClosedImmersion

import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Maps.Proper.LocalAtTarget

/-!
# Separated, proper and finite morphisms of complex analytic spaces

The underlying space of a complex analytic space need not be Hausdorff, so separatedness and
properness are conditions on morphisms. A morphism `f : X ⟶ Y` of complex analytic spaces is

* *separated* if its diagonal `X ⟶ X ×_Y X` is a closed immersion
  (`TauCeti.ComplexAnalyticSpace.IsSeparated`),
* *proper* if it is separated and, over every Hausdorff open subset `V` of `Y`, the inverse images
  of compact subsets of `V` are compact (`TauCeti.ComplexAnalyticSpace.IsProper`),
* *finite* if it is proper and has finite fibres (`TauCeti.ComplexAnalyticSpace.IsFinite`).

The fibre product `X ×_Y X` is the one in the category of complex analytic spaces, not a fibre
product of locally ringed spaces. Its existence is part of the definition of a separated morphism.

Every point of a complex analytic space has a Hausdorff locally compact open neighbourhood
(`TauCeti.ComplexAnalyticSpace.exists_opens_t2Space_locallyCompactSpace`), so a separated morphism
is proper exactly when its underlying continuous map is proper in the sense of Mathlib's
`IsProperMap`, that is, universally closed
(`TauCeti.ComplexAnalyticSpace.isProper_iff_isProperMap`).

## Main definitions

* `TauCeti.ComplexAnalyticSpace.IsSeparated`, `TauCeti.ComplexAnalyticSpace.IsProper` and
  `TauCeti.ComplexAnalyticSpace.IsFinite`.

## Main results

* `TauCeti.ComplexAnalyticSpace.isSeparated_iff_of_isPullback`: separatedness may be tested on any
  fibre product `X ×_Y X`.
* `TauCeti.ComplexAnalyticSpace.isProper_iff_isProperMap`: a morphism is proper exactly when it is
  separated and its underlying continuous map is proper.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII, §3.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

namespace TauCeti.ComplexAnalyticSpace

variable {X Y : ComplexAnalyticSpace.{u}}

/-- A morphism `f : X ⟶ Y` of complex analytic spaces is **separated** if the fibre product
`X ×_Y X` exists in complex analytic spaces and the diagonal `X ⟶ X ×_Y X` is a closed immersion. -/
class IsSeparated (f : X ⟶ Y) : Prop where
  /-- The fibre product of a separated morphism with itself exists, and the diagonal is a closed
  immersion. -/
  exists_isClosedImmersion_diagonal : ∃ _ : HasPullback f f,
    LocallyRingedSpace.IsClosedImmersion (pullback.diagonal f).hom.left

/-- The fibre product of a separated morphism with itself exists. -/
theorem IsSeparated.hasPullback (f : X ⟶ Y) [h : IsSeparated f] : HasPullback f f :=
  h.exists_isClosedImmersion_diagonal.choose

/-- An isomorphism of complex analytic spaces is an isomorphism of locally ringed spaces. -/
instance isIso_hom_left (f : X ⟶ Y) [IsIso f] : IsIso f.hom.left :=
  inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f))

/-- **Separatedness on a chosen fibre product.** If `P` is a fibre product of `f : X ⟶ Y` with
itself, then `f` is separated exactly when the diagonal `X ⟶ P` is a closed immersion. -/
theorem isSeparated_iff_of_isPullback {P : ComplexAnalyticSpace.{u}} {f : X ⟶ Y} {p q : P ⟶ X}
    (h : IsPullback p q f f) {δ : X ⟶ P} (hp : δ ≫ p = 𝟙 X) (hq : δ ≫ q = 𝟙 X) :
    IsSeparated f ↔ LocallyRingedSpace.IsClosedImmersion δ.hom.left := by
  have := h.hasPullback
  have hδ : δ ≫ h.isoPullback.hom = pullback.diagonal f := by
    ext1 <;> simp [hp, hq]
  have hδ' : pullback.diagonal f ≫ h.isoPullback.inv = δ := by
    rw [← hδ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  constructor
  · rintro ⟨_, hf⟩
    rw [← hδ']
    exact LocallyRingedSpace.IsClosedImmersion.comp (pullback.diagonal f).hom.left
      h.isoPullback.inv.hom.left
  · refine fun hδc ↦ ⟨this, ?_⟩
    rw [← hδ]
    exact LocallyRingedSpace.IsClosedImmersion.comp δ.hom.left h.isoPullback.hom.hom.left

/-- A morphism `f : X ⟶ Y` of complex analytic spaces is **proper** if it is separated and, for
every Hausdorff open subset `V` of `Y`, the inverse image of every compact subset of `V` is
compact. The space `Y` itself need not be Hausdorff. -/
class IsProper (f : X ⟶ Y) : Prop extends IsSeparated f where
  /-- Over a Hausdorff open subset of the target, inverse images of compact sets under a proper
  morphism are compact. -/
  isCompact_preimage : ∀ V : Opens Y.obj.left, T2Space V → ∀ K ⊆ (V : Set Y.obj.left),
    IsCompact K → IsCompact (f.hom.left.base ⁻¹' K)

/-- A morphism of complex analytic spaces is **finite** if it is proper with finite fibres. -/
class IsFinite (f : X ⟶ Y) : Prop extends IsProper f where
  /-- The fibres of a finite morphism are finite. -/
  finite_preimage_singleton : ∀ y, (f.hom.left.base ⁻¹' {y}).Finite

/-- **Complex analytic spaces are locally Hausdorff and locally compact.** -/
theorem exists_opens_t2Space_locallyCompactSpace (x : X.obj.left) :
    ∃ V : Opens X.obj.left, x ∈ V ∧ T2Space V ∧ LocallyCompactSpace V := by
  obtain ⟨n, U, J, -, f, hf, hx⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion X.obj).mp X.property x
  have he : IsOpenEmbedding f.left.base :=
    PresheafedSpace.IsOpenImmersion.base_open (f := f.left.toHom)
  let e : ULift.{u} (closedAnalyticSubspace.zeroLocus J) ≃ₜ Set.range f.left.base :=
    he.toIsEmbedding.toHomeomorph
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : LocallyCompactSpace (closedAnalyticSubspace.zeroLocus J) :=
    (closedAnalyticSubspace.isClosed_zeroLocus J).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace (ULift.{u} (closedAnalyticSubspace.zeroLocus J)) :=
    Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace
  exact ⟨⟨_, he.isOpen_range⟩, hx, e.t2Space, e.symm.isClosedEmbedding.locallyCompactSpace⟩

/-- **Proper morphisms are universally closed.** A morphism of complex analytic spaces is proper
exactly when it is separated and its underlying continuous map is proper. -/
theorem isProper_iff_isProperMap {f : X ⟶ Y} :
    IsProper f ↔ IsSeparated f ∧ IsProperMap f.hom.left.base := by
  refine ⟨fun h ↦ ⟨h.toIsSeparated, ?_⟩, fun ⟨h, hf⟩ ↦
    { h with isCompact_preimage := fun _ _ _ _ hK ↦ hf.isCompact_preimage hK }⟩
  refine f.hom.left.base.hom.continuous.isProperMap_of_locally fun y ↦ ?_
  obtain ⟨V, hyV, hV, hV'⟩ := exists_opens_t2Space_locallyCompactSpace y
  have : T2Space (V : Set Y.obj.left) := hV
  have : LocallyCompactSpace (V : Set Y.obj.left) := hV'
  refine ⟨V, hyV, isProperMap_iff_isCompact_preimage.mpr
    ⟨f.hom.left.base.hom.continuous.restrictPreimage, fun K hK ↦ ?_⟩⟩
  have hK' := h.isCompact_preimage V hV (Subtype.val '' K) (Subtype.coe_image_subset _ _)
    (hK.image continuous_subtypeVal)
  rwa [IsEmbedding.subtypeVal.isCompact_iff, Set.image_val_preimage_restrictPreimage]

/-- The underlying continuous map of a proper morphism is proper. -/
theorem IsProper.isProperMap (f : X ⟶ Y) [h : IsProper f] : IsProperMap f.hom.left.base :=
  (isProper_iff_isProperMap.mp h).2

end TauCeti.ComplexAnalyticSpace
