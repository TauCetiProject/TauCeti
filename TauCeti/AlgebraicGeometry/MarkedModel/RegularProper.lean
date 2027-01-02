/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
public import TauCeti.AlgebraicGeometry.MarkedModel.DVR
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Cohomology.Proper.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.KrullDimension.Basic

/-!
# Regular proper models with a marked generic fibre

Let `O` be a commutative ring, `F` a field which is an `O`-algebra, and `C` a scheme over
`Spec F`. A **regular proper model** of `C` over `O` (`TauCeti.RegularProperModel O F C toField`)
is a proper flat morphism `X ⟶ Spec O` all of whose local rings are regular, together with an
isomorphism of its generic fibre `X ×_{Spec O} Spec F` with `C` over `Spec F`. For `O` the ring
of integers or of `S`-integers of a number field and `C` an elliptic curve over it, these are the
arithmetic surfaces on which the integral part of `K₂` of `C` is defined. The fibres of `X` over
the closed points of `Spec O` may be singular, reducible and non-reduced; regularity is a
condition on the total space.

A morphism of regular proper models (`TauCeti.RegularProperModel.Hom`) is a morphism of total spaces
over `Spec O` compatible with the canonical morphisms from the generic fibre `C`
(`TauCeti.RegularProperModel.genericFibreInclusion`). The marking is data: composing it with a
nontrivial automorphism of `C` gives another model on the same total space, and the identity of the
total space is not a morphism between the two. A model is **minimal**
(`TauCeti.RegularProperModel.IsMinimal`) if every morphism out of it is an isomorphism of total
spaces.

When `O` is a domain with fraction field `F`, flatness makes the generic fibre
scheme-theoretically dense in the total space, so there is at most one morphism between two
models (`TauCeti.RegularProperModel.subsingleton_hom`). When moreover `O` is noetherian, a
regular proper model is the same thing as a marked model of `C` over the scheme `Spec O`
(`TauCeti.MarkedModel`) which is proper and has regular total space: the category of regular
proper models is equivalent to that full subcategory of marked models
(`TauCeti.RegularProperModel.regularProperModelEquivalence`). Through it, a regular proper model is
minimal exactly when the corresponding marked model is minimal among proper marked models with
regular total space, that is, every morphism out of it to such a marked model is an isomorphism
(`TauCeti.RegularProperModel.isMinimal_iff_isMinimalRegularProper`). The comparison follows
`TauCeti.Model.markedModelEquivalence` in `TauCeti.AlgebraicGeometry.MarkedModel.DVR` and reuses
`TauCeti.MarkedModel.isPullback_specMap`.

## Main definitions

* `TauCeti.RegularProperModel`: regular proper models of `C` over `O`, with marked generic fibre.
* `TauCeti.RegularProperModel.Hom`: morphisms of regular proper models; they form a category.
* `TauCeti.RegularProperModel.IsMinimal`: every morphism out of the model is an isomorphism.
* `TauCeti.MarkedModel.IsRegularProper`: the marked models which are proper with regular total
  space.
* `TauCeti.MarkedModel.IsMinimalRegularProper`: every morphism out of a proper marked model with
  regular total space to another such marked model is an isomorphism.
* `TauCeti.RegularProperModel.regularProperModelEquivalence`: over a noetherian domain with
  fraction field `F`, regular proper models are the proper marked models with regular total space.
* `TauCeti.RegularProperModel.functionFieldEquiv`: over a domain with fraction field `F`, the
  function field of an integral scheme `C` is that of the total space of a model.

## Main results

* `TauCeti.RegularProperModel.subsingleton_hom`: over a domain with fraction field `F`, there is
  at most one morphism between two regular proper models.
* `TauCeti.RegularProperModel.isIntegral_X` and
  `TauCeti.RegularProperModel.isIso_stalkMap_genericFibreInclusion`: over a domain with fraction
  field `F`, a model of an integral scheme is integral, and the generic fibre has the local rings of
  the total space.
* `TauCeti.RegularProperModel.finite_setOf_not_smooth_and_irreducibleSpace_fiber`: over a Dedekind
  domain with fraction field `F`, a model of a smooth geometrically connected scheme has smooth
  irreducible fibre over all but finitely many maximal ideals.
* `TauCeti.RegularProperModel.relativeDimensionLE_toBase` and
  `TauCeti.RegularProperModel.topologicalKrullDim_X_le`: the fibres of a model have at most the
  dimension of the generic fibre, and the total space at most that plus the dimension of the base.
* `TauCeti.RegularProperModel.isMulTorsion_units_residueField`: if the residue fields of a Dedekind
  base have torsion unit groups, so have those of a model of a curve at its points of codimension
  two.
* `TauCeti.RegularProperModel.finite_setOf_exists_ord_ne_zero`: a rational function has zeros or
  poles along the fibres over finitely many nonzero prime ideals of the base.
* `TauCeti.RegularProperModel.exists_genericFibreInclusion_eq_or_exists_asIdeal_eq`: a
  codimension-one point of a model is a codimension-one point of the generic fibre or lies over a
  nonzero prime ideal of the base.
* `TauCeti.RegularProperModel.coheight_eq_one_iff_isFiberGenericPoint`: over a Dedekind domain, the
  codimension-one points over the maximal ideals are the generic points of the components of the
  closed fibres.
* `TauCeti.RegularProperModel.isMinimal_iff_forall_isIso`: a model is minimal exactly when every
  morphism out of it is an isomorphism of models; `TauCeti.RegularProperModel.IsMinimal.of_iso`:
  minimality is invariant under isomorphism of models.
* `TauCeti.RegularProperModel.isMinimal_of_isIso_specMap`: when `Spec F ⟶ Spec O` is an
  isomorphism, for instance `O = F`, every regular proper model is minimal.
* `TauCeti.RegularProperModel.isMinimal_iff_isMinimalRegularProper`: a regular proper model is
  minimal exactly when the corresponding marked model is minimal among proper marked models with
  regular total space; `TauCeti.RegularProperModel.isMinimalRegularProper_iff_isMinimal` is the
  same statement starting from a proper marked model with regular total space.
* `TauCeti.MarkedModel.IsMinimalRegularProper.of_iso`: minimality among proper marked models with
  regular total space is invariant under isomorphism.

## References

* B. Conrad, *Minimal models for elliptic curves*, Definitions 3.1 and 3.8.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §§8.3, 9.3,
  10.1.
* A. J. Scholl, *Integral elements in K-theory and products of modular curves*, 1.1.
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry IsDedekindDomain TauCeti.AlgebraicGeometry

namespace TauCeti

universe u

/-- A regular proper model of a scheme `C` over `Spec F`, over a ring `O` with an `O`-algebra
structure on the field `F`: a proper flat morphism `toBase : X ⟶ Spec O` whose local rings are all
regular, together with an isomorphism `genericIso` of its generic fibre `X ×_{Spec O} Spec F` with
`C` over `Spec F`. -/
structure RegularProperModel (O F : Type u) [CommRing O] [Field F] [Algebra O F]
    (C : Scheme.{u}) (toField : C ⟶ Spec (.of F)) where
  /-- The total space of the model. -/
  X : Scheme.{u}
  /-- The structure morphism of the model. -/
  toBase : X ⟶ Spec (.of O)
  /-- The structure morphism is proper. -/
  isProper : IsProper toBase
  /-- The structure morphism is flat. -/
  flat : Flat toBase
  /-- Every local ring of the total space is regular, including those on singular fibres. -/
  regular : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)
  /-- The identification of the generic fibre with `C`. -/
  genericIso : pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O F))) ≅ C
  /-- The identification of the generic fibre with `C` is an isomorphism over `Spec F`. -/
  genericIso_over : genericIso.hom ≫ toField = pullback.snd _ _

namespace RegularProperModel

attribute [instance] RegularProperModel.isProper RegularProperModel.flat
  RegularProperModel.regular
attribute [reassoc (attr := simp)] genericIso_over

variable {O F : Type u} [CommRing O] [Field F] [Algebra O F]
  {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}

/-- The canonical morphism `C ⟶ X` from the marked generic fibre of a regular proper model to its
total space. It is the projection of the base change along `Spec F ⟶ Spec O`, so it is a
monomorphism when `Spec F ⟶ Spec O` is one, but not in general. -/
def genericFibreInclusion (M : RegularProperModel O F C toField) : C ⟶ M.X :=
  M.genericIso.inv ≫ pullback.fst _ _

lemma genericFibreInclusion_def (M : RegularProperModel O F C toField) :
    M.genericFibreInclusion = M.genericIso.inv ≫ pullback.fst _ _ :=
  (rfl)

/-- The inverse marking is an isomorphism over `Spec F`. -/
@[reassoc (attr := simp)]
lemma genericIso_inv_snd (M : RegularProperModel O F C toField) :
    M.genericIso.inv ≫ pullback.snd _ _ = toField := by
  rw [Iso.inv_comp_eq, genericIso_over]

/-- The marked scheme `C` is the generic fibre of a regular proper model: the square formed by the
canonical morphism from `C`, the structure morphisms and `Spec F ⟶ Spec O` is a pullback. -/
theorem isPullback_genericFibreInclusion (M : RegularProperModel O F C toField) :
    IsPullback M.genericFibreInclusion toField M.toBase
      (Spec.map (CommRingCat.ofHom (algebraMap O F))) :=
  (IsPullback.of_hasPullback _ _).of_iso M.genericIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [genericFibreInclusion_def]) (by simp) (by simp) (by simp)

/-- The canonical morphism from the marked generic fibre lies over `Spec F ⟶ Spec O`. -/
@[reassoc (attr := simp)]
lemma genericFibreInclusion_toBase (M : RegularProperModel O F C toField) :
    M.genericFibreInclusion ≫ M.toBase =
      toField ≫ Spec.map (CommRingCat.ofHom (algebraMap O F)) :=
  M.isPullback_genericFibreInclusion.w

section OfIsPullback

variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of O)) [IsProper toBase] [Flat toBase]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] {ι : C ⟶ X}
  (h : IsPullback ι toField toBase (Spec.map (CommRingCat.ofHom (algebraMap O F))))

/-- The regular proper model given by a proper flat morphism `toBase : X ⟶ Spec O` with regular
total space and a morphism `ι : C ⟶ X` exhibiting `C` as its generic fibre. Its total space is `X`,
and its canonical morphism from the generic fibre is `ι`
(`TauCeti.RegularProperModel.genericFibreInclusion_ofIsPullback`). -/
-- The body is exposed so that the total space is `X` by definition.
@[expose] def ofIsPullback : RegularProperModel O F C toField where
  X := X
  toBase := toBase
  isProper := ‹_›
  flat := ‹_›
  regular := ‹_›
  genericIso := h.isoPullback.symm
  genericIso_over := h.isoPullback_inv_snd

@[simp]
lemma ofIsPullback_X : (ofIsPullback toBase h).X = X :=
  (rfl)

@[simp]
lemma ofIsPullback_toBase : (ofIsPullback toBase h).toBase = toBase :=
  (rfl)

@[simp]
lemma genericFibreInclusion_ofIsPullback : (ofIsPullback toBase h).genericFibreInclusion = ι :=
  h.isoPullback_hom_fst

end OfIsPullback

/-- A morphism of regular proper models is a morphism of total spaces over `Spec O` which restricts
to the identity of the marked generic fibre. -/
structure Hom (M N : RegularProperModel O F C toField) where
  /-- The morphism of total spaces. -/
  hom : M.X ⟶ N.X
  /-- The morphism commutes with the structure maps to `Spec O`. -/
  hom_toBase : hom ≫ N.toBase = M.toBase
  /-- The morphism restricts to the identity of the marked generic fibre. -/
  generic : M.genericFibreInclusion ≫ hom = N.genericFibreInclusion

attribute [reassoc (attr := simp)] Hom.hom_toBase Hom.generic

/-- Morphisms of regular proper models are determined by their maps on total spaces. -/
@[ext]
lemma Hom.ext {M N : RegularProperModel O F C toField} {f g : Hom M N} (h : f.hom = g.hom) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Regular proper models of a fixed scheme over `Spec F` form a category. -/
instance : Category (RegularProperModel O F C toField) where
  Hom := Hom
  id M :=
    { hom := 𝟙 M.X
      hom_toBase := Category.id_comp _
      generic := Category.comp_id _ }
  comp f g :=
    { hom := f.hom ≫ g.hom
      hom_toBase := by rw [Category.assoc, g.hom_toBase, f.hom_toBase]
      generic := by rw [f.generic_assoc, g.generic] }
  id_comp f := by ext; exact Category.id_comp _
  comp_id f := by ext; exact Category.comp_id _
  assoc f g h := by ext; exact Category.assoc _ _ _

@[simp]
lemma id_hom (M : RegularProperModel O F C toField) : Hom.hom (𝟙 M) = 𝟙 M.X :=
  (rfl)

@[simp]
lemma comp_hom {M N P : RegularProperModel O F C toField} (f : M ⟶ N) (g : N ⟶ P) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom :=
  (rfl)

/-- Morphisms of regular proper models are determined by their maps on total spaces, stated for
morphisms in the category of regular proper models. -/
@[ext]
lemma hom_ext {M N : RegularProperModel O F C toField} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

/-- An isomorphism of regular proper models built from an isomorphism of total spaces over
`Spec O` which restricts to the identity of the marked generic fibre. -/
def isoMk {M N : RegularProperModel O F C toField} (e : M.X ≅ N.X)
    (hom_toBase : e.hom ≫ N.toBase = M.toBase)
    (generic : M.genericFibreInclusion ≫ e.hom = N.genericFibreInclusion) : M ≅ N where
  hom := ⟨e.hom, hom_toBase, generic⟩
  inv := ⟨e.inv, by rw [← hom_toBase, e.inv_hom_id_assoc],
    by rw [← generic, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

@[simp]
lemma isoMk_hom_hom {M N : RegularProperModel O F C toField} (e : M.X ≅ N.X)
    (hom_toBase : e.hom ≫ N.toBase = M.toBase)
    (generic : M.genericFibreInclusion ≫ e.hom = N.genericFibreInclusion) :
    (isoMk e hom_toBase generic).hom.hom = e.hom :=
  (rfl)

@[simp]
lemma isoMk_inv_hom {M N : RegularProperModel O F C toField} (e : M.X ≅ N.X)
    (hom_toBase : e.hom ≫ N.toBase = M.toBase)
    (generic : M.genericFibreInclusion ≫ e.hom = N.genericFibreInclusion) :
    (isoMk e hom_toBase generic).inv.hom = e.inv :=
  (rfl)

/-- A morphism of regular proper models is an isomorphism exactly when its map of total spaces
is. -/
theorem isIso_iff_isIso_hom {M N : RegularProperModel O F C toField} (f : M ⟶ N) :
    IsIso f ↔ IsIso f.hom := by
  refine ⟨fun _ ↦ ⟨(inv f).hom, ?_, ?_⟩,
    fun _ ↦ (isoMk (asIso f.hom) f.hom_toBase f.generic).isIso_hom⟩
  · rw [← comp_hom, IsIso.hom_inv_id, id_hom]
  · rw [← comp_hom, IsIso.inv_hom_id, id_hom]

/-- **Minimality** of a regular proper model: every morphism to another regular proper model of
the same marked scheme is an isomorphism of total spaces. -/
def IsMinimal (M : RegularProperModel O F C toField) : Prop :=
  ∀ (N : RegularProperModel O F C toField) (f : Hom M N), IsIso f.hom

lemma isMinimal_iff (M : RegularProperModel O F C toField) :
    M.IsMinimal ↔ ∀ (N : RegularProperModel O F C toField) (f : Hom M N), IsIso f.hom :=
  Iff.rfl

/-- A regular proper model is minimal exactly when every morphism out of it is an isomorphism of
regular proper models. -/
theorem isMinimal_iff_forall_isIso (M : RegularProperModel O F C toField) :
    M.IsMinimal ↔ ∀ (N : RegularProperModel O F C toField) (f : M ⟶ N), IsIso f := by
  simp only [isMinimal_iff, isIso_iff_isIso_hom]
  -- The two sides differ only in writing `Hom M N` for the category's hom-type `M ⟶ N`, which is
  -- `Hom M N` by definition of the category instance.
  exact Iff.rfl

/-- Minimality is invariant under isomorphism of regular proper models. -/
theorem IsMinimal.of_iso {M N : RegularProperModel O F C toField} (e : M ≅ N)
    (hM : M.IsMinimal) : N.IsMinimal := by
  rw [isMinimal_iff_forall_isIso] at hM ⊢
  intro P f
  have := hM P (e.hom ≫ f)
  exact IsIso.of_isIso_comp_left e.hom f

section FieldBase

variable [IsIso (Spec.map (CommRingCat.ofHom (algebraMap O F)))]

/-- When `Spec F ⟶ Spec O` is an isomorphism, for instance when `O = F`, the inclusion of the
marked generic fibre of a regular proper model is an isomorphism: the total space is `C` itself. -/
instance isIso_genericFibreInclusion (M : RegularProperModel O F C toField) :
    IsIso M.genericFibreInclusion :=
  M.isPullback_genericFibreInclusion.isIso_fst_of_isIso

/-- When `Spec F ⟶ Spec O` is an isomorphism, for instance when `O = F`, every regular proper
model is minimal: a morphism of models restricts to the identity on the generic fibres, which are
the total spaces. -/
theorem isMinimal_of_isIso_specMap (M : RegularProperModel O F C toField) : M.IsMinimal :=
  fun N f ↦ by
    have : IsIso (M.genericFibreInclusion ≫ f.hom) := by rw [f.generic]; infer_instance
    exact IsIso.of_isIso_comp_left M.genericFibreInclusion f.hom

end FieldBase

section Domain

variable [IsFractionRing O F]

/-- Over a domain `O` with fraction field `F`, the generic fibre of a regular proper model is its
fibre over the generic point of `Spec O`, for the marking `toField` followed by the canonical
isomorphism `Spec F ≅ Spec K(Spec O)`. -/
theorem isPullback_genericFibreInclusion_fromSpecStalk [IsDomain O]
    (M : RegularProperModel O F C toField) :
    IsPullback M.genericFibreInclusion (toField ≫ (specFractionRingIsoFunctionField O F).hom)
      M.toBase ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) :=
  M.isPullback_genericFibreInclusion.of_iso (Iso.refl _) (Iso.refl _)
    (specFractionRingIsoFunctionField O F) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- Over a domain `O` with fraction field `F`, the marked generic fibre of a regular proper model is
scheme-theoretically dense in its total space, because the total space is flat over `Spec O`. -/
instance isSchemeTheoreticallyDominant_genericFibreInclusion
    (M : RegularProperModel O F C toField) :
    IsSchemeTheoreticallyDominant M.genericFibreInclusion := by
  have : IsDomain O := (IsFractionRing.injective O F).isDomain (algebraMap O F)
  have : IsSchemeTheoreticallyDominant
      ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) :=
    .of_isDominant _
  exact .of_isPullback M.isPullback_genericFibreInclusion_fromSpecStalk.flip

/-- Over a domain `O` with fraction field `F`, there is at most one morphism between two regular
proper models: the generic fibre is scheme-theoretically dense in the source, and the target is
separated over `Spec O`. In particular the identity is the only endomorphism of a model. -/
instance subsingleton_hom {M N : RegularProperModel O F C toField} : Subsingleton (M ⟶ N) where
  allEq f g :=
    hom_ext (ext_of_isSchemeTheoreticallyDominant M.genericFibreInclusion N.toBase (by simp)
      (by simp))

/-- The inclusion of the marked generic fibre is a preimmersion: it is a base change of
`Spec F ⟶ Spec O`. -/
instance isPreimmersion_genericFibreInclusion (M : RegularProperModel O F C toField) :
    IsPreimmersion M.genericFibreInclusion :=
  have : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap O F))) :=
    .of_isLocalization (nonZeroDivisors O)
  MorphismProperty.of_isPullback M.isPullback_genericFibreInclusion.flip this

/-- The inclusion of the marked generic fibre is flat: it is a base change of
`Spec F ⟶ Spec O`. -/
instance flat_genericFibreInclusion (M : RegularProperModel O F C toField) :
    Flat M.genericFibreInclusion :=
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap O F))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat F (nonZeroDivisors O)
  MorphismProperty.of_isPullback M.isPullback_genericFibreInclusion.flip this

/-- The marked generic fibre has the local rings of the total space. -/
instance isIso_stalkMap_genericFibreInclusion (M : RegularProperModel O F C toField) (x : C) :
    IsIso (M.genericFibreInclusion.stalkMap x) :=
  M.genericFibreInclusion.isIso_stalkMap_of_flat_of_surjectiveOnStalks x

/-- A scheme over `F` with a regular proper model over `O` is regular: its local rings are local
rings of the total space. -/
theorem isRegularLocalRing_stalk (M : RegularProperModel O F C toField) (x : C) :
    IsRegularLocalRing (C.presheaf.stalk x) :=
  .of_ringEquiv (asIso (M.genericFibreInclusion.stalkMap x)).commRingCatIsoToRingEquiv

/-- A point of the marked generic fibre has the same codimension in the total space. -/
@[simp]
theorem coheight_genericFibreInclusion (M : RegularProperModel O F C toField) (x : C) :
    Order.coheight (M.genericFibreInclusion x) = Order.coheight x :=
  M.genericFibreInclusion.isEmbedding.isInducing.coheight_apply_eq_coheight
    (Flat.generalizingMap M.genericFibreInclusion) x

/-- A point of a regular proper model lies on the marked generic fibre exactly when it lies over the
zero ideal of the base. -/
theorem mem_range_genericFibreInclusion_iff (M : RegularProperModel O F C toField) {y : M.X} :
    y ∈ Set.range M.genericFibreInclusion ↔ (M.toBase y).asIdeal = ⊥ := by
  have : IsDomain O := (IsFractionRing.injective O F).isDomain
  have hι : Set.range M.genericFibreInclusion = M.toBase ⁻¹' {genericPoint (Spec (.of O))} := by
    rw [genericFibreInclusion_def, Scheme.Hom.comp_base, TopCat.coe_comp,
      M.genericIso.inv.surjective.range_comp, range_genericFiberι O F M.toBase]
  rw [hι, Set.mem_preimage, Set.mem_singleton_iff, genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext_iff.trans (by rw [PrimeSpectrum.asIdeal_bot])

/-- The marked generic fibre of a regular proper model is dense in its total space. -/
instance isDominant_genericFibreInclusion (M : RegularProperModel O F C toField) :
    IsDominant M.genericFibreInclusion :=
  have : QuasiCompact M.genericFibreInclusion :=
    MorphismProperty.of_isPullback M.isPullback_genericFibreInclusion.flip inferInstance
  inferInstance

/-- A regular proper model of an integral scheme has integral total space. -/
instance isIntegral_X [IsIntegral C] (M : RegularProperModel O F C toField) : IsIntegral M.X :=
  M.genericFibreInclusion.isIntegral_of_isSchemeTheoreticallyDominant

/-- A regular proper model over a noetherian ring has noetherian total space. -/
instance isNoetherian_X [IsNoetherianRing O] (M : RegularProperModel O F C toField) :
    IsNoetherian M.X :=
  isNoetherian_of_finiteType M.toBase

/-- **All but finitely many closed fibres are smooth and irreducible.** Let `O` be a Dedekind domain
with fraction field `F`. A regular proper model over `O` of a smooth geometrically connected scheme
over `F` has smooth irreducible fibre over all but finitely many maximal ideals of `O`. -/
theorem finite_setOf_not_smooth_and_irreducibleSpace_fiber [IsDedekindDomain O] [Smooth toField]
    [GeometricallyConnected toField] (M : RegularProperModel O F C toField) :
    {p : HeightOneSpectrum O |
      ¬ (Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
        IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩))}.Finite := by
  have hsmooth : Smooth (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of O)))) := by
    refine M.toBase.smooth_fiberToSpecResidueField_of_smooth_pullback_fromSpecStalk ?_
    rw [← M.isPullback_genericFibreInclusion_fromSpecStalk.isoPullback_inv_snd]
    infer_instance
  have hconn :
      GeometricallyConnected (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of O)))) := by
    have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap O F))) :=
      ⟨RingHom.denseRange_comap_of_injective _ (IsFractionRing.injective O F)⟩
    rw [← (Spec.map (CommRingCat.ofHom (algebraMap O F))).genericPoint_eq_of_isDominant]
    exact (fiberToSpecResidueField_iff_of_isPullback @GeometricallyConnected
      M.isPullback_genericFibreInclusion _).1 inferInstance
  have hdim : topologicalKrullDim (Spec (.of O)) ≤ 1 :=
    (topologicalKrullDim_Spec _).trans_le (Ring.krullDimLE_iff.1 inferInstance)
  let x (p : HeightOneSpectrum O) : Spec (.of O) := ⟨p.asIdeal, p.isPrime⟩
  have hx : Function.Injective x := fun p q h ↦
    HeightOneSpectrum.ext (congrArg PrimeSpectrum.asIdeal h)
  refine ((M.toBase.finite_setOf_not_smooth_and_geometricallyConnected_fiberToSpecResidueField hdim
    hsmooth hconn).preimage hx.injOn).subset fun p hp ⟨hsm, _⟩ ↦ hp ⟨hsm, ?_⟩
  exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    (M.toBase.fiberToSpecResidueField (x p))

omit [IsFractionRing O F] in
/-- **The vertical codimension-one points are the generic points of the components of the closed
fibres.** A point of a regular proper model over a maximal ideal of a Dedekind domain has
codimension one exactly when it is the generic point of an irreducible component of its fibre. -/
theorem coheight_eq_one_iff_isFiberGenericPoint [IsDedekindDomain O]
    (M : RegularProperModel O F C toField) {y : M.X} {p : HeightOneSpectrum O}
    (h : (M.toBase y).asIdeal = p.asIdeal) :
    Order.coheight y = 1 ↔ M.toBase.IsFiberGenericPoint y := by
  have hgen : M.toBase y ≠ genericPoint (Spec (.of O)) := fun h' ↦ p.ne_bot <| by
    rw [← h, h', genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot]
  have hdim : topologicalKrullDim (Spec (.of O)) ≤ 1 :=
    (topologicalKrullDim_Spec _).trans_le (Ring.krullDimLE_iff.1 inferInstance)
  have hp := (Scheme.coheight_eq_one_iff_ne_genericPoint hdim).2 hgen
  rw [← hp]
  exact M.toBase.coheight_eq_coheight_apply_iff_isFiberGenericPoint
    (Flat.generalizingMap M.toBase)

/-- **Codimension-one points of a model.** A codimension-one point of a regular proper model is
either a codimension-one point of the marked generic fibre, or lies over a nonzero prime ideal of
the base, that is, over a maximal ideal if the base is a Dedekind domain. -/
theorem exists_genericFibreInclusion_eq_or_exists_asIdeal_eq (M : RegularProperModel O F C toField)
    (y : CodimensionOnePoint M.X) :
    (∃ x : CodimensionOnePoint C, M.genericFibreInclusion (x : C) = y) ∨
      ∃ p : HeightOneSpectrum O, (M.toBase y).asIdeal = p.asIdeal := by
  by_cases hy : (M.toBase y).asIdeal = ⊥
  · obtain ⟨x, hx⟩ := M.mem_range_genericFibreInclusion_iff.2 hy
    exact .inl ⟨⟨x, by rw [← M.coheight_genericFibreInclusion, hx, y.property]⟩, hx⟩
  · exact .inr ⟨⟨_, (M.toBase y).isPrime, hy⟩, rfl⟩

/-- **The fibres of a model are no larger than the generic fibre.** If `C` has dimension at most
`d`, then so has every fibre of a regular proper model of `C`. -/
theorem relativeDimensionLE_toBase (M : RegularProperModel O F C toField) {d : ℕ}
    (hC : topologicalKrullDim C ≤ d) : RelativeDimensionLE d M.toBase := by
  have : IsDomain O := (IsFractionRing.injective O F).isDomain
  rw [relativeDimensionLE_iff_topologicalKrullDim_fiber_genericPoint_le]
  have h := topologicalKrullDim_fiber_of_isPullback M.isPullback_genericFibreInclusion
    (genericPoint (Spec (.of F)))
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap O F))) :=
    ⟨RingHom.denseRange_comap_of_injective _ (IsFractionRing.injective O F)⟩
  rw [topologicalKrullDim_fiber_of_subsingleton, Scheme.Hom.genericPoint_eq_of_isDominant] at h
  exact h ▸ hC

/-- The dimension of the total space of a regular proper model of `C` over a noetherian ring `O` is
at most the sum of the dimensions of `C` and of `O`. -/
theorem topologicalKrullDim_X_le [IsNoetherianRing O] (M : RegularProperModel O F C toField) :
    topologicalKrullDim M.X ≤ topologicalKrullDim C + ringKrullDim O := by
  have : IsDomain O := (IsFractionRing.injective O F).isDomain
  induction h : topologicalKrullDim C with
  | bot =>
    have := topologicalKrullDim_eq_bot_iff.1 h
    have : IsEmpty M.X := by
      rw [← Set.univ_eq_empty_iff, ← M.genericFibreInclusion.denseRange.closure_range,
        Set.range_eq_empty, closure_empty]
    simp [topologicalKrullDim_eq_bot_iff.2 this]
  | coe d =>
    induction d with
    | top =>
      obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1
        (ringKrullDim_eq_bot_iff_subsingleton.not.2 (not_subsingleton O))
      rw [← hn, ← WithBot.coe_add, top_add]
      exact le_top
    | coe d =>
      have := M.relativeDimensionLE_toBase (d := d) h.le
      exact (topologicalKrullDim_le_add_of_relativeDimensionLE (d := d) M.toBase).trans_eq
        ((add_comm _ _).trans (congrArg _ (topologicalKrullDim_Spec _)))

/-- A regular proper model of a curve over a Dedekind domain has dimension at most two. -/
theorem topologicalKrullDim_X_le_two [IsDedekindDomain O]
    (M : RegularProperModel O F C toField) (hC : topologicalKrullDim C ≤ 1) :
    topologicalKrullDim M.X ≤ 2 :=
  M.topologicalKrullDim_X_le.trans
    ((add_le_add hC (Ring.krullDimLE_iff.1 inferInstance)).trans_eq one_add_one_eq_two)

/-- If the residue fields of the Dedekind domain `O` have torsion unit groups, then so have those of
a regular proper model of a curve at the points of codimension two, which are closed points of the
closed fibres. -/
theorem isMulTorsion_units_residueField [IsDedekindDomain O]
    (M : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {x : M.X} (hx : Order.coheight x = 2) :
    IsMulTorsion (M.X.residueField x)ˣ := by
  have hp0 : (M.toBase x).asIdeal ≠ ⊥ := fun h ↦ by
    obtain ⟨z, rfl⟩ := M.mem_range_genericFibreInclusion_iff.2 h
    rw [coheight_genericFibreInclusion] at hx
    have h2 := (coheight_le_topologicalKrullDim z).trans hC
    rw [hx] at h2
    exact absurd h2 (by decide)
  let p : HeightOneSpectrum O := ⟨(M.toBase x).asIdeal, (M.toBase x).isPrime, hp0⟩
  have hmax : (M.toBase x).asIdeal.IsMaximal := p.isMaximal
  have hxc : IsClosed {x} := isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2)
    (M.topologicalKrullDim_X_le_two hC) hx.ge
  let e := (RingEquiv.ofBijective _
    (Ideal.bijective_algebraMap_quotient_residueField (M.toBase x).asIdeal)).trans
      (Scheme.Spec.residueFieldIso (.of O) (M.toBase x)).commRingCatIsoToRingEquiv.symm
  exact M.toBase.isMulTorsion_units_residueField_of_isClosed hxc
    ((hO p).of_surjective (f := (Units.mapEquiv e.toMulEquiv).toMonoidHom)
      (Units.mapEquiv e.toMulEquiv).surjective)

section Integral

variable [IsIntegral C] (M : RegularProperModel O F C toField)

/-! ### The function field of a model -/

/-- The function field of the total space of a regular proper model of an integral scheme `C` is
the function field of `C`, by restriction to the marked generic fibre. This is the isomorphism from
the function field of `C`. -/
def functionFieldEquiv : C.functionField ≃+* M.X.functionField :=
  M.genericFibreInclusion.functionFieldEquiv.symm

/-- Restricting to the generic fibre the rational function on the model given by `f` returns
`f`. -/
@[simp]
theorem functionFieldMap_functionFieldEquiv (f : C.functionField) :
    M.genericFibreInclusion.functionFieldMap (M.functionFieldEquiv f) = f := by
  rw [functionFieldEquiv, ← Scheme.Hom.functionFieldEquiv_apply, RingEquiv.apply_symm_apply]

/-- The rational function on the model given by the restriction of `g` to the generic fibre is
`g`. -/
@[simp]
theorem functionFieldEquiv_functionFieldMap (g : M.X.functionField) :
    M.functionFieldEquiv (M.genericFibreInclusion.functionFieldMap g) = g := by
  rw [functionFieldEquiv, ← Scheme.Hom.functionFieldEquiv_apply, RingEquiv.symm_apply_apply]

/-- The inverse of `M.functionFieldEquiv` is the restriction of rational functions to the generic
fibre. -/
@[simp]
theorem functionFieldEquiv_symm_apply (g : M.X.functionField) :
    M.functionFieldEquiv.symm g = M.genericFibreInclusion.functionFieldMap g := by
  rw [RingEquiv.symm_apply_eq, functionFieldEquiv_functionFieldMap]

/-- The generic point of the total space is the image of the generic point of `C`, seen on
`Spec M.X.functionField` through `functionFieldEquiv`. -/
@[reassoc (attr := simp)]
theorem SpecMap_functionFieldEquiv_fromSpecFunctionField_genericFibreInclusion :
    Spec.map (CommRingCat.ofHom (M.functionFieldEquiv : C.functionField →+* M.X.functionField)) ≫
      Scheme.fromSpecFunctionField C ≫ M.genericFibreInclusion =
        Scheme.fromSpecFunctionField M.X := by
  rw [functionFieldEquiv, Scheme.Hom.functionFieldEquiv_symm_toRingHom, CommRingCat.ofHom_hom,
    ← Category.assoc, ← Scheme.Hom.fromBaseFunctionField_def, Scheme.Hom.fromBaseFunctionField_comp]

/-- **Orders on the generic fibre.** The order at a point `x` of the marked generic fibre of a
rational function on the model is its order on `C`. -/
@[simp]
theorem ord_functionFieldEquiv_genericFibreInclusion [IsNoetherianRing O] [IsLocallyNoetherian C]
    (f : C.functionField) (x : C) :
    M.X.ord (M.functionFieldEquiv f) (M.genericFibreInclusion x) = C.ord f x := by
  rw [← M.genericFibreInclusion.ord_functionFieldMap_of_isIso_stalkMap,
    functionFieldMap_functionFieldEquiv]

/-- **A rational function has zeros and poles along the fibres over finitely many nonzero prime
ideals.** For a rational function `f` on the generic fibre of a regular proper model, there are
finitely many nonzero prime ideals `p` of the base (maximal ideals, if the base is a Dedekind
domain) such that `f` has nonzero order at some codimension-one point over `p`. -/
theorem finite_setOf_exists_ord_ne_zero [IsNoetherianRing O] (f : C.functionField) :
    {p : HeightOneSpectrum O | ∃ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal ∧ M.X.ord (M.functionFieldEquiv f) y ≠ 0}.Finite := by
  have h := (SchemeWeilDivisor.finite_setOf_ord_ne_zero (M.functionFieldEquiv f)).image
    fun y : CodimensionOnePoint M.X ↦ (M.toBase y).asIdeal
  refine (h.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  rintro p ⟨y, hp, hy⟩
  exact ⟨y, hy, hp⟩

/-- The rational function on a model given by a constant of the base is the germ of that constant at
the generic point of the total space. -/
private theorem functionFieldEquiv_algebraMap_algebraMap [C.Over (Spec (.of F))]
    {M : RegularProperModel O F C (C ↘ Spec (.of F))} (c : O) :
    M.functionFieldEquiv (algebraMap F C.functionField (algebraMap O F c)) =
      letI : M.X.Over (Spec (.of O)) := ⟨M.toBase⟩
      Scheme.baseRingToFunctionField O M.X c := by
  let _ : M.X.Over (Spec (.of O)) := ⟨M.toBase⟩
  rw [← M.genericFibreInclusion.functionFieldMap_algebraMap_of_comp_eq
    (φ := algebraMap O F) M.genericFibreInclusion_toBase c, functionFieldEquiv_functionFieldMap,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField]

/-- **Constants of the base are regular on a model**: they lie in the local ring of every point of
the total space. -/
theorem functionFieldEquiv_algebraMap_algebraMap_mem_range [C.Over (Spec (.of F))]
    {M : RegularProperModel O F C (C ↘ Spec (.of F))} (y : M.X) (c : O) :
    M.functionFieldEquiv (algebraMap F C.functionField (algebraMap O F c)) ∈
      (algebraMap (M.X.presheaf.stalk y) M.X.functionField).range := by
  let _ : M.X.Over (Spec (.of O)) := ⟨M.toBase⟩
  rw [functionFieldEquiv_algebraMap_algebraMap,
    ← Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    IsScalarTower.algebraMap_apply O (M.X.presheaf.stalk y) M.X.functionField]
  exact ⟨_, rfl⟩

/-- **Units of the base have order zero on a model**, at every point of the total space. -/
theorem ord_functionFieldEquiv_algebraMap_units [IsNoetherianRing O] [C.Over (Spec (.of F))]
    {M : RegularProperModel O F C (C ↘ Spec (.of F))} (y : M.X) (c : Oˣ) :
    M.X.ord (M.functionFieldEquiv (algebraMap F C.functionField (algebraMap O F c))) y = 0 := by
  rw [functionFieldEquiv_algebraMap_algebraMap, Scheme.baseRingToFunctionField_apply]
  exact Scheme.ord_of_isUnit (c.isUnit.map _) trivial

end Integral

end Domain

end RegularProperModel

namespace MarkedModel

variable {S : Scheme.{u}} [IrreducibleSpace S] {C : Scheme.{u}} {toK : C ⟶ Spec S.functionField}

/-- The marked models which are proper over the base and whose total space has regular local
rings. -/
def IsRegularProper : ObjectProperty (MarkedModel S C toK) :=
  fun M ↦ M.IsProper ∧ ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x)

lemma isRegularProper_iff (M : MarkedModel S C toK) :
    IsRegularProper M ↔
      M.IsProper ∧ ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x) :=
  Iff.rfl

/-- **Minimality** of a proper marked model with regular total space: every morphism to another
proper marked model with regular total space is an isomorphism. -/
def IsMinimalRegularProper
    (M : (IsRegularProper (S := S) (C := C) (toK := toK)).FullSubcategory) : Prop :=
  ∀ (N : (IsRegularProper (S := S) (C := C) (toK := toK)).FullSubcategory) (f : M ⟶ N), IsIso f

lemma isMinimalRegularProper_iff
    (M : (IsRegularProper (S := S) (C := C) (toK := toK)).FullSubcategory) :
    IsMinimalRegularProper M ↔
      ∀ (N : (IsRegularProper (S := S) (C := C) (toK := toK)).FullSubcategory) (f : M ⟶ N),
        IsIso f :=
  Iff.rfl

/-- Minimality among proper marked models with regular total space is invariant under
isomorphism. -/
theorem IsMinimalRegularProper.of_iso
    {M N : (IsRegularProper (S := S) (C := C) (toK := toK)).FullSubcategory} (e : M ≅ N)
    (hM : IsMinimalRegularProper M) : IsMinimalRegularProper N := by
  intro P f
  have := hM P (e.hom ≫ f)
  exact IsIso.of_isIso_comp_left e.hom f

end MarkedModel

namespace RegularProperModel

variable {O F : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}

/-- Over a noetherian domain `O` with fraction field `F`, a regular proper model regarded as a
marked model over the scheme `Spec O`, with marking `toField` followed by the canonical isomorphism
`Spec F ≅ Spec K(Spec O)`. The total space, structure morphism and generic-fibre inclusion are
unchanged; the structure morphism is of finite presentation since it is proper over a noetherian
base. -/
-- The body is exposed so that the total spaces agree by definition, as the comparison of morphisms
-- requires.
@[expose] def toMarkedModel (M : RegularProperModel O F C toField) :
    MarkedModel (Spec (.of O)) C (toField ≫ (specFractionRingIsoFunctionField O F).hom) where
  total := M.X
  toBase := M.toBase
  flat := M.flat
  locallyOfFinitePresentation := inferInstance
  quasiCompact := inferInstance
  quasiSeparated := inferInstance
  genericι := M.genericFibreInclusion
  isPullback := M.isPullback_genericFibreInclusion_fromSpecStalk

@[simp]
lemma toMarkedModel_total (M : RegularProperModel O F C toField) : M.toMarkedModel.total = M.X :=
  (rfl)

@[simp]
lemma toMarkedModel_toBase (M : RegularProperModel O F C toField) :
    M.toMarkedModel.toBase = M.toBase :=
  (rfl)

@[simp]
lemma toMarkedModel_genericι (M : RegularProperModel O F C toField) :
    M.toMarkedModel.genericι = M.genericFibreInclusion :=
  (rfl)

/-- A regular proper model is a proper marked model with regular total space. -/
lemma isRegularProper_toMarkedModel (M : RegularProperModel O F C toField) :
    MarkedModel.IsRegularProper M.toMarkedModel :=
  ⟨M.isProper, M.regular⟩

instance isProper_toMarkedModel (M : RegularProperModel O F C toField) :
    M.toMarkedModel.IsProper :=
  M.isProper

end RegularProperModel

namespace MarkedModel

variable {O F : Type u} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
  [IsFractionRing O F] {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}

/-- A proper marked model over `Spec O` with regular total space, regarded as a regular proper
model over `O`, with generic fibre computed along `O → F`. The total space, structure morphism and
generic-fibre inclusion are unchanged. -/
-- The body is exposed so that the total spaces agree by definition, as the comparison of morphisms
-- requires.
@[expose] def toRegularProperModel
    (M : MarkedModel (Spec (.of O)) C (toField ≫ (specFractionRingIsoFunctionField O F).hom))
    (hM : IsRegularProper M) : RegularProperModel O F C toField :=
  have := ((isRegularProper_iff M).mp hM).1
  have := ((isRegularProper_iff M).mp hM).2
  RegularProperModel.ofIsPullback M.toBase M.isPullback_specMap

variable (M : MarkedModel (Spec (.of O)) C (toField ≫ (specFractionRingIsoFunctionField O F).hom))
  (hM : IsRegularProper M)

@[simp]
lemma toRegularProperModel_X : (M.toRegularProperModel hM).X = M.total :=
  (rfl)

@[simp]
lemma toRegularProperModel_toBase : (M.toRegularProperModel hM).toBase = M.toBase :=
  (rfl)

@[simp]
lemma toRegularProperModel_genericFibreInclusion :
    (M.toRegularProperModel hM).genericFibreInclusion = M.genericι := by
  have := ((isRegularProper_iff M).mp hM).1
  have := ((isRegularProper_iff M).mp hM).2
  exact RegularProperModel.genericFibreInclusion_ofIsPullback M.toBase M.isPullback_specMap

end MarkedModel

namespace RegularProperModel

variable {O F : Type u} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
  [IsFractionRing O F] {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}

/-- Regarding proper marked models with regular total space as regular proper models, as a
functor. It acts as the identity on maps of total spaces. -/
-- The body is exposed so that its objects compute to `TauCeti.MarkedModel.toRegularProperModel`.
@[expose] def ofMarkedModelFunctor :
    (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
        (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory ⥤
      RegularProperModel O F C toField where
  obj M := M.obj.toRegularProperModel M.property
  map {M N} f := ⟨f.hom.hom, f.hom.overBase, by
    rw [MarkedModel.toRegularProperModel_genericFibreInclusion,
      MarkedModel.toRegularProperModel_genericFibreInclusion]
    exact f.hom.genericι_hom⟩

@[simp]
lemma ofMarkedModelFunctor_obj (M : (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
    (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory) :
    ofMarkedModelFunctor.obj M = M.obj.toRegularProperModel M.property :=
  (rfl)

@[simp]
lemma ofMarkedModelFunctor_map_hom {M N : (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
    (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory}
    (f : M ⟶ N) : (ofMarkedModelFunctor.map f).hom = f.hom.hom :=
  (rfl)

variable [IsNoetherianRing O]

/-- Regarding regular proper models as proper marked models with regular total space, as a functor.
It acts as the identity on maps of total spaces. -/
-- The body is exposed so that its objects compute to `TauCeti.RegularProperModel.toMarkedModel`.
@[expose] def toMarkedModelFunctor :
    RegularProperModel O F C toField ⥤
      (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
        (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory where
  obj M := ⟨M.toMarkedModel, M.isRegularProper_toMarkedModel⟩
  map f := ObjectProperty.homMk ⟨f.hom, f.hom_toBase, f.generic⟩

@[simp]
lemma toMarkedModelFunctor_obj_obj (M : RegularProperModel O F C toField) :
    (toMarkedModelFunctor.obj M).obj = M.toMarkedModel :=
  (rfl)

@[simp]
lemma toMarkedModelFunctor_map_hom_hom {M N : RegularProperModel O F C toField} (f : M ⟶ N) :
    (toMarkedModelFunctor.map f).hom.hom = f.hom :=
  (rfl)

/-- A regular proper model is isomorphic to the regular proper model obtained by regarding it as a
marked model and back, through the identity of its total space. -/
def toMarkedModelToRegularProperModelIso (M : RegularProperModel O F C toField) :
    M.toMarkedModel.toRegularProperModel M.isRegularProper_toMarkedModel ≅ M :=
  isoMk (Iso.refl M.X) (Category.id_comp _) ((Category.comp_id _).trans
    (MarkedModel.toRegularProperModel_genericFibreInclusion M.toMarkedModel
      M.isRegularProper_toMarkedModel))

@[simp]
lemma toMarkedModelToRegularProperModelIso_hom_hom (M : RegularProperModel O F C toField) :
    M.toMarkedModelToRegularProperModelIso.hom.hom = 𝟙 M.X :=
  isoMk_hom_hom _ _ _

@[simp]
lemma toMarkedModelToRegularProperModelIso_inv_hom (M : RegularProperModel O F C toField) :
    M.toMarkedModelToRegularProperModelIso.inv.hom = 𝟙 M.X :=
  isoMk_inv_hom _ _ _

end RegularProperModel

namespace MarkedModel

variable {O F : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}
  (M : MarkedModel (Spec (.of O)) C (toField ≫ (specFractionRingIsoFunctionField O F).hom))
  (hM : IsRegularProper M)

/-- A proper marked model with regular total space is isomorphic to the marked model obtained by
regarding it as a regular proper model and back, through the identity of its total space. -/
def toRegularProperModelToMarkedModelIso : (M.toRegularProperModel hM).toMarkedModel ≅ M :=
  isoMk (Iso.refl M.total) (Category.id_comp _)
    ((Category.comp_id _).trans (toRegularProperModel_genericFibreInclusion M hM))

@[simp]
lemma toRegularProperModelToMarkedModelIso_hom_hom :
    (M.toRegularProperModelToMarkedModelIso hM).hom.hom = 𝟙 M.total :=
  isoMk_hom_hom _ _ _

@[simp]
lemma toRegularProperModelToMarkedModelIso_inv_hom :
    (M.toRegularProperModelToMarkedModelIso hM).inv.hom = 𝟙 M.total :=
  isoMk_inv_hom _ _ _

end MarkedModel

namespace RegularProperModel

variable {O F : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}

/-- **Regular proper models are proper marked models with regular total space.** Over a noetherian
domain `O` with fraction field `F`, the category of regular proper models of `C` over `O` is
equivalent to the full subcategory of marked models of `C` over the scheme `Spec O`, with marking
`toField` followed by `Spec F ≅ Spec K(Spec O)`, which are proper and have regular total space.
Both functors preserve total spaces, structure morphisms and generic-fibre inclusions, and act as
the identity on maps of total spaces; the components of the unit and counit are identities of total
spaces. -/
-- The body is exposed so that the components of its unit and counit are stated between total
-- spaces that agree by definition.
@[expose] def regularProperModelEquivalence :
    RegularProperModel O F C toField ≌
      (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
        (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory where
  functor := toMarkedModelFunctor
  inverse := ofMarkedModelFunctor
  unitIso := NatIso.ofComponents (fun M ↦ M.toMarkedModelToRegularProperModelIso.symm)
    -- There is at most one morphism between two regular proper models (`subsingleton_hom`).
    fun _ ↦ Subsingleton.elim _ _
  counitIso := NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ (M.obj.toRegularProperModelToMarkedModelIso M.property))
    -- There is at most one morphism into a separated marked model (`MarkedModel.subsingleton_hom`).
    fun {_ N} _ ↦
      have : N.obj.IsProper := ((MarkedModel.isRegularProper_iff _).mp N.property).1
      ObjectProperty.hom_ext _
        (@Subsingleton.elim _ (MarkedModel.subsingleton_hom (N := N.obj)) _ _)
  functor_unitIso_comp M := ObjectProperty.hom_ext _
    (@Subsingleton.elim _ (MarkedModel.subsingleton_hom (N := M.toMarkedModel)) _ _)

@[simp]
lemma regularProperModelEquivalence_functor :
    regularProperModelEquivalence.functor =
      toMarkedModelFunctor (O := O) (F := F) (toField := toField) :=
  (rfl)

@[simp]
lemma regularProperModelEquivalence_inverse :
    regularProperModelEquivalence.inverse =
      ofMarkedModelFunctor (O := O) (F := F) (toField := toField) :=
  (rfl)

@[simp]
lemma regularProperModelEquivalence_unitIso_hom_app_hom (M : RegularProperModel O F C toField) :
    (regularProperModelEquivalence.unitIso.hom.app M).hom = 𝟙 M.X :=
  M.toMarkedModelToRegularProperModelIso_inv_hom

@[simp]
lemma regularProperModelEquivalence_unitIso_inv_app_hom (M : RegularProperModel O F C toField) :
    (regularProperModelEquivalence.unitIso.inv.app M).hom = 𝟙 M.X :=
  M.toMarkedModelToRegularProperModelIso_hom_hom

@[simp]
lemma regularProperModelEquivalence_counitIso_hom_app_hom_hom
    (M : (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
      (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory) :
    (regularProperModelEquivalence.counitIso.hom.app M).hom.hom = 𝟙 M.obj.total :=
  M.obj.toRegularProperModelToMarkedModelIso_hom_hom M.property

@[simp]
lemma regularProperModelEquivalence_counitIso_inv_app_hom_hom
    (M : (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
      (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory) :
    (regularProperModelEquivalence.counitIso.inv.app M).hom.hom = 𝟙 M.obj.total :=
  M.obj.toRegularProperModelToMarkedModelIso_inv_hom M.property

/-- **Minimality through the equivalence with marked models.** A regular proper model is minimal
exactly when the corresponding marked model is minimal among proper marked models with regular total
space: every morphism from it to such a marked model is an isomorphism. -/
theorem isMinimal_iff_isMinimalRegularProper (M : RegularProperModel O F C toField) :
    M.IsMinimal ↔
      MarkedModel.IsMinimalRegularProper (regularProperModelEquivalence.functor.obj M) := by
  rw [MarkedModel.isMinimalRegularProper_iff, isMinimal_iff_forall_isIso]
  refine ⟨fun h N f ↦ ?_, fun h N f ↦ ?_⟩
  · -- `f` corresponds under the equivalence to a morphism `M ⟶ inverse.obj N`, which is an
    -- isomorphism by minimality of `M`.
    have := h _ (regularProperModelEquivalence.toAdjunction.homEquiv M N f)
    rw [← (regularProperModelEquivalence.toAdjunction.homEquiv M N).symm_apply_apply f,
      Adjunction.homEquiv_counit]
    infer_instance
  · -- The image of `f` is an isomorphism by minimality, and an equivalence reflects isomorphisms.
    have := h _ (regularProperModelEquivalence.functor.map f)
    exact isIso_of_reflects_iso f regularProperModelEquivalence.functor

/-- **Minimality through the equivalence with marked models**, from the side of marked models. A
proper marked model with regular total space is minimal among such marked models exactly when the
corresponding regular proper model is minimal. -/
theorem isMinimalRegularProper_iff_isMinimal
    (N : (MarkedModel.IsRegularProper (S := Spec (.of O)) (C := C)
      (toK := toField ≫ (specFractionRingIsoFunctionField O F).hom)).FullSubcategory) :
    MarkedModel.IsMinimalRegularProper N ↔
      (regularProperModelEquivalence.inverse.obj N).IsMinimal := by
  rw [isMinimal_iff_isMinimalRegularProper]
  exact ⟨.of_iso (regularProperModelEquivalence.counitIso.app N).symm,
    .of_iso (regularProperModelEquivalence.counitIso.app N)⟩

end RegularProperModel

end TauCeti
