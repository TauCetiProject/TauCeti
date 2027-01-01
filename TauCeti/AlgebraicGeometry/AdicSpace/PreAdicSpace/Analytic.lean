/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.PresentationLimit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.AdicHom
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Cofinality
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Basic

/-!
# Analytic points and the analytic locus of a pre-adic space

A point `x` of a pre-adic space `X` is *analytic* if some open neighbourhood `U` of `x` has a
pseudouniformiser, a topologically nilpotent unit, in `𝒪_X(U)`. This is the intrinsic form of
Huber's analytic points, which on an affinoid `Spa(A, A⁺)` are the points whose support is not
open. The analytic points form an open subset by definition, and they are compatible with
restriction to open subspaces.

On the adic spectrum `Spa(A, A⁺)` with its presentation-limit structure presheaf the two notions
agree. A section of a neighbourhood of `x` which is a pseudouniformiser restricts to one of a
completed rational localisation `A⟨T/s⟩` with `x ∈ R(T/s)`, and `A → A⟨T/s⟩` is adic, so `x` is
analytic in Huber's sense
(`TauCeti.ValuationSpectrum.rationalSubset_subset_spaAnalytic_of_isTateRing`).
Conversely an analytic point lies in a chart `R(G/g)` of the standard rational cover of the
analytic locus, `g` running over generators of an ideal of definition, and the image of `g` is a
pseudouniformiser of the sections `A⟨G/g⟩` over that chart.

Every morphism of pre-adic spaces pulls analytic points back to analytic points, since its maps
on sections are continuous and so preserve pseudouniformisers; the converse inclusion is what a
morphism must satisfy to restrict to analytic loci.

The *analytic locus* `X_a` is the open subspace of `X` on its analytic points (Wedhorn,
Remark 8.37), with its inclusion `analyticLocus.ι : X_a ⟶ X`, an open immersion. Every point of
`X_a` is analytic, `ι` is an isomorphism exactly when every point of `X` is analytic, and a
morphism into `X` factors through `X_a` exactly when its image consists of analytic points. A
morphism sending analytic points to analytic points restricts to the analytic loci, functorially;
by Wedhorn, Proposition 8.39, adic morphisms are of this kind. The analytic locus of an adic space
is an open adic subspace, `TauCeti.AdicSpace.analyticLocus`. It is the setting in which
constructions on Tate affinoids, such as completed tensor products, apply to non-Tate spaces like
`Spa(ℤ_p⟦T⟧)`.

## Main definitions

* `TauCeti.PreAdicSpace.analyticPoints`: the analytic points of a pre-adic space.
* `TauCeti.PreAdicSpace.analyticLocus`, `TauCeti.PreAdicSpace.analyticLocus.ι`: the analytic
  locus `X_a` and its inclusion into `X`.
* `TauCeti.PreAdicSpace.analyticLocus.lift`: the factorisation through `X_a` of a morphism whose
  image consists of analytic points.
* `TauCeti.PreAdicSpace.analyticLocusMap`: the restriction `Y_a ⟶ X_a` of a morphism `Y ⟶ X`
  sending analytic points to analytic points.
* `TauCeti.AdicSpace.analyticLocus`, `TauCeti.AdicSpace.analyticLocus.ι`: the analytic locus of an
  adic space, as an adic space, and its inclusion.

## Main results

* `TauCeti.PreAdicSpace.isOpen_analyticPoints`: the analytic points form an open subset.
* `TauCeti.PreAdicSpace.analyticPoints_restrict`: the analytic points of the restriction of `X`
  along an open embedding `f` are the preimage under `f` of those of `X`.
* `TauCeti.ValuationSpectrum.analyticPoints_presentationLimitPreAdicSpace`: the analytic points of
  `Spa(A, A⁺)` are the points of its analytic locus `Spa(A, A⁺)ᵃ`.
  `TauCeti.ValuationSpectrum.analyticPoints_presentationLimitPreAdicSpace_restrict_eq_univ`: every
  point of an open subspace contained in it is analytic.
* `TauCeti.PreAdicSpace.preimage_analyticPoints_subset`: a point over an analytic point is
  analytic.
* `TauCeti.PreAdicSpace.preimage_analyticPoints_of_isOpenImmersion`: open immersions identify
  analytic points.
* `TauCeti.PreAdicSpace.mapsTo_analyticPoints_comp_iff_of_isOpenImmersion`: composing with an
  open immersion neither creates nor destroys the preservation of analytic points.
* `TauCeti.ValuationSpectrum.analyticPoints_presentationLimitPreAdicSpace_of_isTateRing`: every
  point of the adic spectrum of a Tate ring is analytic.
* `TauCeti.ValuationSpectrum.exists_mem_propOpens_of_mem_analyticPoints` and
  `TauCeti.PreAdicSpace.exists_mem_propOpens_of_mem_analyticPoints`: covering analytic points by
  standard analytic rational opens in `propOpens Q`, on `Spa(A, A⁺)` and across an affinoid chart.
* `TauCeti.ValuationSpectrum.mapsTo_analyticPoints_presentationLimitPreAdicSpaceComap_iff`: the
  morphism of adic spectra induced by a morphism of Huber pairs with complete target sends
  analytic points to analytic points exactly when the ring homomorphism is adic (Wedhorn,
  Lemma 7.46).
* `TauCeti.PreAdicSpace.analyticPoints_analyticLocus`: every point of `X_a` is analytic.
* `TauCeti.PreAdicSpace.isIso_analyticLocus_ι_iff`: `X_a ⟶ X` is an isomorphism exactly when
  every point of `X` is analytic.
* `TauCeti.PreAdicSpace.analyticLocus.exists_comp_ι_eq_iff`: a morphism factors through `X_a`
  exactly when its image consists of analytic points.
* `TauCeti.PreAdicSpace.analyticLocusMap_id`, `TauCeti.PreAdicSpace.analyticLocusMap_comp`:
  restriction to analytic loci is functorial.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 7.39,
  Lemma 7.46, Proposition 7.49, Proposition and Definition 8.36, Remark 8.37 and Proposition 8.39.
* [R. Huber, *A generalization of formal schemes and rigid analytic varieties*], §3.
-/

public section

open CategoryTheory TopologicalSpace Opposite Topology

namespace TauCeti

open Huber

universe u

namespace PreAdicSpace

variable (X : PreAdicSpace.{u})

/-- **Analytic points of a pre-adic space** (Wedhorn, Proposition and Definition 8.36): the points
`x` having an open neighbourhood `U` such that `𝒪_X(U)` contains a pseudouniformiser, that is, a
topologically nilpotent unit. On `Spa(A, A⁺)` these are the points whose support is not open
(`TauCeti.ValuationSpectrum.analyticPoints_presentationLimitPreAdicSpace`). -/
def analyticPoints : Set X :=
  {x | ∃ U : Opens X, x ∈ U ∧
    ∃ f : X.toPresheafedSpace.presheaf.obj (op U), IsPseudoUniformizer f}

variable {X}

/-- Unfolding lemma for `TauCeti.PreAdicSpace.analyticPoints`. -/
theorem mem_analyticPoints_iff {x : X} : x ∈ X.analyticPoints ↔ ∃ U : Opens X, x ∈ U ∧
    ∃ f : X.toPresheafedSpace.presheaf.obj (op U), IsPseudoUniformizer f :=
  Iff.rfl

/-- **The analytic points form an open subset** of a pre-adic space. -/
theorem isOpen_analyticPoints : IsOpen X.analyticPoints :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hxU, f, hf⟩ ↦
    ⟨U, fun _ hy ↦ ⟨U, hy, f, hf⟩, U.isOpen, hxU⟩

/-- **Analytic points of an open subspace** (Wedhorn, Remark 8.37(2)): the analytic points of the
restriction of `X` along an open embedding `f` are the points that `f` sends to analytic points of
`X`. -/
@[simp]
theorem analyticPoints_restrict {U : TopCat.{u}} {f : U ⟶ X.toTopCat} (h : IsOpenEmbedding f) :
    (X.restrict h).analyticPoints = f ⁻¹' X.analyticPoints := by
  ext x
  refine ⟨fun ⟨V, hxV, g, hg⟩ ↦ ⟨h.isOpenMap.functor.obj V, ⟨x, hxV, rfl⟩, g, hg⟩, fun hx ↦ ?_⟩
  obtain ⟨W, hxW, g, hg⟩ := hx
  -- the preimage of `W` is a neighbourhood of `x` whose image lies in `W`
  have hle : h.isOpenMap.functor.obj ((Opens.map f).obj W) ≤ W :=
    Set.image_preimage_subset f W
  exact ⟨(Opens.map f).obj W, hxW, _,
    hg.map (X.toPresheafedSpace.presheaf.map (homOfLE hle).op).hom.property⟩

/-! ### Analytic points along morphisms -/

section Morphisms

variable {Y : PreAdicSpace.{u}}

/-- **A point over an analytic point is analytic**: a morphism of pre-adic spaces pulls the
analytic points of its target back into those of its source, because its maps on sections are
continuous ring homomorphisms, which send pseudouniformisers to pseudouniformisers. -/
theorem preimage_analyticPoints_subset (f : Y ⟶ X) :
    f.base ⁻¹' X.analyticPoints ⊆ Y.analyticPoints :=
  fun _ ⟨U, hxU, _, hg⟩ ↦ ⟨(Opens.map f.base).obj U, hxU, _, hg.map (f.c.app (op U)).hom.property⟩

/-- A morphism of pre-adic spaces sends analytic points to analytic points exactly when the
analytic points of its source are the preimage of those of its target. -/
theorem preimage_analyticPoints_eq_iff_mapsTo (f : Y ⟶ X) :
    f.base ⁻¹' X.analyticPoints = Y.analyticPoints ↔
      Set.MapsTo f.base Y.analyticPoints X.analyticPoints :=
  ⟨fun h ↦ Set.mapsTo_iff_subset_preimage.mpr h.ge,
    fun h ↦ (preimage_analyticPoints_subset f).antisymm (Set.mapsTo_iff_subset_preimage.mp h)⟩

/-- **Open immersions send analytic points to analytic points**: an open immersion `f : Y ⟶ X`
identifies `Y` with the open subspace of `X` on its image, whose analytic points are the points
that are analytic in `X`. -/
theorem mapsTo_analyticPoints_of_isOpenImmersion (f : Y ⟶ X) [IsOpenImmersion f] :
    Set.MapsTo f.base Y.analyticPoints X.analyticPoints := by
  intro y hy
  let e := IsOpenImmersion.isoRestrict f
  -- `e⁻¹` pulls the analytic points of `Y` back into those of `X|_{f(Y)}`
  have hy' : e.hom.base y ∈ (X.restrict f.isOpenEmbedding).analyticPoints := by
    refine preimage_analyticPoints_subset e.inv ?_
    rwa [Set.mem_preimage, ← ConcreteCategory.comp_apply, ← comp_base, e.hom_inv_id]
  rw [analyticPoints_restrict] at hy'
  -- `e` followed by the inclusion of `X|_{f(Y)}` is `f`, and that inclusion is `f` on points
  rwa [← IsOpenImmersion.isoRestrict_hom_ofRestrict f, comp_base, ConcreteCategory.comp_apply,
    ofRestrict_base]

/-- **Open immersions identify analytic points**: a point of the source of an open immersion is
analytic exactly when its image is. -/
@[simp]
theorem preimage_analyticPoints_of_isOpenImmersion (f : Y ⟶ X) [IsOpenImmersion f] :
    f.base ⁻¹' X.analyticPoints = Y.analyticPoints :=
  (preimage_analyticPoints_eq_iff_mapsTo f).mpr (mapsTo_analyticPoints_of_isOpenImmersion f)

/-- A morphism followed by an open immersion sends analytic points to analytic points exactly when
the morphism itself does. -/
theorem mapsTo_analyticPoints_comp_iff_of_isOpenImmersion {Z : PreAdicSpace.{u}} (f : Y ⟶ X)
    (g : X ⟶ Z) [IsOpenImmersion g] :
    Set.MapsTo (f ≫ g).base Y.analyticPoints Z.analyticPoints ↔
      Set.MapsTo f.base Y.analyticPoints X.analyticPoints := by
  rw [← preimage_analyticPoints_of_isOpenImmersion g]
  exact ⟨fun h _ hy ↦ h hy, fun h _ hy ↦ h hy⟩

end Morphisms

/-! ### The analytic locus -/

variable (X)

/-- **The analytic locus** `X_a` of a pre-adic space `X` (Wedhorn, Remark 8.37): the open
subspace of `X` on its analytic points. -/
noncomputable def analyticLocus : PreAdicSpace.{u} :=
  X.restrict (Opens.isOpenEmbedding ⟨X.analyticPoints, X.isOpen_analyticPoints⟩)

/-- The inclusion `X_a ⟶ X` of the analytic locus, an open immersion. -/
noncomputable def analyticLocus.ι : X.analyticLocus ⟶ X :=
  X.ofRestrict _

instance : IsOpenImmersion (analyticLocus.ι X) :=
  IsOpenImmersion.ofRestrict X _

/-- The image of the analytic locus is the set of analytic points. -/
@[simp]
theorem analyticLocus.range_ι : Set.range (analyticLocus.ι X).base = X.analyticPoints := by
  rw [analyticLocus.ι, ofRestrict_base]
  exact Opens.set_range_inclusion' _

/-- **The analytic locus is analytic**: every point of `X_a` is analytic. -/
@[simp]
theorem analyticPoints_analyticLocus : X.analyticLocus.analyticPoints = Set.univ := by
  rw [analyticLocus, analyticPoints_restrict]
  exact Set.eq_univ_of_forall fun x ↦ x.property

/-- The inclusion of the analytic locus is an isomorphism exactly when every point of `X` is
analytic. -/
theorem isIso_analyticLocus_ι_iff : IsIso (analyticLocus.ι X) ↔ X.analyticPoints = Set.univ := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [← analyticLocus.range_ι, Set.range_eq_univ]
    exact (TopCat.homeoOfIso (forgetToTop.mapIso (asIso (analyticLocus.ι X)))).surjective
  · have e : Set.range (analyticLocus.ι X).base = Set.range (𝟙 X : X ⟶ X).base := by
      simp [h]
    rw [← IsOpenImmersion.isoOfRangeEq_hom_comp (analyticLocus.ι X) (𝟙 X) e, Category.comp_id]
    infer_instance

section Lift

variable {X} {T : PreAdicSpace.{u}} (g : T ⟶ X)

/-- **The universal property of the analytic locus**: a morphism whose image consists of analytic
points factors through `X_a`, uniquely (`analyticLocus.lift_uniq`). -/
noncomputable def analyticLocus.lift (hg : Set.range g.base ⊆ X.analyticPoints) :
    T ⟶ X.analyticLocus :=
  IsOpenImmersion.lift (analyticLocus.ι X) g (by rwa [analyticLocus.range_ι])

/-- The factorisation through the analytic locus composes with the inclusion to the original
morphism. -/
@[reassoc (attr := simp)]
theorem analyticLocus.lift_ι (hg : Set.range g.base ⊆ X.analyticPoints) :
    analyticLocus.lift g hg ≫ analyticLocus.ι X = g :=
  IsOpenImmersion.lift_fac _ _ _

/-- A factorisation through the analytic locus is the lift. -/
theorem analyticLocus.lift_uniq (hg : Set.range g.base ⊆ X.analyticPoints)
    (l : T ⟶ X.analyticLocus) (hl : l ≫ analyticLocus.ι X = g) : l = analyticLocus.lift g hg :=
  IsOpenImmersion.lift_uniq _ _ _ l hl

/-- A morphism factors through the analytic locus exactly when its image consists of analytic
points. -/
theorem analyticLocus.exists_comp_ι_eq_iff :
    (∃ l : T ⟶ X.analyticLocus, l ≫ analyticLocus.ι X = g) ↔
      Set.range g.base ⊆ X.analyticPoints := by
  refine ⟨?_, fun hg ↦ ⟨analyticLocus.lift g hg, analyticLocus.lift_ι g hg⟩⟩
  rintro ⟨l, rfl⟩
  rw [← analyticLocus.range_ι, comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end Lift

section Map

variable {X} {Y Z : PreAdicSpace.{u}} (f : Y ⟶ X)
  (hf : Set.MapsTo f.base Y.analyticPoints X.analyticPoints)

/-- **Restriction of a morphism to analytic loci**: a morphism sending analytic points to
analytic points, for instance an adic morphism (Wedhorn, Proposition 8.39), restricts to a
morphism `Y_a ⟶ X_a`, the unique one compatible with the inclusions (`analyticLocusMap_ι`). -/
noncomputable def analyticLocusMap : Y.analyticLocus ⟶ X.analyticLocus :=
  analyticLocus.lift (analyticLocus.ι Y ≫ f) <| by
    rintro _ ⟨y, rfl⟩
    exact hf (analyticLocus.range_ι Y ▸ Set.mem_range_self y)

/-- The restriction to analytic loci commutes with the inclusions. -/
@[reassoc (attr := simp)]
theorem analyticLocusMap_ι :
    analyticLocusMap f hf ≫ analyticLocus.ι X = analyticLocus.ι Y ≫ f :=
  analyticLocus.lift_ι _ _

/-- The restriction of the identity to the analytic locus is the identity. -/
@[simp]
theorem analyticLocusMap_id
    (h : Set.MapsTo (𝟙 X : X ⟶ X).base X.analyticPoints X.analyticPoints) :
    analyticLocusMap (𝟙 X) h = 𝟙 X.analyticLocus := by
  rw [← cancel_mono (analyticLocus.ι X), analyticLocusMap_ι, Category.id_comp, Category.comp_id]

/-- The restriction of a composite to analytic loci is the composite of the restrictions. -/
theorem analyticLocusMap_comp (g : X ⟶ Z)
    (hg : Set.MapsTo g.base X.analyticPoints Z.analyticPoints)
    (hfg : Set.MapsTo (f ≫ g).base Y.analyticPoints Z.analyticPoints) :
    analyticLocusMap (f ≫ g) hfg = analyticLocusMap f hf ≫ analyticLocusMap g hg := by
  rw [← cancel_mono (analyticLocus.ι Z), analyticLocusMap_ι, Category.assoc, analyticLocusMap_ι,
    analyticLocusMap_ι_assoc]

end Map

/-- The analytic locus of an adic space is an adic space, an open adic subspace. -/
theorem isAdic_analyticLocus (hX : isAdic X) : isAdic X.analyticLocus :=
  isAdic_restrict _ hX

end PreAdicSpace

namespace ValuationSpectrum

open PairOfDefinition

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
  (hP : P.ringOfDefinition ≤ Aplus)

/-- **The analytic points of `Spa(A, A⁺)` are its analytic locus** (Wedhorn, Proposition and
Definition 8.36): a point of the adic spectrum has a neighbourhood whose sections contain a
pseudouniformiser exactly when its support is not open. The ring `A` need not be complete. -/
@[simp]
theorem analyticPoints_presentationLimitPreAdicSpace :
    (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints =
      (Subtype.val ⁻¹' spaAnalytic Aplus : Set (spa Aplus)) := by
  ext x
  constructor
  · rintro ⟨U, hxU, f, hf⟩
    -- restrict `f` to a rational neighbourhood `R(T/s) ⊆ U` of `x`, whose sections are `A⟨T/s⟩`
    obtain ⟨i, hi⟩ := exists_presentationIndex_mem (P := P) hxU
    let _ := locUniformSpace P i.pres.num i.pres.den _ i.pres.hasDenominatorPower
    have _ := isUniformAddGroup_locUniformSpace P i.pres.num i.pres.den _ i.pres.hasDenominatorPower
    have _ := isTopologicalRing_locUniformSpace P i.pres.num i.pres.den _
      i.pres.hasDenominatorPower
    have _ := isHuberRing_completion_locTopology P i.pres.num i.pres.den _
      i.pres.hasDenominatorPower
    let φ := (eqToHom (presentationLimitPresheaf_obj P Aplus (op U))).hom ≫
      (presentationLimitπToPresentation Aplus U i).hom ≫
      eqToHom (completionLocObj_obj P i.pres.num i.pres.den _ i.pres.hasDenominatorPower)
    -- the image of `f` is a pseudouniformiser of `A⟨T/s⟩`, which is therefore a Tate ring
    exact rationalSubset_subset_spaAnalytic_of_isTateRing P hP i.pres.num i.pres.den _
      i.pres.hasDenominatorPower ⟨⟨_, hf.map φ.property⟩⟩ (mem_spaBasicOpen.mp hi)
  · intro hx
    -- `x` lies in a rational chart `R(T/g)` with `g` topologically nilpotent
    obtain ⟨T, g, hT, hxg, hnil⟩ :=
      exists_mem_rationalSubset_isTopologicallyNilpotent_of_mem_spaAnalytic P Aplus hx
    let p : Presentation P := ⟨T, g, P.hasDenominatorPower_of_isOpen_span _ _ _ hT⟩
    let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    -- the image of `g` in `A⟨T/g⟩`, the sections over `R(T/g)`, is a pseudouniformiser
    let ψ := eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm ≫
      (presentationLimitRationalIso Aplus hAplus p hT).inv.hom ≫
      (eqToHom (presentationLimitPresheaf_obj P Aplus (op (spaBasicOpen Aplus T g))).symm).hom
    exact ⟨spaBasicOpen Aplus T g, mem_spaBasicOpen.mpr hxg, _,
      (isPseudoUniformizer_toCompletionLoc P _ _ _ p.hasDenominatorPower hnil).map ψ.property⟩

/-- **An open subspace of `Spa(A, A⁺)` contained in the analytic locus has only analytic points.**
-/
theorem analyticPoints_presentationLimitPreAdicSpace_restrict_eq_univ {U : TopCat.{u}}
    {f : U ⟶ TopCat.of (spa Aplus)} (hf : IsOpenEmbedding f)
    (hfa : ∀ x, (f x).val ∈ spaAnalytic Aplus) :
    ((presentationLimitPreAdicSpace P Aplus hAplus hP).restrict hf).analyticPoints = Set.univ := by
  refine (PreAdicSpace.analyticPoints_restrict
    (X := presentationLimitPreAdicSpace P Aplus hAplus hP) hf).trans
      (Set.eq_univ_of_forall fun x ↦ ?_)
  rw [analyticPoints_presentationLimitPreAdicSpace]
  exact hfa x

/-- **Every point of the adic spectrum of a Tate ring is analytic**: over a Tate ring the
analytic locus is the whole adic spectrum (Wedhorn, Remark 7.40(3)). -/
theorem analyticPoints_presentationLimitPreAdicSpace_of_isTateRing [IsTateRing A] :
    (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints = Set.univ := by
  rw [analyticPoints_presentationLimitPreAdicSpace, spaAnalytic_eq_spa_of_isTateRing]
  exact Set.eq_univ_of_forall fun x ↦ x.property

/-- **Covering analytic points of `Spa(A, A⁺)` by standard analytic rational opens.** Let `Q` be a
property of objects of `𝒱^pre` that holds on every rational open `R(T/s)` of `Spa(A, A⁺)` with `T`
spanning an open ideal and `s` topologically nilpotent. Then every analytic point of `Spa(A, A⁺)`
lies in an open of `propOpens Q`, namely one of the charts `R(G/g)` where `G` is a finite generating
set of `P.idealOfDefinition`. -/
theorem exists_mem_propOpens_of_mem_analyticPoints (Q : ObjectProperty PreAdicSpace.{u})
    (hQ : ∀ {T : Finset A} {s : A},
      IsOpen (Ideal.span (T : Set A) : Set A) → IsTopologicallyNilpotent s →
      spaBasicOpen Aplus T s ∈ (presentationLimitPreAdicSpace P Aplus hAplus hP).propOpens Q)
    {y : presentationLimitPreAdicSpace P Aplus hAplus hP}
    (hy : y ∈ (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints) :
    ∃ W ∈ (presentationLimitPreAdicSpace P Aplus hAplus hP).propOpens Q, y ∈ W := by
  classical
  obtain ⟨G, hG⟩ := P.fg_idealOfDefinition
  -- `presentationLimitPreAdicSpace` has underlying type `spa Aplus`, so `Set.mem_preimage`
  -- views `y` as an element of `spa Aplus`.
  have hy' : (y : spa Aplus).val ∈ spaAnalytic Aplus :=
    Set.mem_preimage.mp (by rwa [analyticPoints_presentationLimitPreAdicSpace] at hy)
  rw [spaAnalytic_eq_biUnion_rationalSubset P Aplus G hG] at hy'
  obtain ⟨g, hg, hyg⟩ := Set.mem_iUnion₂.mp hy'
  refine ⟨spaBasicOpen Aplus (G.image (↑)) g, hQ ?_ ?_, mem_spaBasicOpen.mpr hyg⟩
  · exact P.span_image_eq_extendedIdealOfDefinition G hG ▸ P.isOpen_extendedIdealOfDefinition
  · exact P.isTopologicallyNilpotent_of_mem_idealOfDefinition
      (hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hg))

end ValuationSpectrum

namespace PreAdicSpace

open ValuationSpectrum

/-- Transporting a standard analytic rational open from an affinoid chart `X|_V ≅ Spa(A, A⁺)` back
to `X`: if `x` is an analytic point of `X` lying in `V` and `Q` holds on rational opens of
`Spa(A, A⁺)` with topologically nilpotent denominator, then `x` lies in an open of `X.propOpens Q`.
-/
theorem exists_mem_propOpens_of_mem_analyticPoints {X : PreAdicSpace.{u}}
    (Q : ObjectProperty PreAdicSpace.{u}) [Q.IsClosedUnderIsomorphisms]
    {x : X} (hx : x ∈ X.analyticPoints) {V : Opens X} (hxV : x ∈ V)
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Aplus)
    (e : X.restrict V.isOpenEmbedding ≅ presentationLimitPreAdicSpace P Aplus hAplus hP)
    (hQ : ∀ {T : Finset A} {s : A},
      IsOpen (Ideal.span (T : Set A) : Set A) → IsTopologicallyNilpotent s →
      spaBasicOpen Aplus T s ∈ (presentationLimitPreAdicSpace P Aplus hAplus hP).propOpens Q) :
    ∃ U ∈ X.propOpens Q, x ∈ U := by
  let x' : X.restrict V.isOpenEmbedding := ⟨x, hxV⟩
  have hx' : x' ∈ (X.restrict V.isOpenEmbedding).analyticPoints := by
    rwa [analyticPoints_restrict]
  obtain ⟨W, hW, hyW⟩ := ValuationSpectrum.exists_mem_propOpens_of_mem_analyticPoints
    P Aplus hAplus hP Q hQ (mapsTo_analyticPoints_of_isOpenImmersion e.hom hx')
  exact ⟨V.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj W),
    (mem_propOpens_restrict_iff X V.isOpenEmbedding Q _).mp
      ((map_hom_base_mem_propOpens_iff Q e).mpr hW),
    ⟨x', hyW, rfl⟩⟩

end PreAdicSpace

namespace ValuationSpectrum

open PreAdicSpace

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  (P : PairOfDefinition A) (P' : PairOfDefinition B) {Aplus : Subring A} {Bplus : Subring B}
  (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b)
  (hP : P.ringOfDefinition ≤ Aplus) (hP' : P'.ringOfDefinition ≤ Bplus)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
    (presentationLimitPresheaf P' Bplus))

/-- **Wedhorn Lemma 7.46(1), on adic spectra**: if `φ` is adic, the morphism `Spa(φ)` it induces
sends analytic points to analytic points. -/
theorem _root_.TauCeti.Huber.IsAdicHom.mapsTo_analyticPoints_presentationLimitPreAdicSpaceComap
    {φ : A →+* B} (hφ : IsAdicHom φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (presentationLimitPreAdicSpaceComap φ hφ.continuous hplus hAplus hBplus hP hP'
        hsheaf).base
      (presentationLimitPreAdicSpace P' Bplus hBplus hP').analyticPoints
      (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints := by
  intro x hx
  rw [analyticPoints_presentationLimitPreAdicSpace] at hx ⊢
  have h := hφ.mapsTo_spaAnalytic hplus hx
  rw [← presentationLimitPreAdicSpaceComap_base_val φ hφ.continuous hplus hAplus hBplus hP hP'
    hsheaf x] at h
  exact h

/-- **Wedhorn Lemma 7.46, on adic spectra**: for a continuous `φ : A → B` with `B` complete, the
morphism `Spa(φ)` it induces sends analytic points to analytic points exactly when `φ` is adic. -/
theorem mapsTo_analyticPoints_presentationLimitPreAdicSpaceComap_iff {B : Type u} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T2Space B]
    (P' : PairOfDefinition B) {Bplus : Subring B}
    (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (presentationLimitPreAdicSpaceComap φ hφ hplus hAplus hBplus hP hP' hsheaf).base
        (presentationLimitPreAdicSpace P' Bplus hBplus hP').analyticPoints
        (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints ↔ IsAdicHom φ := by
  have : IsHuberRing A := ⟨⟨P⟩⟩
  have : IsHuberRing B := ⟨⟨P'⟩⟩
  refine ⟨fun h ↦ isAdicHom_of_mapsTo_spaAnalytic hφ (Aplus := Aplus)
    (fun _ hb ↦ mem_powerBoundedSubring.mpr (hBplus hb)) fun v hv ↦ ?_,
    fun h ↦ h.mapsTo_analyticPoints_presentationLimitPreAdicSpaceComap P P' hAplus hBplus hP hP'
      hsheaf hplus⟩
  -- read `v` as a point of `Spa(B, B⁺)`, analytic there
  let x : presentationLimitPreAdicSpace P' Bplus hBplus hP' := ⟨v, spaAnalytic_subset_spa _ hv⟩
  have hx : x ∈ (presentationLimitPreAdicSpace P' Bplus hBplus hP').analyticPoints := by
    rw [analyticPoints_presentationLimitPreAdicSpace]
    exact hv
  have hφx := h hx
  rw [analyticPoints_presentationLimitPreAdicSpace] at hφx
  -- membership in the preimage under `Subtype.val` is membership of the underlying valuation
  have hφx' : ((presentationLimitPreAdicSpaceComap φ hφ hplus hAplus hBplus hP hP' hsheaf).base x :
      spa Aplus).val ∈ spaAnalytic Aplus := hφx
  rwa [presentationLimitPreAdicSpaceComap_base_val] at hφx'

end ValuationSpectrum

namespace AdicSpace

variable (X : AdicSpace.{u})

/-- **The analytic locus** `X_a` of an adic space `X` (Wedhorn, Remark 8.37): the open adic
subspace of `X` on its analytic points. -/
noncomputable def analyticLocus : AdicSpace.{u} :=
  ⟨X.obj.analyticLocus, PreAdicSpace.isAdic_analyticLocus X.obj X.property⟩

/-- The pre-adic space underlying the analytic locus of an adic space is the analytic locus of
the underlying pre-adic space. -/
@[simp]
theorem analyticLocus_obj : X.analyticLocus.obj = X.obj.analyticLocus :=
  (rfl)

/-- The inclusion `X_a ⟶ X` of the analytic locus of an adic space, transported along
`analyticLocus_obj` from the inclusion of the analytic locus of the underlying pre-adic space. -/
noncomputable def analyticLocus.ι : X.analyticLocus ⟶ X :=
  ObjectProperty.homMk (eqToHom (analyticLocus_obj X) ≫ PreAdicSpace.analyticLocus.ι X.obj)

/-- The underlying morphism of pre-adic spaces of the inclusion of the analytic locus. -/
@[simp]
theorem analyticLocus.ι_hom :
    (analyticLocus.ι X).hom = eqToHom (analyticLocus_obj X) ≫ PreAdicSpace.analyticLocus.ι X.obj :=
  (rfl)

instance : PreAdicSpace.IsOpenImmersion (analyticLocus.ι X).hom := by
  rw [analyticLocus.ι_hom]
  infer_instance

variable {X} {T : AdicSpace.{u}}

/-- The image of the analytic-locus inclusion is the set of analytic points. -/
-- Not a simp lemma: `analyticLocus.ι_hom` already simplifies the underlying morphism.
theorem analyticLocus.range_ι (X : AdicSpace.{u}) :
    Set.range (analyticLocus.ι X).hom.base = X.obj.analyticPoints := by
  have he : Function.Surjective
      (eqToHom (analyticLocus_obj X) : X.analyticLocus.obj ⟶ X.obj.analyticLocus).base :=
    (TopCat.homeoOfIso (PreAdicSpace.forgetToTop.mapIso
      (eqToIso (analyticLocus_obj X)))).surjective
  rw [analyticLocus.ι_hom, PreAdicSpace.comp_base, TopCat.coe_comp, he.range_comp]
  exact PreAdicSpace.analyticLocus.range_ι X.obj

/-- A map whose image consists of analytic points factors through the analytic locus. -/
noncomputable def analyticLocus.lift (g : T ⟶ X)
    (hg : Set.range g.hom.base ⊆ X.obj.analyticPoints) : T ⟶ X.analyticLocus :=
  ObjectProperty.homMk (PreAdicSpace.analyticLocus.lift g.hom hg ≫
    eqToHom (analyticLocus_obj X).symm)

/-- Composing the factorization with the open inclusion recovers the original map. -/
@[reassoc (attr := simp)]
theorem analyticLocus.lift_ι (g : T ⟶ X)
    (hg : Set.range g.hom.base ⊆ X.obj.analyticPoints) :
    analyticLocus.lift g hg ≫ analyticLocus.ι X = g := by
  apply ObjectProperty.hom_ext
  simp [analyticLocus.lift, analyticLocus.ι_hom]

/-- The factorization through the analytic locus is unique. -/
theorem analyticLocus.lift_uniq (g : T ⟶ X)
    (hg : Set.range g.hom.base ⊆ X.obj.analyticPoints)
    (l : T ⟶ X.analyticLocus) (hl : l ≫ analyticLocus.ι X = g) :
    l = analyticLocus.lift g hg := by
  rw [← cancel_mono (analyticLocus.ι X), hl, analyticLocus.lift_ι]

/-- A morphism factors through the analytic locus exactly when its image is analytic. -/
theorem analyticLocus.exists_comp_ι_eq_iff (g : T ⟶ X) :
    (∃ l : T ⟶ X.analyticLocus, l ≫ analyticLocus.ι X = g) ↔
      Set.range g.hom.base ⊆ X.obj.analyticPoints := by
  refine ⟨?_, fun hg ↦ ⟨analyticLocus.lift g hg, analyticLocus.lift_ι g hg⟩⟩
  rintro ⟨l, rfl⟩
  rw [← analyticLocus.range_ι X, ObjectProperty.FullSubcategory.comp_hom,
    PreAdicSpace.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end AdicSpace

end TauCeti
