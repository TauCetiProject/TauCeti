/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.Stack.PointSet.FiniteType
public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Point
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.ResidueField
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.LocallyClosed
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Descent

/-!
# Reduced one-point algebraic stacks

An algebraic stack `Z` is a *reduced singleton* if it is reduced and `|Z|` has exactly one point
(`TauCeti.AlgebraicGeometry.IsReducedSingleton`), and a *reduced Noetherian singleton* if it is
moreover locally Noetherian (`TauCeti.AlgebraicGeometry.IsReducedNoetherianSingleton`). This file
characterizes them by the morphisms `Spec K ⟶ Z` from spectra of fields.

* If one morphism `Spec K ⟶ Z` from the spectrum of a field is flat and surjective, then every such
  morphism is (Stacks, Lemma 100.11.1).
* `Z` is a reduced singleton exactly when there is a flat surjective morphism `Spec K ⟶ Z`, and also
  exactly when there is one which is moreover locally of finite type (Stacks, Lemma 100.11.2).
* `Z` is a reduced Noetherian singleton exactly when there is a flat surjective morphism
  `Spec K ⟶ Z` which is locally of finite presentation (Stacks, Lemma 100.11.3). Then `Z` is
  regular.

For the first statement, let `p : Spec K ⟶ Z` be flat and surjective and let `g : X ⟶ Z` be any
morphism representable by algebraic spaces. Then `Spec K ×_Z X` is flat over the field `K`, hence
over `Z`, and it is flat and surjective over `X`. So `g` is flat. For the others, let `U ⟶ Z` be a
smooth atlas. An atlas `W` of `U ×_Z Spec K` is smooth over the field `K`, hence regular, and it is
flat and surjective over `U`, so `U` is reduced. If `Spec K ⟶ Z` is locally of finite presentation
then `W ⟶ U` is open, and `U` is regular. Conversely, if `Z` is a reduced singleton then the
generic point of a component of `U` gives a flat morphism `Spec K ⟶ Z`, and a locally closed point
of `U` one which is locally of finite type.

The results are stated for pseudofunctors on schemes with a smooth atlas, as for
`TauCeti.AlgebraicGeometry.HasSmoothLocalProperty`; for an algebraic stack `Z` the atlas is
`IsAlgebraicStack.atlas`, and every morphism `Spec K ⟶ Z` is representable by algebraic spaces.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsReducedSingleton`,
  `TauCeti.AlgebraicGeometry.IsReducedNoetherianSingleton`: the definitions.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.flatSpace_of_flatSpace_inf_surjectiveOnPoints`,
  `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.flatSpace_inf_surjectiveOnPoints`: Stacks,
  Lemma 100.11.1.
* `TauCeti.AlgebraicGeometry.isReducedSingleton_iff_exists_flat`,
  `TauCeti.AlgebraicGeometry.isReducedSingleton_iff_exists_flat_locallyOfFiniteType`: Stacks,
  Lemma 100.11.2.
* `TauCeti.AlgebraicGeometry.isReducedNoetherianSingleton_iff_exists_flat`: Stacks, Lemma 100.11.3.
* `TauCeti.AlgebraicGeometry.IsReducedNoetherianSingleton.isRegularStack`: reduced Noetherian
  singletons are regular.
* `TauCeti.AlgebraicGeometry.isReducedSingleton_iff_of_isEquivalence`,
  `TauCeti.AlgebraicGeometry.isReducedNoetherianSingleton_iff_of_isEquivalence`: invariance under
  equivalence.
* `TauCeti.AlgebraicGeometry.isReducedNoetherianSingleton_ofScheme_iff`: for schemes, these are the
  spectra of fields.

## References

* [Stacks Project, Section 100.11](https://stacks.math.columbia.edu/tag/06ML)
-/

public section

open CategoryTheory Bicategory Topology
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids SchPseudofunctor

universe u

variable {X Y Z : SchPseudofunctor.{u}}

/-! ### Flat morphisms from the spectrum of a field -/

/-- Every morphism representable by algebraic spaces to a reduced scheme with at most one
point, for instance to the spectrum of a field, is flat. -/
theorem IsRepresentableBySpaces.flatSpace_of_isReduced_of_subsingleton {S : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsReduced S] [Subsingleton S]
    {f : X ⟶ (StackInGroupoids.ofScheme S).toSchPseudofunctor}
    (hf : IsRepresentableBySpaces f) : RepresentableProperty Spaces.FlatSpace f := by
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1
    (hf.isRepresentableBySpace (isRepresentableBySpace_ofScheme S))
  obtain ⟨α, hα⟩ := exists_ofSheafMap_eq (G := Scheme.fppfTopology.yoneda.obj S) (φ ≫ f)
  exact (representableProperty_iff_of_sourceEquiv φ (eqToIso hα.symm)).1
    ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF (.yoneda_obj S) α).2
      (Spaces.FlatSpace.of_isReduced_of_subsingleton hF.exists_etaleAtlas α.hom))

/-- Let `S` be a reduced scheme with at most one point, for instance the spectrum of a field, and
let `p : S ⟶ Z` be flat and surjective. Then every morphism `g : X ⟶ Z` representable by algebraic
spaces is flat. -/
theorem IsRepresentableBySpaces.flatSpace_of_flatSpace_inf_surjectiveOnPoints {S : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsReduced S] [Subsingleton S]
    {p : (StackInGroupoids.ofScheme S).toSchPseudofunctor ⟶ Z}
    (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p) {g : X ⟶ Z}
    (hg : IsRepresentableBySpaces g) : RepresentableProperty Spaces.FlatSpace g :=
  -- `S ×_Z X ⟶ X` is flat and surjective, and `S ×_Z X ⟶ S ⟶ Z` is flat.
  (hp.baseChange_snd g).of_precomp hg <|
    (representableProperty_iff_of_iso (twoFiberProduct.iso.{u + 1, u} p g)).1 <|
      (hg.baseChange p).flatSpace_of_isReduced_of_subsingleton.comp (hp.of_le inf_le_left)

/-- If there is a surjective morphism to `Z` from a scheme with at most one point, for instance from
the spectrum of a field, then `|Z|` has at most one point. -/
theorem RepresentableProperty.subsingleton_pointSet {S : Scheme.{u}} [Subsingleton S]
    {p : (StackInGroupoids.ofScheme S).toSchPseudofunctor ⟶ Z}
    (hp : RepresentableProperty Spaces.SurjectiveOnPoints p) : Subsingleton Z.pointSet :=
  (pointSetOfHom_surjective_iff.2
    ((pointSetMap_surjective_iff hp.isRepresentableBySpaces).2 hp)).subsingleton

/-- If `|Z|` has at most one point, every morphism representable by algebraic spaces from a nonempty
scheme to `Z` is surjective. -/
theorem IsRepresentableBySpaces.surjectiveOnPoints_of_subsingleton [Subsingleton Z.pointSet]
    {T : Scheme.{u}} [Nonempty T] {q : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Z}
    (hq : IsRepresentableBySpaces q) : RepresentableProperty Spaces.SurjectiveOnPoints q :=
  (pointSetMap_surjective_iff hq).1 <| pointSetOfHom_surjective_iff.1 fun _ ↦
    ⟨Classical.arbitrary T, Subsingleton.elim _ _⟩

/-- **One flat surjective point suffices** (Stacks, Lemma 100.11.1). Let `S` be a reduced scheme
with at most one point, for instance the spectrum of a field, and let `p : S ⟶ Z` be flat and
surjective. Then every morphism `q : T ⟶ Z` from a nonempty scheme, for instance from the spectrum
of any field, which is representable by algebraic spaces is flat and surjective. -/
theorem IsRepresentableBySpaces.flatSpace_inf_surjectiveOnPoints {S T : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsReduced S] [Subsingleton S] [Nonempty T]
    {p : (StackInGroupoids.ofScheme S).toSchPseudofunctor ⟶ Z}
    (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p)
    {q : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Z} (hq : IsRepresentableBySpaces q) :
    RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) q :=
  have := (hp.of_le inf_le_right).subsingleton_pointSet
  representableProperty_inf_iff.2 ⟨hq.flatSpace_of_flatSpace_inf_surjectiveOnPoints hp,
    hq.surjectiveOnPoints_of_subsingleton⟩

/-! ### Reduced singletons -/

/-- An algebraic stack `Z` is a *reduced singleton* if it is reduced and `|Z|` has exactly one
point. -/
structure IsReducedSingleton (Z : SchPseudofunctor.{u}) : Prop where
  /-- A reduced singleton is reduced. -/
  isReducedStack : IsReducedStack Z
  /-- A reduced singleton has at most one point. -/
  subsingleton_pointSet : Subsingleton Z.pointSet
  /-- A reduced singleton has a point. -/
  nonempty_pointSet : Nonempty Z.pointSet

/-- An algebraic stack `Z` is a *reduced Noetherian singleton* if it is reduced and locally
Noetherian and `|Z|` has exactly one point. -/
structure IsReducedNoetherianSingleton (Z : SchPseudofunctor.{u}) : Prop
    extends IsReducedSingleton Z where
  /-- A reduced Noetherian singleton is locally Noetherian. -/
  isLocallyNoetherianStack : IsLocallyNoetherianStack Z

/-- A reduced singleton has a flat surjective morphism from the spectrum of a field which is locally
of finite type. -/
theorem IsReducedSingleton.exists_flat_locallyOfFiniteType (hZ : IsReducedSingleton Z) :
    ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Z),
      RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p ∧
        RepresentableProperty Spaces.LocallyOfFiniteTypeSpace p := by
  obtain ⟨hZ, _, ⟨z⟩⟩ := hZ
  obtain ⟨U, a, ha, _⟩ := hasSmoothLocalProperty_iff.1 hZ
  have : Nonempty U := ⟨(ha.pointSetOfHom_surjective z).choose⟩
  -- A generic point `x` of the atlas gives a flat morphism `Spec κ(x) ⟶ U ⟶ Z`.
  obtain ⟨x, hx⟩ := U.exists_flat_fromSpecResidueField
  let g : Spec (.of (U.residueField x)) ⟶ U := U.fromSpecResidueField x
  have hg : RepresentableProperty Spaces.FlatSpace
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g) ≫ a) :=
    ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj _) (.yoneda_obj U) _).2
      (Spaces.FlatSpace.yoneda_map_iff.2 hx)).comp (ha.smoothSpace.of_le fun _ _ _ h ↦ h.flatSpace)
  -- A finite type point of `Z` is then flat too.
  obtain ⟨_, _, hz⟩ := ha.exists_isFiniteTypePoint_mem isClosed_univ.isLocallyClosed ⟨z, trivial⟩
  obtain ⟨K, _, p, -, hp, -⟩ := isFiniteTypePoint_def.1 hz
  exact ⟨K, _, p, hp.isRepresentableBySpaces.flatSpace_inf_surjectiveOnPoints
    (representableProperty_inf_iff.2
      ⟨hg, hg.isRepresentableBySpaces.surjectiveOnPoints_of_subsingleton⟩), hp⟩

/-- For a reduced singleton `Z`, every morphism to `Z` representable by algebraic spaces is
flat. -/
theorem IsReducedSingleton.flatSpace (hZ : IsReducedSingleton Z) {g : X ⟶ Z}
    (hg : IsRepresentableBySpaces g) : RepresentableProperty Spaces.FlatSpace g :=
  have ⟨_, _, _, hp, _⟩ := hZ.exists_flat_locallyOfFiniteType
  hg.flatSpace_of_flatSpace_inf_surjectiveOnPoints hp

/-- For a reduced singleton `Z`, every morphism to `Z` from a nonempty scheme, for instance from the
spectrum of a field, which is representable by algebraic spaces is flat and surjective. -/
theorem IsReducedSingleton.flatSpace_inf_surjectiveOnPoints (hZ : IsReducedSingleton Z)
    {T : Scheme.{u}} [Nonempty T] {q : (ofScheme T).toSchPseudofunctor ⟶ Z}
    (hq : IsRepresentableBySpaces q) :
    RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) q :=
  have ⟨_, _, _, hp, _⟩ := hZ.exists_flat_locallyOfFiniteType
  hq.flatSpace_inf_surjectiveOnPoints hp

/-- Let `S` be a reduced scheme with one point, for instance the spectrum of a field, and let
`p : S ⟶ Z` be flat and surjective. If `Z` has a smooth atlas, it is a reduced singleton. -/
theorem IsReducedSingleton.of_flat {S : Scheme.{u}} [_root_.AlgebraicGeometry.IsReduced S]
    [Subsingleton S] [Nonempty S]
    (hZ : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ Z), SmoothAtlas a)
    {p : (ofScheme S).toSchPseudofunctor ⟶ Z}
    (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p) :
    IsReducedSingleton Z where
  isReducedStack := by
    obtain ⟨U, a, ha⟩ := hZ
    -- `W` is smooth over `S`, hence reduced, and flat and surjective over `U`.
    obtain ⟨W, h, k, ⟨hh, hh'⟩, hk, -⟩ := hp.exists_ofSheafMap_comp_iso
      (fun _ _ _ hw ↦ ⟨hw.smoothSpace_inf_surjectiveOnPoints.1.flatSpace, hw.surjectiveOnPoints⟩) a
    have : Flat h := Spaces.FlatSpace.yoneda_map_iff.1 hh
    have : Surjective h := Spaces.SurjectiveOnPoints.yoneda_map_iff.1 hh'
    have : Smooth k := Spaces.SmoothSpace.yoneda_map_iff.1
      (hk (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints.1) ha.smoothSpace)
    have : _root_.AlgebraicGeometry.IsReduced W :=
      IsSmoothLocal.of_smooth (P := _root_.AlgebraicGeometry.IsReduced) k ‹_›
    exact hasSmoothLocalProperty_iff.2 ⟨U, a, ha, h.isReduced_of_flat_of_surjective⟩
  subsingleton_pointSet := (hp.of_le inf_le_right).subsingleton_pointSet
  nonempty_pointSet := ⟨pointSetOfHom p (Classical.arbitrary S)⟩

/-- **Reduced singletons and flat points** (Stacks, Lemma 100.11.2). A stack with a smooth atlas is
reduced with exactly one point if and only if there is a flat surjective morphism to it from the
spectrum of a field. -/
theorem isReducedSingleton_iff_exists_flat
    (hZ : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ Z), SmoothAtlas a) :
    IsReducedSingleton Z ↔
      ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Z),
        RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p :=
  ⟨fun h ↦ have ⟨K, _, p, hp, _⟩ := h.exists_flat_locallyOfFiniteType; ⟨K, _, p, hp⟩,
    fun ⟨_, _, _, hp⟩ ↦ .of_flat hZ hp⟩

/-- **Reduced singletons and flat points of finite type** (Stacks, Lemma 100.11.2). A stack with a
smooth atlas is reduced with exactly one point if and only if there is a flat surjective morphism to
it from the spectrum of a field which is locally of finite type. -/
theorem isReducedSingleton_iff_exists_flat_locallyOfFiniteType
    (hZ : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ Z), SmoothAtlas a) :
    IsReducedSingleton Z ↔
      ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Z),
        RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p ∧
          RepresentableProperty Spaces.LocallyOfFiniteTypeSpace p :=
  ⟨(·.exists_flat_locallyOfFiniteType), fun ⟨_, _, _, hp, _⟩ ↦ .of_flat hZ hp⟩

/-! ### Reduced Noetherian singletons -/

/-- A reduced Noetherian singleton has a flat surjective morphism from the spectrum of a field which
is locally of finite presentation. -/
theorem IsReducedNoetherianSingleton.exists_flat_locallyOfFinitePresentation
    (hZ : IsReducedNoetherianSingleton Z) :
    ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Z),
      RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p ∧
        RepresentableProperty Spaces.LocallyOfFinitePresentationSpace p := by
  obtain ⟨U, a, ha, _⟩ := hasSmoothLocalProperty_iff.1 hZ.isLocallyNoetherianStack
  obtain ⟨z⟩ := hZ.nonempty_pointSet
  -- A locally closed point `x` of the locally Noetherian atlas `U` is locally of finite
  -- presentation.
  obtain ⟨x, -, hx⟩ := isClosed_univ.isLocallyClosed.exists_isLocallyClosed_singleton_mem
    ⟨(ha.pointSetOfHom_surjective z).choose, trivial⟩
  have := Scheme.locallyOfFiniteType_fromSpecResidueField_iff.2 hx
  let g : Spec (.of (U.residueField x)) ⟶ U := U.fromSpecResidueField x
  have hg : RepresentableProperty Spaces.LocallyOfFinitePresentationSpace
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g) ≫ a) :=
    ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj _) (.yoneda_obj U) _).2
      (Spaces.LocallyOfFinitePresentationSpace.yoneda_map_iff.2
        (inferInstanceAs (LocallyOfFinitePresentation (U.fromSpecResidueField x))))).comp
          (ha.smoothSpace.of_le fun _ _ _ h ↦ h.locallyOfFinitePresentationSpace)
  exact ⟨U.residueField x, inferInstance, _,
    hZ.flatSpace_inf_surjectiveOnPoints hg.isRepresentableBySpaces, hg⟩

/-- Let `S` be a regular scheme, let `p : S ⟶ Z` be flat, surjective and locally of finite
presentation, and suppose that `Z` has a smooth atlas. Then `Z` is regular. -/
theorem IsRegularStack.of_flat_locallyOfFinitePresentation {S : Scheme.{u}} [IsRegular S]
    (hZ : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ Z), SmoothAtlas a)
    {p : (ofScheme S).toSchPseudofunctor ⟶ Z}
    (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p)
    (hp' : RepresentableProperty Spaces.LocallyOfFinitePresentationSpace p) :
    IsRegularStack Z := by
  obtain ⟨U, a, ha⟩ := hZ
  -- `W` is smooth over `S`, hence regular, and `W ⟶ U` is flat, surjective and open.
  obtain ⟨W, h, k, ⟨⟨hh, hh'⟩, hh''⟩, hk, -⟩ :=
    (representableProperty_inf_iff.2 ⟨hp, hp'⟩).exists_ofSheafMap_comp_iso
      (fun _ _ _ hw ↦ have hw' := hw.smoothSpace_inf_surjectiveOnPoints
        ⟨⟨hw'.1.flatSpace, hw'.2⟩, hw'.1.locallyOfFinitePresentationSpace⟩) a
  have : Flat h := Spaces.FlatSpace.yoneda_map_iff.1 hh
  have : Surjective h := Spaces.SurjectiveOnPoints.yoneda_map_iff.1 hh'
  have : LocallyOfFinitePresentation h :=
    Spaces.LocallyOfFinitePresentationSpace.yoneda_map_iff.1 hh''
  have : Smooth k := Spaces.SmoothSpace.yoneda_map_iff.1
    (hk (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints.1) ha.smoothSpace)
  exact hasSmoothLocalProperty_iff.2 ⟨U, a, ha, isRegular_of_forall_exists_flat fun y ↦
    ⟨W, h, inferInstance, h.isOpenMap, h.surjective y, .of_smooth k⟩⟩

/-- **Reduced Noetherian singletons and flat points** (Stacks, Lemma 100.11.3). A stack with a
smooth atlas is reduced and locally Noetherian with exactly one point if and only if there is a flat
surjective morphism to it from the spectrum of a field which is locally of finite presentation. -/
theorem isReducedNoetherianSingleton_iff_exists_flat
    (hZ : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ Z), SmoothAtlas a) :
    IsReducedNoetherianSingleton Z ↔
      ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Z),
        RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p ∧
          RepresentableProperty Spaces.LocallyOfFinitePresentationSpace p :=
  ⟨(·.exists_flat_locallyOfFinitePresentation), fun ⟨_, _, _, hp, hp'⟩ ↦
    ⟨.of_flat hZ hp, (IsRegularStack.of_flat_locallyOfFinitePresentation hZ hp
      hp').isLocallyNoetherianStack⟩⟩

/-- A reduced Noetherian singleton is regular. -/
theorem IsReducedNoetherianSingleton.isRegularStack (hZ : IsReducedNoetherianSingleton Z) :
    IsRegularStack Z :=
  have ⟨_, _, _, hp, hp'⟩ := hZ.exists_flat_locallyOfFinitePresentation
  have ⟨U, a, ha, _⟩ := hasSmoothLocalProperty_iff.1 hZ.isReducedStack
  .of_flat_locallyOfFinitePresentation ⟨U, a, ha⟩ hp hp'

/-! ### Invariance under equivalence -/

/-- Being a reduced singleton is invariant under equivalence of stacks. -/
theorem isReducedSingleton_iff_of_isEquivalence (f : Y ⟶ X)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : IsReducedSingleton Y ↔ IsReducedSingleton X := by
  have e := (pointSetHomeomorphOfIsEquivalence f).toEquiv
  have h := hasSmoothLocalProperty_iff_of_isEquivalence
    (P := _root_.AlgebraicGeometry.IsReduced) f
  exact ⟨fun ⟨h₁, _, _⟩ ↦ ⟨h.1 h₁, e.symm.subsingleton, e.symm.nonempty⟩,
    fun ⟨h₁, _, _⟩ ↦ ⟨h.2 h₁, e.subsingleton, e.nonempty⟩⟩

/-- Being a reduced Noetherian singleton is invariant under equivalence of stacks. -/
theorem isReducedNoetherianSingleton_iff_of_isEquivalence (f : Y ⟶ X)
    [∀ S, (f.app S).toFunctor.IsEquivalence] :
    IsReducedNoetherianSingleton Y ↔ IsReducedNoetherianSingleton X := by
  have h := isReducedSingleton_iff_of_isEquivalence f
  have h' := hasSmoothLocalProperty_iff_of_isEquivalence (P := IsLocallyNoetherian) f
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h.1 h₁, h'.1 h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h.2 h₁, h'.2 h₂⟩⟩

/-! ### Schemes -/

section Scheme

variable {U : Scheme.{u}}

/-- The stack of a scheme is a reduced singleton exactly when the scheme is reduced and has exactly
one point. -/
theorem isReducedSingleton_ofScheme_iff :
    IsReducedSingleton (ofScheme U).toSchPseudofunctor ↔
      _root_.AlgebraicGeometry.IsReduced U ∧ Subsingleton U ∧ Nonempty U :=
  ⟨fun ⟨h, h', h''⟩ ↦ ⟨isReducedStack_ofScheme_iff.1 h,
      (schemeEquivPointSet U).subsingleton_congr.2 h',
      (schemeEquivPointSet U).nonempty_congr.2 h''⟩,
    fun h ↦ ⟨isReducedStack_ofScheme_iff.2 h.1,
      (schemeEquivPointSet U).subsingleton_congr.1 h.2.1,
      (schemeEquivPointSet U).nonempty_congr.1 h.2.2⟩⟩

/-- The stack of the spectrum of a field is a reduced Noetherian singleton. -/
theorem isReducedNoetherianSingleton_ofScheme_Spec (K : Type u) [Field K] :
    IsReducedNoetherianSingleton (ofScheme (Spec (.of K))).toSchPseudofunctor :=
  ⟨isReducedSingleton_ofScheme_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩,
    isLocallyNoetherianStack_ofScheme_iff.2 inferInstance⟩

/-- The stack of a scheme is a reduced singleton exactly when the scheme is the spectrum of a
field. -/
theorem isReducedSingleton_ofScheme_iff_exists_iso :
    IsReducedSingleton (ofScheme U).toSchPseudofunctor ↔
      ∃ (K : Type u) (_ : Field K), Nonempty (U ≅ Spec (.of K)) := by
  rw [isReducedSingleton_ofScheme_iff]
  constructor
  · rintro ⟨_, _, ⟨x⟩⟩
    have := U.isIso_fromSpecResidueField_of_subsingleton x
    exact ⟨U.residueField x, inferInstance, ⟨(asIso (U.fromSpecResidueField x)).symm⟩⟩
  · rintro ⟨K, _, ⟨e⟩⟩
    exact ⟨isReduced_of_isOpenImmersion e.hom, e.hom.homeomorph.toEquiv.subsingleton,
      e.hom.homeomorph.toEquiv.nonempty⟩

/-- For the stack of a scheme, a reduced singleton is locally Noetherian, as the scheme is the
spectrum of a field. This fails for algebraic spaces (Stacks, Section 100.11). -/
theorem isReducedNoetherianSingleton_ofScheme_iff :
    IsReducedNoetherianSingleton (ofScheme U).toSchPseudofunctor ↔
      ∃ (K : Type u) (_ : Field K), Nonempty (U ≅ Spec (.of K)) := by
  refine ⟨fun h ↦ isReducedSingleton_ofScheme_iff_exists_iso.1 h.toIsReducedSingleton, fun h ↦
    ⟨isReducedSingleton_ofScheme_iff_exists_iso.2 h, isLocallyNoetherianStack_ofScheme_iff.2 ?_⟩⟩
  obtain ⟨K, _, ⟨e⟩⟩ := h
  exact isLocallyNoetherian_of_isOpenImmersion e.hom

end Scheme

end TauCeti.AlgebraicGeometry
