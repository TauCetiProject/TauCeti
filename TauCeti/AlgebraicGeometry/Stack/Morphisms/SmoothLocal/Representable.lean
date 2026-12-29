/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Morphisms.SmoothLocal
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct

/-!
# Smooth-local properties of representable and of surjective morphisms of stacks

For a morphism `f : X ⟶ Y` of stacks which is representable by algebraic spaces there are two
readings of a property `P` of morphisms of schemes: `SmoothLocal P f`, tested on smooth atlases, and
`RepresentableProperty (Spaces.EtaleLocal P) f`, which says that for every scheme `T` over `Y` the
morphism of algebraic spaces `T ×_Y X ⟶ T` has `P` étale locally. They agree if `P` is stable under
base change, smooth local on the source and on the target, and satisfies the étale-local conditions
under which `Spaces.EtaleLocal P` does not depend on the étale charts. In particular, for a morphism
of algebraic spaces, `SmoothLocal P` is `Spaces.EtaleLocal P`.

For `P` surjectivity, no representability is needed: `SmoothLocal @Surjective f` holds exactly when
the map `|X| → |Y|` on points is surjective.

## Main results

* `TauCeti.AlgebraicGeometry.smoothLocal_iff_representableProperty`: the two readings agree for a
  morphism representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.smoothLocal_ofSheafMap_iff`: agreement for morphisms of algebraic
  spaces.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.smoothLocal_smooth`: a smooth atlas is a smooth morphism of
  stacks.
* `TauCeti.AlgebraicGeometry.smoothLocal_surjective_iff`: surjectivity is surjectivity on points.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme ofSheaf ofSheafMap ofSchemeMap)
open CategoryTheory.Pseudofunctor.StrongTrans (eq_of_iso_of_isDiscrete)

universe u

variable {P : MorphismProperty Scheme.{u}} {X Y Z : SchPseudofunctor.{u}} {T U V : Scheme.{u}}

/-! ### Morphisms representable by algebraic spaces -/

section Representable

variable [IsSmoothLocalOnSourceTarget P] [P.IsLocalAtSource Scheme.etalePrecoverage]
  [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion]

/-- If the base change of `f : X ⟶ Y` along `y : T ⟶ Y` is presented by an algebraic space `F` with
projection `α : F ⟶ T`, then the base change has `P` smooth locally on the source exactly when `α`
has `P` étale locally. -/
theorem smoothLocalOver_snd_iff_etaleLocal {f : X ⟶ Y} {y : (ofScheme T).toSchPseudofunctor ⟶ Y}
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj)
    (φ : (ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f)
    [∀ S, (φ.app S).toFunctor.IsEquivalence] {α : F ⟶ Scheme.fppfTopology.yoneda.obj T}
    (hα : φ ≫ twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap α) :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y) ↔ Spaces.EtaleLocal P α.hom := by
  -- An étale atlas `w` of `F` is a smooth atlas of its stack, and both sides are tested on it.
  obtain ⟨W, w, hw⟩ := hF.exists_etaleAtlas
  obtain ⟨h, hh⟩ := yoneda.map_surjective (w ≫ α.hom)
  let w' : Scheme.fppfTopology.yoneda.obj W ⟶ F := ⟨w⟩
  have hw' : SmoothAtlas (X := (ofSheaf F).toSchPseudofunctor) (U := W) (ofSheafMap w') :=
    Spaces.EtaleAtlas.smoothAtlas (a := w') hw
  have hhw : w' ≫ α = Scheme.fppfTopology.yoneda.map h := Sheaf.hom_ext hh.symm
  let q : (ofSheaf F).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor := ofSheafMap α
  have hq : SmoothLocalOver P q ↔ P h := hw'.smoothLocalOver_iff
    (eq_of_iso_of_isDiscrete ((StackInGroupoids.ofSheafMapComp w' α).symm ≪≫
      eqToIso (congrArg ofSheafMap hhw)))
  refine .trans ?_ (hq.trans (Spaces.EtaleLocal.iff_of_etaleAtlas hw
    (Spaces.EtaleAtlas.of_isIso (𝟙 _)).etale (by rw [hh, Category.comp_id])).symm)
  exact (smoothLocalOver_fst_iff f y).symm.trans
      (smoothLocalOver_iff_of_sourceEquiv φ (eqToIso hα.symm)).symm

/-- **Agreement on representable morphisms.** Let `f : X ⟶ Y` be representable by algebraic spaces,
where `Y` has a smooth atlas. Then `f` has `P` in the sense of smooth atlases exactly when the base
changes of `f` to schemes, which are morphisms of algebraic spaces, have `P` étale locally. -/
theorem smoothLocal_iff_representableProperty [P.IsStableUnderBaseChange] {f : X ⟶ Y}
    (hf : IsRepresentableBySpaces f)
    (hY : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v) :
    SmoothLocal P f ↔ RepresentableProperty (Spaces.EtaleLocal P) f := by
  rw [representableProperty_iff_forall_exists]
  refine ⟨fun h T y ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1
      ((isRepresentableBySpaces_iff f).1 hf y)
    obtain ⟨α, hα⟩ := StackInGroupoids.exists_ofSheafMap_eq (G := Scheme.fppfTopology.yoneda.obj T)
      (φ ≫ twoFiberProduct.fst.{u + 1, u} y f)
    exact ⟨F, φ, α, hF, hφ, hα,
      (smoothLocalOver_snd_iff_etaleLocal hF φ hα).1 (h.smoothLocalOver_snd y)⟩
  · obtain ⟨V, v, hv⟩ := hY
    obtain ⟨F, φ, α, hF, hφ, hα, hP⟩ := h v
    exact hv.smoothLocal_iff.2 ((smoothLocalOver_snd_iff_etaleLocal hF φ hα).2 hP)

/-- **Agreement with algebraic spaces.** A morphism of algebraic spaces has `P` as a morphism of
stacks exactly when it has `P` étale locally. -/
theorem smoothLocal_ofSheafMap_iff [P.IsStableUnderBaseChange]
    {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj)
    (hG : Spaces.IsAlgebraicSpace G.obj) (α : F ⟶ G) :
    SmoothLocal P (X := (ofSheaf F).toSchPseudofunctor) (Y := (ofSheaf G).toSchPseudofunctor)
      (ofSheafMap α) ↔ Spaces.EtaleLocal P α.hom := by
  obtain ⟨V, b, hb⟩ := hG.exists_etaleAtlas
  let b' : Scheme.fppfTopology.yoneda.obj V ⟶ G := ⟨b⟩
  exact (smoothLocal_iff_representableProperty (.ofSheafMap hF hG α)
    ⟨V, _, Spaces.EtaleAtlas.smoothAtlas (a := b') hb⟩).trans
      (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hG α)

end Representable

/-- A smooth atlas is a smooth morphism of stacks. -/
theorem SmoothAtlas.smoothLocal_smooth {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) : SmoothLocal @Smooth a :=
  (smoothLocal_iff_representableProperty (P := @Smooth) ha.smooth.isRepresentableBySpaces
    ⟨U, a, ha⟩).2 ha.smooth

/-! ### Surjective morphisms -/

section Surjective

/-- The projection `X ×_Z Y ⟶ Y` is surjective on points if `X ⟶ Z` is. -/
theorem pointSetMap_snd_surjective {f : X ⟶ Z} (hf : Function.Surjective (pointSetMap f))
    (g : Y ⟶ Z) :
    Function.Surjective (pointSetMap (twoFiberProduct.snd.{u + 1, u} f g)) := fun q ↦
  let ⟨_, hp⟩ := hf (pointSetMap g q)
  let ⟨r, _, hr⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq f g hp
  ⟨r, hr⟩

/-- The projection `X ×_Z Y ⟶ X` is surjective on points if `Y ⟶ Z` is. -/
theorem pointSetMap_fst_surjective (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : Function.Surjective (pointSetMap g)) :
    Function.Surjective (pointSetMap (twoFiberProduct.fst.{u + 1, u} f g)) := fun p ↦
  let ⟨_, hq⟩ := hg (pointSetMap f p)
  let ⟨r, hr, _⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq f g hq.symm
  ⟨r, hr⟩

/-- Surjectivity on points may be tested after a base change which is surjective on points. -/
theorem pointSetMap_snd_surjective_iff (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : Function.Surjective (pointSetMap g)) :
    Function.Surjective (pointSetMap (twoFiberProduct.snd.{u + 1, u} f g)) ↔
      Function.Surjective (pointSetMap f) := by
  refine ⟨fun h z ↦ ?_, fun h ↦ pointSetMap_snd_surjective h g⟩
  obtain ⟨q, rfl⟩ := hg z
  obtain ⟨r, rfl⟩ := h q
  exact ⟨_, pointSetMap_fst_eq_pointSetMap_snd f g r⟩

/-- Let `u : U ⟶ Z` be a smooth atlas. A morphism `q` from `Z` to a scheme is surjective on points
exactly when its composite with `u` is surjective. -/
theorem SmoothAtlas.surjective_iff_pointSetMap_surjective
    {u : (ofScheme U).toSchPseudofunctor ⟶ Z} (hu : SmoothAtlas u)
    {q : Z ⟶ (ofScheme V).toSchPseudofunctor} {g : U ⟶ V} (hg : u ≫ q = ofSchemeMap g) :
    Surjective g ↔ Function.Surjective (pointSetMap q) := by
  have h : pointSetMap q ∘ pointSetOfHom u = schemeEquivPointSet V ∘ g := by
    funext x
    rw [Function.comp_apply, pointSetMap_pointSetOfHom, hg]
    exact pointSetOfHom_ofSheafMap_yoneda_map g x
  refine (surjective_iff g).trans (((schemeEquivPointSet V).comp_surjective g).symm.trans ?_)
  rw [← h]
  exact Function.Surjective.of_comp_iff _ hu.pointSetOfHom_surjective

/-- **Surjective morphisms of stacks.** A morphism `f : X ⟶ Y` of stacks with smooth atlases is
surjective, tested on smooth atlases, exactly when the map `|X| → |Y|` is surjective. -/
theorem smoothLocal_surjective_iff {f : X ⟶ Y}
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a)
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b) :
    SmoothLocal @Surjective f ↔ Function.Surjective (pointSetMap f) := by
  obtain ⟨V, v, hv⟩ := hY
  obtain ⟨U, u, hu⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hv.smooth.isRepresentableBySpaces.baseChange f) hX
  obtain ⟨g, hg⟩ := StackInGroupoids.exists_ofSchemeMap_eq
    (u ≫ twoFiberProduct.snd.{u + 1, u} f v)
  exact (SmoothLocal.atlas_independent (P := @Surjective) hv hu hg).trans
    ((hu.surjective_iff_pointSetMap_surjective hg).trans
      (pointSetMap_snd_surjective_iff f
        (pointSetOfHom_surjective_iff.1 hv.pointSetOfHom_surjective)))

/-- A smooth atlas is a surjective morphism of stacks. -/
theorem SmoothAtlas.smoothLocal_surjective {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) : SmoothLocal @Surjective a :=
  (smoothLocal_surjective_iff ⟨U, _, StackInGroupoids.smoothAtlas_id U⟩ ⟨U, a, ha⟩).2
    (pointSetOfHom_surjective_iff.1 ha.pointSetOfHom_surjective)

end Surjective

end TauCeti.AlgebraicGeometry
