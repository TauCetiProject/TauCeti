/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# Surjective, flat and locally finitely presented morphisms of stacks lift objects fppf-locally

Let `g : Y' ⟶ Y` be a morphism of stacks in groupoids over schemes which is representable by
algebraic spaces, flat and locally of finite presentation, and surjective on points. Then every
object of `Y` over a scheme `T` lifts to `Y'` fppf-locally on `T`: an étale atlas of the algebraic
space `T ×_Y Y'` is a scheme which is flat and locally of finite presentation over `T`, surjects
onto `T`, and carries a lift of the object.

So properties of morphisms which descend along locally essentially surjective base changes descend
along such `g`. For gerbes this is Stacks, Lemma 101.28.5.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isLocallyEssSurj_of_flat_of_surjective`: such a
  morphism is fppf-locally essentially surjective.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isGerbeOver_fst_iff_of_flat`: for such
  a `g`, a morphism `f : X ⟶ Y` is a gerbe exactly when `Y' ×_Y X ⟶ Y'` is.

## References

* Stacks Project, Morphisms of Stacks, Lemma 101.28.5
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X Y Y' : StackInGroupoids.{u}}

/-- Let `z` be an object of `Y` over `T` with classifying morphism `h_T ⟶ Y`, and `t ∈ T`. If
`g : Y' ⟶ Y` is surjective on points, then `T ×_Y Y'` has an object over the spectrum of a field
whose image in `T` is `t`. -/
private lemma exists_fiber_of_surjective (g : Hom Y' Y)
    (hs : Function.Surjective (pointSetMap g)) {T : Scheme.{u}}
    (z : Y.toSchPseudofunctor.obj (.mk (op T))) (t : T) :
    ∃ (L : Type u) (_ : Field L) (w : (Stack.twoFiberProduct.{u + 1, u}
        (Y.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T z) g).obj
          (.mk (op (Spec (CommRingCat.of L))))),
      Set.range (show Spec (CommRingCat.of L) ⟶ T from w.fst.down.as) = {t} := by
  -- The point of `Y` given by the restriction of `z` to `t` lifts to `Y'`.
  let q : Spec (CommRingCat.of (T.residueField t)) ⟶ T := T.fromSpecResidueField t
  let x : Y.toSchPseudofunctor.FieldValuedObject :=
    ⟨T.residueField t, (Y.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z⟩
  obtain ⟨p, hp⟩ := hs x.toPoint
  obtain ⟨x', rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  rw [pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff] at hp
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := FieldValuedObject.related_iff.1 hp
  let ℓ : Spec (CommRingCat.of L) ⟶ T := Spec.map (CommRingCat.ofHom j) ≫ q
  refine ⟨L, inferInstance, ⟨⟨⟨ℓ⟩⟩, x'.restrict i, ?_⟩, ?_⟩
  · exact Y.toSchPseudofunctor.compIso q.op (Spec.map (CommRingCat.ofHom j)).op ℓ.op rfl z ≪≫
      e.symm ≪≫ (g.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x'.obj).symm
  · change Set.range ℓ = {t}
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      have h : ℓ s ∈ Set.range q := ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
      rwa [T.range_fromSpecResidueField t] at h
    · rintro _ rfl
      obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
      have h : ℓ s ∈ Set.range q := ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
      rw [T.range_fromSpecResidueField] at h
      exact ⟨s, h⟩

section Presentation

variable {g : Hom Y' Y} {T : Scheme.{u}} {z : Y.toSchPseudofunctor.obj (.mk (op T))}
  {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
  {φ : (ofSheaf F).toSchPseudofunctor ⟶
    Stack.twoFiberProduct.{u + 1, u} (Y.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T z) g}
  {α : F ⟶ Scheme.fppfTopology.yoneda.obj T}

/-- If `φ : F ⟶ T ×_Y Y'` lies over `α : F ⟶ h_T`, then the value of `φ` at a section `s` of `F`
lies over `α s`. -/
private lemma fst_app_obj_eq
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u}
      (Y.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T z) g = ofSheafMap α)
    {V : Scheme.{u}} (s : F.obj.obj (op V)) :
    ((φ.app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩).fst.down.as = α.hom.app (op V) s :=
  (congrArg (fun β : (ofSheaf F).Hom (ofScheme T) ↦
    ((β.app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩).down.as) hα).trans
      (congrArg (·.down.as) (ofSheafMap_app_toFunctor_obj α (.mk (op V)) ⟨⟨s⟩⟩))

/-- Let `φ : F ≃ T ×_Y Y'` be an equivalence over `T` and `a : h_U ⟶ F` an étale atlas. If
`g : Y' ⟶ Y` is surjective on points, then the composite `r : U ⟶ T` is surjective. -/
private lemma surjective_of_etaleAtlas (hs : Function.Surjective (pointSetMap g))
    (hφ : ∀ S, (φ.app S).toFunctor.IsEquivalence)
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u}
      (Y.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T z) g = ofSheafMap α)
    {U : Scheme.{u}} {a : yoneda.obj U ⟶ F.obj} (ha : Spaces.EtaleAtlas a) {r : U ⟶ T}
    (hr : yoneda.map r = a ≫ α.hom) : Surjective r := ⟨fun t ↦ by
  obtain ⟨L, _, w, hw⟩ := exists_fiber_of_surjective g hs z t
  -- The object `w` is a section `s` of `F`, which lifts to `U` over a nonempty scheme.
  have := hφ (.mk (op (Spec (CommRingCat.of L))))
  let Φ := (φ.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor
  let s : F.obj.obj (op (Spec (CommRingCat.of L))) := (Φ.objPreimage w).down.as
  let ℓ : Spec (CommRingCat.of L) ⟶ T := w.fst.down.as
  have hs' : α.hom.app _ s = ℓ :=
    (fst_app_obj_eq hα s).symm.trans (Pseudofunctor.ofPresheaf.eq_of_hom (X := op _)
      (Φ.objObjPreimageIso w).hom.fst)
  let σ : yoneda.obj (Spec (CommRingCat.of L)) ⟶ F.obj := CategoryTheory.yonedaEquiv.symm s
  have hσ : σ ≫ α.hom = yoneda.map ℓ := CategoryTheory.yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← hs']
    exact congrArg _ (CategoryTheory.yonedaEquiv.apply_symm_apply s))
  have := ha.surjective_snd σ
  obtain ⟨c⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
  obtain ⟨d, rfl⟩ := (ha.relativelyRepresentable.snd σ).surjective c
  have hsq : ha.relativelyRepresentable.fst' σ ≫ r =
      ha.relativelyRepresentable.snd σ ≫ ℓ := yoneda.map_injective (by
    rw [yoneda.map_comp, yoneda.map_comp, hr, ← hσ, ← Category.assoc,
      (ha.relativelyRepresentable.isPullback' σ).w, Category.assoc])
  have hmem : ℓ (ha.relativelyRepresentable.snd σ d) ∈ Set.range ℓ := ⟨_, rfl⟩
  rw [show Set.range ℓ = {t} from hw] at hmem
  exact ⟨ha.relativelyRepresentable.fst' σ d,
    ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun k ↦ k d) hsq)).trans
      ((Scheme.Hom.comp_apply _ _ _).trans hmem)⟩⟩

/-- Let `φ : F ⟶ T ×_Y Y'` be a morphism over `T` and `a : h_U ⟶ F`, with composite `r : U ⟶ T`.
Then the pullbacks of `z` along the morphisms which factor through `r` lift to `Y'`. -/
private lemma essImage_map_comp
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u}
      (Y.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T z) g = ofSheafMap α)
    {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F.obj} {r : U ⟶ T} (hr : yoneda.map r = a ≫ α.hom)
    (m : V ⟶ U) :
    (g.app (.mk (op V))).toFunctor.essImage
      ((Y.toSchPseudofunctor.map (m ≫ r).op.toLoc).toFunctor.obj z) := by
  -- The section `a` of `F` over `U` gives an object of `Y'` over `U` lying over `r^* z`.
  let s : F.obj.obj (op U) := CategoryTheory.yonedaEquiv a
  let w := (φ.app (.mk (op U))).toFunctor.obj ⟨⟨s⟩⟩
  have hw : w.fst.down.as = r := (fst_app_obj_eq hα s).trans (by
    simpa [s, yonedaEquiv_apply] using (congrArg (fun β ↦ β.app (op U) (𝟙 U)) hr).symm)
  let e : (g.app (.mk (op U))).toFunctor.obj w.snd ≅
      (Y.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z :=
    w.iso.symm ≪≫ eqToIso (congrArg (fun k : U ⟶ T ↦
      (Y.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj z) hw)
  exact ⟨(Y'.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj w.snd,
    ⟨g.naturalityObjIso m.op.toLoc w.snd ≪≫
      (Y.toSchPseudofunctor.map m.op.toLoc).toFunctor.mapIso e ≪≫
        (Y.toSchPseudofunctor.compIso r.op m.op (m ≫ r).op rfl z).symm⟩⟩

end Presentation

/-- **Lifting objects along flat surjections.** A morphism `g : Y' ⟶ Y` of stacks in groupoids which
is representable by algebraic spaces, flat and locally of finite presentation, and surjective on
points is fppf-locally essentially surjective. -/
theorem Hom.isLocallyEssSurj_of_flat_of_surjective (g : Hom Y' Y)
    (hg : RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hs : Function.Surjective (pointSetMap g)) :
    g.IsLocallyEssSurj Scheme.fppfTopology where
  exists_covering_lift {T} z := by
    -- Choose an étale atlas `a : h_U ⟶ F` of the algebraic space `F = T ×_Y Y'`.
    obtain ⟨F, φ, α, hF, hφ, hα, hP⟩ := (representableProperty_iff_forall_exists _).1 hg
      (Y.toSchPseudofunctor.yonedaPullbackObj.{u + 1} T z)
    obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    let r : U ⟶ T := yoneda.preimage (a ≫ α.hom)
    have hr : yoneda.map r = a ≫ α.hom := yoneda.map_preimage _
    obtain ⟨_, _⟩ : Flat r ∧ LocallyOfFinitePresentation r :=
      have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsLocalAtSource
          Scheme.etalePrecoverage := .inf _ _
      have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsLocalAtTarget
          Scheme.etalePrecoverage := .inf _ _
      have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).RespectsRight
          @IsOpenImmersion := ⟨fun _ (_ : IsOpenImmersion _) _ ⟨_, _⟩ ↦
        ⟨inferInstance, inferInstance⟩⟩
      hP.prop (b := 𝟙 _) ha.etale (Spaces.EtaleAtlas.of_isIso _).etale (by simp [hr])
    have : Surjective r := surjective_of_etaleAtlas hs hφ hα ha hr
    refine ⟨Sieve.generate (Presieve.singleton r),
      Precoverage.generate_mem_toGrothendieck r.singleton_mem_fppfPrecoverage, ?_⟩
    rintro V _ ⟨_, m, _, ⟨⟩, rfl⟩
    exact essImage_map_comp hα hr m

namespace twoFiberProduct

/-- **Descent of gerbes along flat surjections** (Stacks, Lemma 101.28.5). Let `g : Y' ⟶ Y` be
representable by algebraic spaces, flat and locally of finite presentation, and surjective on
points. Then `f : X ⟶ Y` is a gerbe exactly when its base change `Y' ×_Y X ⟶ Y'` is. -/
theorem isGerbeOver_fst_iff_of_flat (g : Hom Y' Y)
    (hg : RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hs : Function.Surjective (pointSetMap g)) (f : Hom X Y) :
    Hom.IsGerbeOver (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsGerbeOver :=
  have := g.isLocallyEssSurj_of_flat_of_surjective hg hs
  ⟨isGerbeOver_of_fst g f, isGerbeOver_fst g f⟩

/-- **Descent of gerbes along flat surjections** (Stacks, Lemma 101.28.5), stated for the second
projection. Let `g : Y' ⟶ Y` be representable by algebraic spaces, flat and locally of finite
presentation, and surjective on points. Then `f : X ⟶ Y` is a gerbe exactly when its base change
`X ×_Y Y' ⟶ Y'` is. -/
theorem isGerbeOver_snd_iff_of_flat (g : Hom Y' Y)
    (hg : RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hs : Function.Surjective (pointSetMap g)) (f : Hom X Y) :
    Hom.IsGerbeOver (X := twoFiberProduct f g) (Stack.twoFiberProduct.snd.{u + 1, u} f g) ↔
      f.IsGerbeOver :=
  have := g.isLocallyEssSurj_of_flat_of_surjective hg hs
  ⟨isGerbeOver_of_snd f g, isGerbeOver_snd f g⟩

end twoFiberProduct

end TauCeti.AlgebraicGeometry.StackInGroupoids
