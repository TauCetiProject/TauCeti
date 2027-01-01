/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Fppf-local essential surjectivity and surjectivity on points

Let `g : Y' ⟶ Y` be a morphism of pseudofunctors on schemes, for instance of stacks in groupoids,
which is representable by algebraic spaces, flat and locally of finite presentation, and surjective
on points. Then every object of `Y` over a scheme `T` lifts to `Y'` fppf-locally on `T`: an étale
atlas of the algebraic space `T ×_Y Y'` is a scheme which is flat and locally of finite presentation
over `T`, surjects onto `T`, and carries a lift of the object. The argument is that of Stacks,
Lemma 101.27.13. There `Y'` and `Y` are algebraic stacks and `g` need not be representable; here
`Y'` and `Y` need not be stacks, but `g` is representable by algebraic spaces.

So properties of morphisms which descend along locally essentially surjective base changes descend
along such `g`. For gerbes see `TauCeti.AlgebraicGeometry.Stack.Gerbe.Flat`.

In the other direction, a morphism which is locally essentially surjective for a topology contained
in the fpqc topology, for instance the fppf topology, is surjective on points.

## Main results

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.isLocallyEssSurj_of_flat_of_surjective`: such a
  morphism is fppf-locally essentially surjective.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isLocallyEssSurj`: a smooth atlas is fppf-locally
  essentially surjective.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetMap_surjective_of_isLocallyEssSurj`: a
  morphism which is locally essentially surjective for a topology contained in the fpqc topology is
  surjective on points.

## References

* [Stacks Project, Morphisms of Stacks, Lemma 101.27.13](https://stacks.math.columbia.edu/tag/06QA)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry StackInGroupoids

universe u

variable {Y Y' : SchPseudofunctor.{u}}

/-- Let `z` be an object of `Y` over `T` with classifying morphism `h_T ⟶ Y`, and `t ∈ T`. If
`g : Y' ⟶ Y` is surjective on points, then `T ×_Y Y'` has an object over the spectrum of a field
whose image in `T` is `t`. -/
private lemma exists_fiber_of_surjective (g : Y' ⟶ Y)
    (hs : Function.Surjective (pointSetMap g)) {T : Scheme.{u}}
    (z : Y.obj (.mk (op T))) (t : T) :
    ∃ (L : Type u) (_ : Field L) (ℓ : Spec (CommRingCat.of L) ⟶ T)
      (w : (Stack.twoFiberProduct.{u + 1, u}
        (Y.yonedaPullbackObj.{u + 1} T z) g).obj
          (.mk (op (Spec (CommRingCat.of L))))),
      w.fst.down.as = ℓ ∧ Set.range ℓ = {t} := by
  -- The point of `Y` given by the restriction of `z` to `t` lifts to `Y'`.
  let q : Spec (CommRingCat.of (T.residueField t)) ⟶ T := T.fromSpecResidueField t
  let x : Y.FieldValuedObject :=
    ⟨T.residueField t, (Y.map q.op.toLoc).toFunctor.obj z⟩
  obtain ⟨L, _, j, x', ⟨e⟩⟩ :=
    (toPoint_mem_range_pointSetMap_iff_exists_essImage g x).mp (hs x.toPoint)
  let ℓ : Spec (CommRingCat.of L) ⟶ T := Spec.map (CommRingCat.ofHom j) ≫ q
  -- An object of the 2-fibre product over `Spec L` is by definition one of a categorical pullback.
  refine ⟨L, inferInstance, ℓ, ⟨⟨⟨ℓ⟩⟩, x', ?_⟩, rfl, ?_⟩
  · -- The morphism `h_T ⟶ Y` given by `z` sends `ℓ` to the pullback of `z` along `ℓ`.
    rw [Pseudofunctor.yonedaPullbackObj_app]
    exact eqToIso (Pseudofunctor.yonedaPullbackApp_toFunctor_obj _ _ _ _ _) ≪≫
      Y.compIso q.op (Spec.map (CommRingCat.ofHom j)).op ℓ.op rfl z ≪≫ e.symm
  · have h : ℓ default ∈ Set.range q := ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rw [T.range_fromSpecResidueField] at h
    rw [Set.range_unique, Set.mem_singleton_iff.1 h]

section Presentation

variable {g : Y' ⟶ Y} {T : Scheme.{u}} {z : Y.obj (.mk (op T))}
  {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
  {φ : (ofSheaf F).toSchPseudofunctor ⟶
    Stack.twoFiberProduct.{u + 1, u} (Y.yonedaPullbackObj.{u + 1} T z) g}
  {α : F ⟶ Scheme.fppfTopology.yoneda.obj T}

/-- If `φ : F ⟶ T ×_Y Y'` lies over `α : F ⟶ h_T`, then the value of `φ` at a section `s` of `F`
lies over `α s`. -/
private lemma fst_app_obj_eq
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u}
      (Y.yonedaPullbackObj.{u + 1} T z) g = ofSheafMap α)
    {V : Scheme.{u}} (s : F.obj.obj (op V)) :
    ((φ.app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩).fst.down.as = α.hom.app (op V) s := by
  have h := congrArg (fun β : (ofSheaf F).Hom (ofScheme T) ↦
    ((β.app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩).down.as) hα
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    Stack.twoFiberProduct.fst_app_toFunctor] at h
  -- The left side of `h` is now the value of `(φ.app _).toFunctor ⋙ π₁` at `s`. The fibres of the
  -- 2-fibre product are categorical pullbacks only by definition, so `Functor.comp_obj` and
  -- `π₁_obj` do not rewrite it, and it is identified with the first component by unfolding.
  exact h.trans (congrArg (·.down.as) (ofSheafMap_app_toFunctor_obj α (.mk (op V)) ⟨⟨s⟩⟩))

/-- Let `φ : F ≃ T ×_Y Y'` be an equivalence over `T` and `a : h_U ⟶ F` an étale atlas. If
`g : Y' ⟶ Y` is surjective on points, then the composite `r : U ⟶ T` is surjective. -/
private lemma surjective_of_etaleAtlas (hs : Function.Surjective (pointSetMap g))
    (hφ : ∀ S, (φ.app S).toFunctor.IsEquivalence)
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u}
      (Y.yonedaPullbackObj.{u + 1} T z) g = ofSheafMap α)
    {U : Scheme.{u}} {a : yoneda.obj U ⟶ F.obj} (ha : Spaces.EtaleAtlas a) {r : U ⟶ T}
    (hr : yoneda.map r = a ≫ α.hom) : Surjective r := ⟨fun t ↦ by
  obtain ⟨L, _, ℓ, w, hw, hℓ⟩ := exists_fiber_of_surjective g hs z t
  -- The object `w` is a section `s` of `F`, which lifts to `U` over a nonempty scheme.
  have := hφ (.mk (op (Spec (CommRingCat.of L))))
  let Φ := (φ.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor
  let s : F.obj.obj (op (Spec (CommRingCat.of L))) := (Φ.objPreimage w).down.as
  -- The isomorphism `Φ s ≅ w` gives an equality of first components, as `h_T` has discrete fibres.
  have hs' : α.hom.app _ s = ℓ :=
    ((fst_app_obj_eq hα s).symm.trans (Pseudofunctor.ofPresheaf.eq_of_hom (X := op _)
      (Φ.objObjPreimageIso w).hom.fst)).trans hw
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
  rw [hℓ] at hmem
  exact ⟨ha.relativelyRepresentable.fst' σ d,
    ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun k ↦ k d) hsq)).trans
      ((Scheme.Hom.comp_apply _ _ _).trans hmem)⟩⟩

/-- Let `φ : F ⟶ T ×_Y Y'` be a morphism over `T` and `a : h_U ⟶ F`, with composite `r : U ⟶ T`.
Then the pullback of `z` along `r` lifts to `Y'`. -/
private lemma localImageSieve_of_comp_eq
    (hα : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u}
      (Y.yonedaPullbackObj.{u + 1} T z) g = ofSheafMap α)
    {U : Scheme.{u}} {a : yoneda.obj U ⟶ F.obj} {r : U ⟶ T} (hr : yoneda.map r = a ≫ α.hom) :
    g.localImageSieve z r := by
  -- The section `a` of `F` over `U` gives an object of `Y'` over `U` lying over `r^* z`.
  let s : F.obj.obj (op U) := CategoryTheory.yonedaEquiv a
  let w := (φ.app (.mk (op U))).toFunctor.obj ⟨⟨s⟩⟩
  have hw : w.fst.down.as = r := (fst_app_obj_eq hα s).trans (by
    rw [← yonedaEquiv_comp, ← hr, yonedaEquiv_yoneda_map])
  -- The morphism `h_T ⟶ Y` given by `z` sends `w.fst`, which is `r`, to the pullback of `z` along
  -- `r`. Rewriting with `yonedaPullbackObj_app` fails, as the type of `w` depends on that morphism.
  have hz : ((Y.yonedaPullbackObj.{u + 1} T z).app (.mk (op U))).toFunctor.obj w.fst =
      (Y.map r.op.toLoc).toFunctor.obj z :=
    (congrArg (fun β ↦ β.toFunctor.obj w.fst) (Pseudofunctor.yonedaPullbackObj_app _ _ _ _)).trans
      ((Pseudofunctor.yonedaPullbackApp_toFunctor_obj _ _ _ _ _).trans
        (congrArg (fun k : U ⟶ T ↦ (Y.map k.op.toLoc).toFunctor.obj z) hw))
  exact (g.mem_localImageSieve_iff z r).2 ⟨w.snd, ⟨w.iso.symm ≪≫ eqToIso hz⟩⟩

end Presentation

/-- **Lifting objects along flat surjections** (compare Stacks, Lemma 101.27.13). A morphism
`g : Y' ⟶ Y` of pseudofunctors on schemes which is representable by algebraic spaces, flat and
locally of finite presentation, and surjective on points is fppf-locally essentially surjective. -/
theorem isLocallyEssSurj_of_flat_of_surjective (g : Y' ⟶ Y)
    (hg : RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hs : Function.Surjective (pointSetMap g)) :
    g.IsLocallyEssSurj Scheme.fppfTopology where
  exists_covering_lift {T} z := by
    -- Choose an étale atlas `a : h_U ⟶ F` of the algebraic space `F = T ×_Y Y'`.
    obtain ⟨F, φ, α, hF, hφ, hα, hP⟩ := (representableProperty_iff_forall_exists _).1 hg
      (Y.yonedaPullbackObj.{u + 1} T z)
    obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    let r : U ⟶ T := yoneda.preimage (a ≫ α.hom)
    have hr : yoneda.map r = a ≫ α.hom := yoneda.map_preimage _
    obtain ⟨_, _⟩ : Flat r ∧ LocallyOfFinitePresentation r :=
      have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsLocalAtSource
          Scheme.etalePrecoverage := .inf _ _
      have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsLocalAtTarget
          Scheme.etalePrecoverage := .inf _ _
      have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).RespectsRight
          @IsOpenImmersion := .inf _ _ _
      hP.prop (b := 𝟙 _) ha.etale (Spaces.EtaleAtlas.of_isIso _).etale (by simp [hr])
    have : Surjective r := surjective_of_etaleAtlas hs hφ hα ha hr
    refine ⟨Sieve.generate (Presieve.singleton r),
      Precoverage.generate_mem_toGrothendieck r.singleton_mem_fppfPrecoverage, ?_⟩
    rintro V _ ⟨_, m, _, ⟨⟩, rfl⟩
    exact (g.mem_localImageSieve_iff z _).1
      ((g.localImageSieve z).downward_closed (localImageSieve_of_comp_eq hα hr) m)

/-- A morphism of pseudofunctors on schemes which is locally essentially surjective for a topology
contained in the fpqc topology, for instance the Zariski, étale or fppf topology, is surjective on
points. -/
theorem pointSetMap_surjective_of_isLocallyEssSurj {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (g : Y' ⟶ Y) [g.IsLocallyEssSurj J] :
    Function.Surjective (pointSetMap g) := by
  intro p
  obtain ⟨y, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  obtain ⟨S, hS, h⟩ := Pseudofunctor.StrongTrans.IsLocallyEssSurj.exists_covering_lift
    (η := g) (J := J) y.obj
  -- The covering contains the spectrum of an extension of the field, over which the object lifts.
  obtain ⟨L, _, k, hk⟩ := Scheme.exists_field_of_mem_fpqcTopology (hJ _ hS)
  obtain ⟨x, ⟨a⟩⟩ := h _ hk
  let x' : Y'.FieldValuedObject := ⟨L, x⟩
  refine ⟨x'.toPoint, ?_⟩
  rw [pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff, FieldValuedObject.related_iff]
  exact ⟨L, inferInstance, RingHom.id _, k, ⟨(x'.map g).restrictIdIso ≪≫ a⟩⟩

end TauCeti.AlgebraicGeometry.SchPseudofunctor

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- **Smooth atlases are locally essentially surjective**: every object of a stack `X` with a smooth
atlas `U ⟶ X` comes from a morphism to `U` locally for the fppf topology. -/
theorem SmoothAtlas.isLocallyEssSurj
    {X : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) :
    a.IsLocallyEssSurj Scheme.fppfTopology :=
  SchPseudofunctor.isLocallyEssSurj_of_flat_of_surjective a
    (ha.smooth.of_le (Spaces.EtaleLocal.mono fun _ _ g (_ : Smooth g) ↦
      ⟨inferInstance, inferInstance⟩))
    ((SchPseudofunctor.pointSetMap_surjective_iff ha.surjective.isRepresentableBySpaces).2
      ha.surjective)

end TauCeti.AlgebraicGeometry
