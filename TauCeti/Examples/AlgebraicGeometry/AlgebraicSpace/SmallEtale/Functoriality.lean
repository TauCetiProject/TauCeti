/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel.Examples
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.DirectImage
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Examples for base change and composition on small étale sites

* For the fold map `S ⨿ S ⟶ S` of a nonempty scheme `S`, which is finite étale, base change of small
  étale sites is not cocontinuous. Composition with it is, so the two functors are not
  interchangeable.
* For the same fold map, for instance over a field, base change followed by composition does not
  fix the final object.
* Base change and composition along an identity are isomorphic to the identity, so there both are
  cocontinuous.
* The base change along `F ⟶ G` of the final object of the small étale site of `G` does not come
  from a scheme if `F` is not a scheme.
* The affine line over `k` is not an object of the small étale site of `Spec k`, as it is not étale.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces AlgSpace
open SmallEtale

universe u

namespace TauCeti.AlgebraicGeometry.Spaces.SmallEtaleExample

variable (S : Scheme.{u})

/-- The fold map `S ⨿ S ⟶ S`, as a morphism of algebraic spaces. -/
noncomputable abbrev fold : ofScheme.obj (S ⨿ S) ⟶ ofScheme.obj S :=
  ofScheme.map (codiag S)

/-- The fold map is étale. -/
theorem isEtaleSpace_fold : IsEtaleSpace (fold S).hom :=
  IsEtaleSpace.yoneda_map_iff.2 inferInstance

/-- The two inclusions `S ⟶ S ⨿ S`. -/
private noncomputable def incl : Bool → (S ⟶ S ⨿ S)
  | false => coprod.inl
  | true => coprod.inr

private theorem incl_comp_codiag (i : Bool) : incl S i ≫ codiag S = 𝟙 S := by
  cases i <;> simp [incl]

private theorem incl_ne_incl_not (i : Bool) (x y : S) : incl S i x ≠ incl S (!i) y := by
  cases i
  · exact AlgebraicGeometry.inl_ne_inr S S x y
  · exact (AlgebraicGeometry.inl_ne_inr S S y x).symm

private theorem exists_incl_eq (x : ↥(S ⨿ S)) : ∃ i y, incl S i y = x := by
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Set.eq_univ_iff_forall.1
    (AlgebraicGeometry.isCompl_range_inl_inr S S).sup_eq_top x
  · exact ⟨false, y, hy⟩
  · exact ⟨true, y, hy⟩

private instance etale_incl (i : Bool) : Etale (incl S i) := by
  cases i <;> (dsimp only [incl]; infer_instance)

/-- The two copies of `S`, as objects of the small étale site of `S ⨿ S`. -/
private noncomputable def sheet (i : Bool) : SmallEtale (ofScheme.obj (S ⨿ S)) :=
  .mk (ofScheme.map (incl S i)) (IsEtaleSpace.yoneda_map_iff.2 inferInstance)

/-- **Base change along the fold map is not cocontinuous.** The covering of `S ⨿ S` by its two
copies of `S` is not refined by the base change of a covering of `S`: the base change of a nonempty
`W ⟶ S` meets both copies. -/
theorem not_isCocontinuous_baseChange_fold [Nonempty S] :
    ¬ (baseChange (fold S)).IsCocontinuous (smallEtaleTopology (ofScheme.obj S))
      (smallEtaleTopology (ofScheme.obj (S ⨿ S))) := by
  intro hc
  let T := ofScheme.obj (S ⨿ S)
  let one : SmallEtale T := .mk (𝟙 T) (.id T.property.exists_etaleAtlas)
  let j (i : Bool) : sheet S i ⟶ one :=
    MorphismProperty.Over.homMk (ofScheme.map (incl S i)) (Category.comp_id _)
  have hj : Sieve.ofArrows (sheet S) j ∈ smallEtaleTopology T one := by
    rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro p
    obtain ⟨x, rfl⟩ := (pointSet.homeomorphOfScheme (S ⨿ S)).surjective p
    obtain ⟨i, y, rfl⟩ := exists_incl_eq S x
    exact Set.mem_iUnion.2 ⟨i, _, pointSet.map_yoneda_map_homeomorphOfScheme (incl S i) y⟩
  have hS := (baseChange (fold S)).cover_lift (smallEtaleTopology _) _
    (GrothendieckTopology.pullback_stable _ (baseChangeObjIdIso (fold S)).hom hj)
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨W, φ, q, hφ, -⟩ :=
    (mem_smallEtaleTopology_iff _).1 hS (pointSet.homeomorphOfScheme S x)
  obtain ⟨_, h, _, ⟨i⟩, -⟩ := hφ
  -- `h : W ×_S (S ⨿ S) ⟶ S` is a morphism to the copy of `S` with index `i`; we find a point of
  -- `W ×_S (S ⨿ S)` over the other copy.
  obtain ⟨s, hs⟩ := (pointSet.homeomorphOfScheme S).surjective (pointSet.map W.hom.hom q)
  have hs' : pointSet.map W.hom.hom q = pointSet.map (fold S).hom
      (pointSet.homeomorphOfScheme (S ⨿ S) (incl S (!i) s)) := by
    refine hs.symm.trans (Eq.trans ?_
      (pointSet.map_yoneda_map_homeomorphOfScheme (codiag S) _).symm)
    rw [← Scheme.Hom.comp_apply, incl_comp_codiag, Scheme.Hom.id_base]
    rfl
  obtain ⟨r, -, hr⟩ := pointSet.exists_map_eq_map_eq
    ((IsPullback.of_hasPullback W.hom (fold S)).map toPresheaf) hs'
  obtain ⟨t, ht⟩ := (pointSet.homeomorphOfScheme S).surjective (pointSet.map h.left.hom r)
  refine incl_ne_incl_not S i t s ((pointSet.homeomorphOfScheme (S ⨿ S)).injective ?_)
  refine (pointSet.map_yoneda_map_homeomorphOfScheme (incl S i) t).symm.trans ?_
  refine (congrArg _ ht).trans <| (pointSet.map_map _ _ r).trans <| Eq.trans ?_ hr
  exact congr(pointSet.map ($(MorphismProperty.Over.w h)).hom r)

-- Composition with the fold map is cocontinuous, unlike base change along it.
example : (compose (fold S) (isEtaleSpace_fold S)).IsCocontinuous
    (smallEtaleTopology (ofScheme.obj (S ⨿ S))) (smallEtaleTopology (ofScheme.obj S)) :=
  inferInstance

/-- Base change along the fold map of a nonempty scheme `S`, for instance the spectrum of a field,
followed by composition with it, sends the final object `S` to the object `S ⨿ S`, which is not
isomorphic to `S` over `S`. -/
theorem isEmpty_compose_baseChange_fold_iso [Nonempty S] :
    letI one : SmallEtale (ofScheme.obj S) :=
      .mk (𝟙 _) (.id (ofScheme.obj S).property.exists_etaleAtlas)
    IsEmpty ((compose (fold S) (isEtaleSpace_fold S)).obj ((baseChange (fold S)).obj one) ≅
      one) := by
  refine ⟨fun e ↦ ?_⟩
  let e' := (compose (fold S) (isEtaleSpace_fold S)).mapIso (baseChangeObjIdIso (fold S)).symm ≪≫ e
  -- An isomorphism over `S` would be the fold map, which is not a monomorphism.
  let i := (MorphismProperty.Over.forget _ ⊤ _ ⋙ CategoryTheory.Over.forget _).mapIso e'
  have hi : i.hom = fold S := (Category.comp_id _).symm.trans <|
    (MorphismProperty.Over.w e'.hom).trans (Category.id_comp _)
  have : Mono (fold S) := hi ▸ @IsIso.mono_of_iso _ _ _ _ i.hom i.isIso_hom
  have h : (coprod.inl : S ⟶ S ⨿ S) = coprod.inr := ofScheme.map_injective <| by
    rw [← cancel_mono (fold S), ← Functor.map_comp, ← Functor.map_comp]
    simp
  obtain ⟨x⟩ := ‹Nonempty S›
  exact AlgebraicGeometry.inl_ne_inr S S x x (by rw [h])

-- Base change along an identity is cocontinuous.
example (F : AlgSpace.{u}) :
    (baseChange (𝟙 F)).IsCocontinuous (smallEtaleTopology F) (smallEtaleTopology F) :=
  Functor.IsCocontinuous.of_iso (baseChangeId F).symm

-- If `F` is not a scheme, the base change to `F` of the final object of the small étale site of `G`
-- does not come from a scheme.
example {F G : AlgSpace.{u}} (f : F ⟶ G) (hF : ¬ F.obj.IsRepresentable) :
    ¬ (SmallEtaleScheme.toSmallEtale F).essImage
      ((baseChange f).obj (.mk (𝟙 G) (.id G.property.exists_etaleAtlas))) :=
  fun h ↦ hF <| SmallEtaleScheme.essImage_toSmallEtale_iff.1 <|
    Functor.essImage.ofIso (baseChangeObjIdIso f) h

-- The affine line is not étale over `Spec k`, so it is not an object of the small étale site.
example (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ IsEtaleSpace (ofScheme.map (affineLineToSpec k)).hom := fun h ↦
  have : Etale (affineLineToSpec k) := IsEtaleSpace.yoneda_map_iff.1 h
  not_etale_pullback_fst_affineLine k inferInstance

end TauCeti.AlgebraicGeometry.Spaces.SmallEtaleExample
