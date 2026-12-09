/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Translation.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation.Basic

/-!
# Base change of the translation relation

The translation action of a closed subscheme of an elliptic curve pulls back to translation
by its inverse image. In particular an effective quotient by translation along a closed subgroup
remains an effective quotient after arbitrary base change.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
  (hg : IsPullback g E'.structureMap E.structureMap f)
  (h₀ : E'.zero ≫ g = f ≫ E.zero) (I : E.carrier.IdealSheafData)

/-- The map from the base-changed translation relation to the original relation, given on
the two factors by the cartesian maps of curves and closed subschemes. -/
noncomputable def subschemeTranslationMap :
    pullback E'.structureMap ((I.comap g).subschemeι ≫ E'.structureMap) ⟶
      pullback E.structureMap (I.subschemeι ≫ E.structureMap) :=
  pullback.map _ _ _ _ g
    (Scheme.IdealSheafData.subschemeMap (I.comap g) I g (I.le_map_comap g)) f
    hg.w.symm (I.isPullback_subschemeMap_comap _ hg).w.symm

/-- On the curve factor, the map of translation relations is the cartesian map of curves. -/
@[reassoc (attr := simp)]
theorem subschemeTranslationMap_fst :
    subschemeTranslationMap hg I ≫ pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) =
      pullback.fst E'.structureMap ((I.comap g).subschemeι ≫ E'.structureMap) ≫ g := by
  simp [subschemeTranslationMap]

/-- On the subscheme factor, the map of translation relations is the cartesian map of closed
subschemes. -/
@[reassoc (attr := simp)]
theorem subschemeTranslationMap_snd :
    subschemeTranslationMap hg I ≫ pullback.snd E.structureMap (I.subschemeι ≫ E.structureMap) =
      pullback.snd E'.structureMap ((I.comap g).subschemeι ≫ E'.structureMap) ≫
        Scheme.IdealSheafData.subschemeMap (I.comap g) I g (I.le_map_comap g) := by
  simp [subschemeTranslationMap]

/-- On the projection leg, the map of translation relations is cartesian. -/
theorem isPullback_subschemeTranslationMap_fst :
    IsPullback (subschemeTranslationMap hg I)
      (pullback.fst E'.structureMap ((I.comap g).subschemeι ≫ E'.structureMap))
      (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap)) g :=
  IsPullback.pullback_map_fst hg.w.symm (I.isPullback_subschemeMap_comap _ hg).flip

include h₀ in
/-- Translation by the inverse image of a closed subscheme commutes with base change along
a cartesian pointed morphism of elliptic curves. -/
@[reassoc]
theorem subschemeTranslation_comp_of_isPullback :
    E'.subschemeTranslation (I.comap g) ≫ g =
      subschemeTranslationMap hg I ≫ E.subschemeTranslation I := by
  rw [subschemeTranslation_eq, Category.assoc, addition_comp_of_isPullback hg h₀,
    subschemeTranslation_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

include h₀ in
/-- The translation leg itself is cartesian under arbitrary base change. -/
theorem isPullback_subschemeTranslationMap_translation :
    IsPullback (subschemeTranslationMap hg I) (E'.subschemeTranslation (I.comap g))
      (E.subschemeTranslation I) g := by
  refine .of_bot ?_ (subschemeTranslation_comp_of_isPullback hg h₀ I).symm hg
  simpa only [subschemeTranslation_structureMap] using
    (isPullback_subschemeTranslationMap_fst hg I).paste_vert hg

section Quotient

variable {Q Q' : Scheme.{u}} {π : E.carrier ⟶ Q} {q : Q ⟶ S} {q' : Q' ⟶ S'} {k : Q' ⟶ Q}
  (hQ : IsPullback k q' q f) (w : π ≫ q = E.structureMap)

/-- The base change of a quotient projection between two chosen cartesian families. -/
noncomputable def quotientProjectionBaseChange : E'.carrier ⟶ Q' :=
  hQ.lift (g ≫ π) E'.structureMap (by rw [Category.assoc, w, hg.w])

@[reassoc (attr := simp)]
theorem quotientProjectionBaseChange_fst : quotientProjectionBaseChange hg hQ w ≫ k = g ≫ π :=
  hQ.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem quotientProjectionBaseChange_snd :
    quotientProjectionBaseChange hg hQ w ≫ q' = E'.structureMap :=
  hQ.lift_snd _ _ _

local notation "π'" => quotientProjectionBaseChange hg hQ w

/-- The arrow from the pulled-back elliptic curve into the pulled-back quotient scheme is
the base change of the original projection. -/
theorem isPullback_quotientProjectionBaseChange :
    IsPullback g π' π k := by
  refine .of_bot ?_ (hQ.lift_fst _ _ _).symm hQ
  simpa only [quotientProjectionBaseChange, IsPullback.lift_snd, w] using hg

/-- The base change of a flat quotient projection is flat. -/
instance flat_quotientProjectionBaseChange [Flat π] : Flat π' :=
  MorphismProperty.of_isPullback (isPullback_quotientProjectionBaseChange hg hQ w) inferInstance

/-- The base change of a surjective quotient projection is surjective. -/
instance surjective_quotientProjectionBaseChange [Surjective π] : Surjective π' :=
  MorphismProperty.of_isPullback (isPullback_quotientProjectionBaseChange hg hQ w) inferInstance

/-- The base change of a quotient projection locally of finite presentation is locally of finite
presentation. -/
instance locallyOfFinitePresentation_quotientProjectionBaseChange
    [LocallyOfFinitePresentation π] : LocallyOfFinitePresentation π' :=
  MorphismProperty.of_isPullback (isPullback_quotientProjectionBaseChange hg hQ w) inferInstance

include h₀ in
/-- If projection and translation are the kernel pair of `π`, then the analogous relation
for the base-changed closed subscheme is the kernel pair of the base change of `π`. -/
theorem isKernelPair_quotientProjectionBaseChange
    (hπ : IsKernelPair π (pullback.fst _ (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I)) :
    IsKernelPair π' (pullback.fst _ ((I.comap g).subschemeι ≫ E'.structureMap))
      (E'.subschemeTranslation (I.comap g)) := by
  have hfst := (isPullback_subschemeTranslationMap_fst hg I).w
  have htranslation := subschemeTranslation_comp_of_isPullback hg h₀ I
  have hcart := isPullback_quotientProjectionBaseChange hg hQ w
  apply IsPullback.of_right (t := hcart)
  · rw [← hfst, ← hcart.w]
    exact (isPullback_subschemeTranslationMap_translation hg h₀ I).paste_horiz hπ
  · apply hQ.hom_ext
    · simp only [quotientProjectionBaseChange, Category.assoc, IsPullback.lift_fst]
      rw [← reassoc_of% hfst, hπ.w, reassoc_of% htranslation]
    · simp [quotientProjectionBaseChange]

include h₀ in
/-- A flat, surjective, locally finitely presented quotient by translation along a closed
subscheme remains its fppf sheaf quotient over every new base. -/
noncomputable def isColimitFppfYonedaSubschemeTranslationBaseChange
    [Flat π] [Surjective π] [LocallyOfFinitePresentation π]
    (hπ : IsKernelPair π (pullback.fst _ (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I)) :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map π')
      (by rw [← Functor.map_comp, (isKernelPair_quotientProjectionBaseChange hg h₀ I hQ w hπ).w,
          Functor.map_comp]) :
      Cofork (Scheme.fppfTopology.yoneda.map
          (pullback.fst E'.structureMap ((I.comap g).subschemeι ≫ E'.structureMap)))
        (Scheme.fppfTopology.yoneda.map (E'.subschemeTranslation (I.comap g)))) :=
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology
    (isKernelPair_quotientProjectionBaseChange hg h₀ I hQ w hπ)
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _))

include h₀ in
/-- The effective quotient of the pulled-back curve by translation along the pulled-back closed
subscheme is uniquely isomorphic to the base change of the original quotient, compatibly with
the projection. -/
theorem existsUnique_quotientIso_baseChange
    [Flat π] [Surjective π] [LocallyOfFinitePresentation π]
    (hπ : IsKernelPair π (pullback.fst _ (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I)) {V : Scheme.{u}} (ψ : E'.carrier ⟶ V) [EffectiveEpi ψ]
    (hψ : IsKernelPair ψ (pullback.fst _ ((I.comap g).subschemeι ≫ E'.structureMap))
      (E'.subschemeTranslation (I.comap g))) :
    ∃! e : V ≅ Q', ψ ≫ e.hom = π' := by
  let h₁ := (EffectiveEpi.getStruct ψ).isColimitCoforkOfIsPullback hψ
  let h₂ := (EffectiveEpi.getStruct π').isColimitCoforkOfIsPullback
    (isKernelPair_quotientProjectionBaseChange hg h₀ I hQ w hπ)
  have he : ψ ≫ (h₁.coconePointUniqueUpToIso h₂).hom = π' :=
    h₁.comp_coconePointUniqueUpToIso_hom h₂ WalkingParallelPair.one
  exact ⟨_, he, fun e he' ↦ Iso.ext ((cancel_epi ψ).mp (he'.trans he.symm))⟩

end Quotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
