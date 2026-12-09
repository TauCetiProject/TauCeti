/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Translation.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# Base change of the translation relation

The translation action of a closed subscheme of an elliptic curve pulls back to translation
by its inverse image (`isPullback_subschemeTranslationMap_translation`). Hence if translation is
the kernel pair of a morphism `π`, translation along the inverse image is the kernel pair of the
base change of `π` (`isKernelPair_subschemeTranslation_comap`). An fppf quotient by translation
thus remains the fppf sheaf quotient after arbitrary base change
(`isColimitFppfYonedaSubschemeTranslationBaseChange`), and when the base-changed projection is an
effective epimorphism it is the unique effective quotient of the pulled-back curve
(`existsUnique_quotientIso_baseChange`).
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

/-! ### Base change of a quotient by translation

Let `π : E ⟶ Q` be a morphism whose kernel pair is the translation relation, `hQ` a cartesian
square exhibiting `Q'` as the base change of `Q` along `f`, and `π' : E' ⟶ Q'` the base change of
`π`, which is characterized by its two projections `h₁` and `h₂`: composed with `k` it is
`g ≫ π`, and composed with `q'` it is the structure morphism of `E'`. Mathlib's `IsPullback.lift`
constructs such a `π'` from `hQ`, and `IsPullback.of_bot_of_comp_eq` gives its cartesian square
over `π`. -/

variable {Q Q' : Scheme.{u}} {π : E.carrier ⟶ Q} {q : Q ⟶ S} {q' : Q' ⟶ S'} {k : Q' ⟶ Q}
  (hQ : IsPullback k q' q f) (w : π ≫ q = E.structureMap) {π' : E'.carrier ⟶ Q'}
  (h₁ : π' ≫ k = g ≫ π) (h₂ : π' ≫ q' = E'.structureMap)

include hg h₀ hQ w h₁ h₂ in
/-- If projection and translation are the kernel pair of `π`, then the analogous relation
for the base-changed closed subscheme is the kernel pair of the base change `π'` of `π`. -/
theorem isKernelPair_subschemeTranslation_comap
    (hπ : IsKernelPair π (pullback.fst _ (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I)) :
    IsKernelPair π' (pullback.fst _ ((I.comap g).subschemeι ≫ E'.structureMap))
      (E'.subschemeTranslation (I.comap g)) := by
  have hfst := (isPullback_subschemeTranslationMap_fst hg I).w
  have htranslation := subschemeTranslation_comp_of_isPullback hg h₀ I
  have hcart : IsPullback g π' π k := .of_bot_of_comp_eq hg hQ w h₁ h₂
  apply IsPullback.of_right (t := hcart)
  · rw [← hfst, ← hcart.w]
    exact (isPullback_subschemeTranslationMap_translation hg h₀ I).paste_horiz hπ
  · apply hQ.hom_ext
    · simp only [Category.assoc, h₁]
      rw [← reassoc_of% hfst, hπ.w, reassoc_of% htranslation]
    · simp only [Category.assoc, h₂, subschemeTranslation_structureMap]

include hg h₀ hQ w h₁ h₂ in
/-- A flat, surjective, locally finitely presented quotient by translation along a closed
subscheme remains its fppf sheaf quotient over every new base. The three properties pass to `π'`
through its cartesian square over `π`. -/
noncomputable def isColimitFppfYonedaSubschemeTranslationBaseChange
    [Flat π] [Surjective π] [LocallyOfFinitePresentation π]
    (hπ : IsKernelPair π (pullback.fst _ (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I)) :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map π')
      (by rw [← Functor.map_comp,
          (isKernelPair_subschemeTranslation_comap hg h₀ I hQ w h₁ h₂ hπ).w, Functor.map_comp]) :
      Cofork (Scheme.fppfTopology.yoneda.map
          (pullback.fst E'.structureMap ((I.comap g).subschemeι ≫ E'.structureMap)))
        (Scheme.fppfTopology.yoneda.map (E'.subschemeTranslation (I.comap g)))) :=
  have hcart : IsPullback g π' π k := .of_bot_of_comp_eq hg hQ w h₁ h₂
  have : Flat π' := MorphismProperty.of_isPullback hcart inferInstance
  have : Surjective π' := MorphismProperty.of_isPullback hcart inferInstance
  have : LocallyOfFinitePresentation π' := MorphismProperty.of_isPullback hcart inferInstance
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology
    (isKernelPair_subschemeTranslation_comap hg h₀ I hQ w h₁ h₂ hπ)
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _))

include hg h₀ hQ w h₁ h₂ in
/-- If the base change `π'` of a quotient by translation along a closed subscheme is an
effective epimorphism, then every effective quotient of the pulled-back curve by translation
along the pulled-back closed subscheme is uniquely isomorphic to the target of `π'`, compatibly
with the projections. -/
theorem existsUnique_quotientIso_baseChange [EffectiveEpi π']
    (hπ : IsKernelPair π (pullback.fst _ (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I)) {V : Scheme.{u}} (ψ : E'.carrier ⟶ V) [EffectiveEpi ψ]
    (hψ : IsKernelPair ψ (pullback.fst _ ((I.comap g).subschemeι ≫ E'.structureMap))
      (E'.subschemeTranslation (I.comap g))) :
    ∃! e : V ≅ Q', ψ ≫ e.hom = π' := by
  let c := (EffectiveEpi.getStruct ψ).isColimitCoforkOfIsPullback hψ
  let c' := (EffectiveEpi.getStruct π').isColimitCoforkOfIsPullback
    (isKernelPair_subschemeTranslation_comap hg h₀ I hQ w h₁ h₂ hπ)
  have he : ψ ≫ (c.coconePointUniqueUpToIso c').hom = π' :=
    c.comp_coconePointUniqueUpToIso_hom c' WalkingParallelPair.one
  exact ⟨_, he, fun e he' ↦ Iso.ext ((cancel_epi ψ).mp (he'.trans he.symm))⟩

end Quotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
