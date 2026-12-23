/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Pullback of canonical line bundles

A map over the base between smooth schemes of the same relative dimension pulls back top
forms and hence induces a map of canonical line bundles. This map is functorial: along the
identity it is the identity comparison of line-bundle pullback, and along a composite it is
the composite of the maps, up to the composition comparison of line-bundle pullback.

The class of the canonical line bundle in the group of line-bundle classes is the class of the
determinant `det Ω_{X/R}` of the sheaf of relative differentials
(`TauCeti.AlgebraicGeometry.LineBundleClass.mk_canonicalBundle_eq_mk_det`), and along a base
change of the affine base ring the class of the canonical line bundle pulls back to the class of
the canonical line bundle of the base change
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk_canonicalBundle`).

Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Canonical.lean
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R]

variable {X Y Z : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [Z.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (n : ℕ)
  [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]

/-- Pullback of top differential forms, as a morphism between canonical line bundles. -/
def _root_.AlgebraicGeometry.Scheme.Hom.canonicalBundleMap :
    (InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n) ⟶ X.canonicalBundle R n :=
  ObjectProperty.homMk <|
    eqToHom (by rw [InvertibleSheaf.pullback_obj_obj, Scheme.canonicalBundle_obj]) ≫
      differentialFormsPullbackHom R f n ≫ eqToHom (X.canonicalBundle_obj R n).symm

/-- On the underlying modules, the canonical bundle morphism is pullback of differential
forms in top degree. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.canonicalBundleMap_hom :
    (f.canonicalBundleMap R n).hom =
      eqToHom (by rw [InvertibleSheaf.pullback_obj_obj, Scheme.canonicalBundle_obj]) ≫
        differentialFormsPullbackHom R f n ≫ eqToHom (X.canonicalBundle_obj R n).symm :=
  (rfl)

/-- Along the identity, the canonical bundle morphism is the identity comparison of line-bundle
pullback. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.canonicalBundleMap_id :
    Scheme.Hom.canonicalBundleMap R (𝟙 X) n =
      (InvertibleSheaf.pullbackId X).hom.app (X.canonicalBundle R n) := by
  ext1
  rw [Scheme.Hom.canonicalBundleMap_hom, differentialFormsPullbackHom_id,
    InvertibleSheaf.pullbackId_hom_app_hom]
  simp

-- Expose `InvertibleSheaf.pullback_obj_obj` so the comparison has the module pullback endpoints.
attribute [local implicit_reducible] InvertibleSheaf.pullback in
/-- Along a composite, the canonical bundle morphism is the pullback of the morphism for the
second map followed by the morphism for the first, after the composition comparison of
line-bundle pullback. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.canonicalBundleMap_comp (g : Y ⟶ Z)
    [g.IsOver (Spec (.of R))] [SmoothOfRelativeDimension n (Z ↘ Spec (.of R))] :
    (f ≫ g).canonicalBundleMap R n =
      (InvertibleSheaf.pullbackComp f g).inv.app (Z.canonicalBundle R n) ≫
        (InvertibleSheaf.pullback f).map (g.canonicalBundleMap R n) ≫ f.canonicalBundleMap R n := by
  -- Move the transport along `Scheme.canonicalBundle_obj` for `Z` across the comparison.
  have nat := (Scheme.Modules.pullbackComp f g).inv.naturality
    (eqToHom (Z.canonicalBundle_obj R n))
  simp only [Functor.comp_map, eqToHom_map] at nat
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Hom.canonicalBundleMap_hom,
    InvertibleSheaf.pullback_map, InvertibleSheaf.pullbackComp_inv_app_hom,
    differentialFormsPullbackHom_comp, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc]
  rw [← reassoc_of% nat]
  simp only [eqToHom_refl, Category.id_comp]

/-- On a scheme smooth of relative dimension `n` over `Spec R`, the canonical line bundle and the
determinant `det Ω_{X/R}` of the sheaf of relative differentials have the same class. -/
theorem LineBundleClass.mk_canonicalBundle_eq_mk_det :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    LineBundleClass.mk (X.canonicalBundle R n) = LineBundleClass.mk
      (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials R X)) :=
  haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  LineBundleClass.mk_eq_mk_iff.2
    ⟨eqToIso (Scheme.canonicalBundle_obj R X n) ≪≫ differentialFormsIsoDet R X n⟩

variable {R n} in
/-- **The canonical class commutes with base change.** For a cartesian square
`X' = X ×_{Spec R} Spec S` along a ring homomorphism `R → S`, with projection `g : X' ⟶ X`, the
pullback along `g` of the class of the canonical line bundle `Ωⁿ_{X/R}` is the class of the
canonical line bundle `Ωⁿ_{X'/S}`. -/
theorem LineBundleClass.pullback_mk_canonicalBundle {S : Type u} [CommRing S] [Algebra R S]
    {X' : Scheme.{u}} [X'.Over (Spec (.of S))] [SmoothOfRelativeDimension n (X' ↘ Spec (.of S))]
    {g : X' ⟶ X} (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    LineBundleClass.pullback g (LineBundleClass.mk (X.canonicalBundle R n)) =
      LineBundleClass.mk (X'.canonicalBundle S n) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj,
    Scheme.canonicalBundle_obj, Scheme.canonicalBundle_obj]
  exact ⟨differentialFormsBaseChangeIso H n⟩

end TauCeti.AlgebraicGeometry
