/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.OpenImmersion
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic

/-!
# The analytification of an affine complex scheme

For an ideal `I` of `ℂ[X₀, …, Xₙ₋₁]`, the analytification of `Spec (ℂ[X] ⧸ I)` is the affine
analytic model of `I`, the closed analytic subspace of `ℂⁿ` cut out by `I`
(`Ideal.specQuotientAnalytificationIso`). Here `I` is not replaced by its radical. The isomorphism
turns the comparison `φ` into polynomial evaluation, `Ideal.toSpecQuotient`. Under it, the
analytification of the principal open subscheme `D(p)` is the open subset where the polynomial `p`
does not vanish (`Ideal.range_map_ofRestrict_basicOpen`).

## Main definitions

* `Ideal.specQuotient I`: the scheme `Spec (ℂ[X] ⧸ I)`, lifted to universe `u`, as a complex scheme
  locally of finite type.
* `Ideal.specQuotientAnalytificationIso I`: the isomorphism of its analytification with the affine
  analytic model of `I`.
* `Ideal.specQuotientAnalytificationHomeomorph I`: the homeomorphism of its underlying space with
  the set of common zeros of `I` in `ℂⁿ`.

## Main results

* `Ideal.isAnalytificationOn_toSpecQuotient`: polynomial evaluation exhibits the affine analytic
  model of `I` as an analytification of `Spec (ℂ[X] ⧸ I)`.
* `Ideal.range_map_ofRestrict_basicOpen`: the analytification of `D(p)` is the open subset where
  `p` does not vanish.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Théorème et définition 1.1 and its proof.
-/

public noncomputable section

open Opposite
open scoped Manifold

universe u

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.ComplexAnalyticSpace
open TauCeti.complexSchemeAnalytification (comparison isAnalytificationOn_comparison
  range_map_ofRestrict_base)

namespace Ideal

variable {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))

/-- The scheme `Spec (ℂ[X₀, …, Xₙ₋₁] ⧸ I)`, lifted to universe `u`, as a complex scheme locally of
finite type.

The body is exposed so that its underlying locally ringed space over `ℂ` is definitionally the
target of `Ideal.toSpecQuotient`, as the statements about the comparison require. -/
@[expose] def specQuotient : LocallyOfFiniteTypeComplexScheme.{u} :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift)),
    LocallyOfFiniteType.SpecMap_ulift_algebraMap⟩

/-- Polynomial evaluation exhibits the affine analytic model of `I` as the analytification of
`Spec (ℂ[X] ⧸ I)`. -/
theorem isAnalytificationOn_toSpecQuotient : IsAnalytificationOn (toSpecQuotient.{u} I) ⊤ := by
  rw [← toComplexAnalyticSpaceRepresentableBy_homEquiv_id]
  exact isAnalytificationOn_top_of_representableBy _

/-- **The analytification of `Spec (ℂ[X] ⧸ I)`** is the affine analytic model of `I`, the closed
analytic subspace of `ℂⁿ` cut out by `I`. -/
def specQuotientAnalytificationIso :
    complexSchemeAnalytification.obj (specQuotient.{u} I) ≅ toComplexAnalyticSpace.{u} I :=
  IsAnalytificationOn.uniqueUpToIso
    (S := LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.obj (specQuotient I))
    isAnalytificationOn_comparison (isAnalytificationOn_toSpecQuotient I)

/-- The isomorphism with the affine analytic model turns the comparison into polynomial
evaluation. -/
@[reassoc (attr := simp)]
theorem specQuotientAnalytificationIso_hom_comp_toSpecQuotient :
    (specQuotientAnalytificationIso.{u} I).hom.hom ≫ toSpecQuotient I =
      comparison (specQuotient I) :=
  IsAnalytificationOn.uniqueUpToIso_hom_comp _ _

/-- The inverse of the isomorphism with the affine analytic model turns polynomial evaluation into
the comparison. -/
@[reassoc (attr := simp)]
theorem specQuotientAnalytificationIso_inv_comp_comparison :
    (specQuotientAnalytificationIso.{u} I).inv.hom ≫ comparison (specQuotient I) =
      toSpecQuotient I :=
  IsAnalytificationOn.uniqueUpToIso_inv_comp _ _

/-- **The points of the analytification of `Spec (ℂ[X] ⧸ I)`** are the common zeros of `I` in `ℂⁿ`,
lifted to universe `u`, with the topology of `ℂⁿ`. -/
def specQuotientAnalytificationHomeomorph :
    (complexSchemeAnalytification.obj (specQuotient.{u} I)).obj.left ≃ₜ
      ULift.{u} (closedAnalyticSubspace.zeroLocus (toHolomorphic I)) :=
  (TopCat.homeoOfIso ((IsComplexAnalyticSpace.ι ⋙ Over.forget _ ⋙
    LocallyRingedSpace.forgetToTop).mapIso (specQuotientAnalytificationIso I))).trans
      (toComplexAnalyticSpaceHomeomorph I)

/-- The homeomorphism onto the common zeros of `I` is the isomorphism with the affine analytic
model, followed by the homeomorphism of that model. -/
theorem specQuotientAnalytificationHomeomorph_apply
    (x : (complexSchemeAnalytification.obj (specQuotient.{u} I)).obj.left) :
    specQuotientAnalytificationHomeomorph I x = toComplexAnalyticSpaceHomeomorph I
      ((specQuotientAnalytificationIso I).hom.hom.left.base x) :=
  (rfl)

/-- The comparison sends a point `x` into the principal open subset `D(p)` exactly when `p` does not
vanish at the coordinates of `x`. -/
theorem comparison_mem_basicOpen_iff
    (x : (complexSchemeAnalytification.obj (specQuotient.{u} I)).obj.left)
    (p : MvPolynomial (Fin n) ℂ) :
    (comparison (specQuotient I)).left.base x ∈
        PrimeSpectrum.basicOpen (ULift.up.{u} (Ideal.Quotient.mk I p)) ↔
      MvPolynomial.eval (specQuotientAnalytificationHomeomorph I x).down.val.val p ≠ 0 := by
  have h : (specQuotientAnalytificationIso I).hom.hom.left ≫ (toSpecQuotient I).left =
      (comparison (specQuotient I)).left :=
    congrArg (·.left) (specQuotientAnalytificationIso_hom_comp_toSpecQuotient I)
  rw [specQuotientAnalytificationHomeomorph_apply]
  refine (LocallyRingedSpace.base_mem_iff_of_comp_eq h (W := (PrimeSpectrum.basicOpen
    (ULift.up (Ideal.Quotient.mk I p)) : Set (PrimeSpectrum (ULift.{u} _))))).symm.trans ?_
  exact Set.ext_iff.mp (preimage_toSpecQuotient_base_basicOpen I p)
    ((specQuotientAnalytificationIso I).hom.hom.left.base x)

/-- The affine closed inclusion commutes with polynomial evaluation and the quotient map
of coordinate rings. -/
theorem affineClosedInclusion_hom_left_comp_toSpecQuotient {J : Ideal (MvPolynomial (Fin n) ℂ)}
    (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left ≫ (toSpecQuotient.{u} I).left =
      (toSpecQuotient.{u} J).left ≫ Spec.locallyRingedSpaceMap
        (CommRingCat.ofHom (Ideal.Quotient.factor h).ulift) := by
  let h' := toHolomorphic_mono h
  let g := closedAnalyticSubspace.map contMDiff_id (closedAnalyticSubspace.map_precompTop_id_le h')
  have hg : CommRingCat.ofHom (polynomialQuotientToSections I) ≫
      LocallyRingedSpace.Γ.map g.op =
      CommRingCat.ofHom (Ideal.Quotient.factor h) ≫
        CommRingCat.ofHom (polynomialQuotientToSections J) := by
    exact ComplexAnalyticSpace.polynomialQuotientToSections_comp_Γ_map_map
      contMDiff_id _ (RingHom.id _) (fun q => by simp) _ (fun q => rfl)
  rw [affineClosedInclusion_hom_left, closedAnalyticSubspace.inclusion_left]
  simp only [toComplexAnalyticSpaceLeftIso_hom, toComplexAnalyticSpaceLeftIso_inv]
  exact ComplexAnalyticSpace.uliftMap_comp_toSpecQuotient g (Ideal.Quotient.factor h) hg

/-- **The analytification of a principal open subscheme.** The image of the analytification of the
inclusion of `D(p)` into `Spec (ℂ[X] ⧸ I)` is the set of points at which the polynomial `p` does not
vanish. This analytification is an open immersion by
`TauCeti.complexSchemeAnalytification.isOpenImmersion_map`. -/
theorem range_map_ofRestrict_basicOpen (p : MvPolynomial (Fin n) ℂ) :
    Set.range (complexSchemeAnalytification.map ((specQuotient.{u} I).ofRestrict
      (PrimeSpectrum.basicOpen (ULift.up (Ideal.Quotient.mk I p)) :
        (specQuotient.{u} I).obj.left.Opens))).hom.left.base =
      {x | MvPolynomial.eval (specQuotientAnalytificationHomeomorph I x).down.val.val p ≠ 0} :=
  (range_map_ofRestrict_base _).trans (Set.ext fun x ↦ comparison_mem_basicOpen_iff I x p)

section ClosedQuotient

open TauCeti.complexSchemeAnalytification

variable {I J : Ideal (MvPolynomial (Fin n) ℂ)} (h : I ≤ J)

variable (f : specQuotient.{u} J ⟶ specQuotient.{u} I)
  (hf : f.hom.left = Spec.map (CommRingCat.ofHom (Quotient.factor h).ulift))

include h hf

/-- The identification with the affine analytic model commutes with a quotient of polynomial
algebras. -/
theorem specQuotientAnalytificationIso_inv_comp_map :
    (specQuotientAnalytificationIso.{u} J).inv ≫ complexSchemeAnalytification.map f =
      affineClosedInclusion h ≫ (specQuotientAnalytificationIso I).inv := by
  apply complexSchemeAnalytification.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    complexSchemeAnalytification.map_comp_comparison,
    specQuotientAnalytificationIso_inv_comp_comparison]
  simp only [← Category.assoc, specQuotientAnalytificationIso_inv_comp_comparison]
  apply Over.OverMorphism.ext
  change (toSpecQuotient J).left ≫
    (LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.map f).left =
      (affineClosedInclusion h).hom.left ≫ (toSpecQuotient I).left
  rw [LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left, hf]
  exact (affineClosedInclusion_hom_left_comp_toSpecQuotient I h).symm

/-- The analytification of a quotient of polynomial algebras is surjective on stalks. -/
theorem surjective_stalkMap_analytification_of_quotient
    (x : (complexSchemeAnalytification.obj (specQuotient.{u} J)).obj.left) :
    Function.Surjective (((complexSchemeAnalytification.map f).hom.left.stalkMap x).hom) := by
  have he : complexSchemeAnalytification.map f =
      (specQuotientAnalytificationIso J).hom ≫ affineClosedInclusion h ≫
        (specQuotientAnalytificationIso I).inv := by
    rw [← specQuotientAnalytificationIso_inv_comp_map h f hf]
    simp
  have he' := congrArg (fun k : complexSchemeAnalytification.obj (specQuotient J) ⟶
      complexSchemeAnalytification.obj (specQuotient I) => k.hom.left) he
  simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left] at he'
  rw [he', LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp]
  let z := (specQuotientAnalytificationIso.{u} J).hom.hom.left.base x
  have h₁ : Function.Surjective
      (((specQuotientAnalytificationIso.{u} J).hom.hom.left.stalkMap x).hom) :=
    (ConcreteCategory.bijective_of_isIso
      ((specQuotientAnalytificationIso.{u} J).hom.hom.left.stalkMap x)).2
  have h₂ : Function.Surjective (((affineClosedInclusion.{u} h).hom.left.stalkMap z).hom) :=
    affineClosedInclusion_stalkMap_surjective h z
  have h₃ : Function.Surjective (((specQuotientAnalytificationIso.{u} I).inv.hom.left.stalkMap
      ((affineClosedInclusion h).hom.left.base z)).hom) :=
    (ConcreteCategory.bijective_of_isIso
      ((specQuotientAnalytificationIso.{u} I).inv.hom.left.stalkMap _)).2
  exact h₁.comp (h₂.comp h₃)

omit h hf

end ClosedQuotient

end Ideal
