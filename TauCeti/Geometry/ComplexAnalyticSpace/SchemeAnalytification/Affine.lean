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
* `AlgHom.specQuotientAnalytificationIso_inv_comp_map`: the analytic model identification is
  natural for maps of polynomial quotient algebras.
* `TauCeti.analytification_stalkMap_surjective_of_surjective`: quotient maps induce surjective
  maps on analytic stalks.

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

section PolynomialMorphism

open TauCeti.complexSchemeAnalytification

variable {m n : ℕ} {I : Ideal (MvPolynomial (Fin m) ℂ)}
  {J : Ideal (MvPolynomial (Fin n) ℂ)}
  (φ : (MvPolynomial (Fin m) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ J))
  (f : specQuotient.{u} J ⟶ specQuotient.{u} I)
  (hf : f.hom.left = Spec.map (CommRingCat.ofHom φ.toRingHom.ulift))

include hf in
/-- The identification with the affine analytic model commutes with morphisms of polynomial
quotient algebras. -/
theorem _root_.AlgHom.specQuotientAnalytificationIso_inv_comp_map :
    (specQuotientAnalytificationIso.{u} J).inv ≫ complexSchemeAnalytification.map f =
      φ.toComplexAnalyticSpaceMap ≫ (specQuotientAnalytificationIso I).inv := by
  apply complexSchemeAnalytification.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    complexSchemeAnalytification.map_comp_comparison,
    specQuotientAnalytificationIso_inv_comp_comparison]
  simp only [← Category.assoc, specQuotientAnalytificationIso_inv_comp_comparison]
  apply Over.OverMorphism.ext
  -- The inverse comparison on each model is its polynomial evaluation map.
  change (toSpecQuotient J).left ≫
    (LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.map f).left =
      (φ.toComplexAnalyticSpaceMap).hom.left ≫ (toSpecQuotient I).left
  rw [LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left, hf,
    Spec.map_toLRSHom]
  exact (φ.toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient).symm

end PolynomialMorphism

end Ideal

namespace TauCeti

section ClosedQuotient

open Ideal complexSchemeAnalytification

variable {m n : ℕ} {I : Ideal (MvPolynomial (Fin m) ℂ)}
  {J : Ideal (MvPolynomial (Fin n) ℂ)}
  (φ : (MvPolynomial (Fin m) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ J))
  (f : specQuotient.{u} J ⟶ specQuotient.{u} I)
  (hf : f.hom.left = Spec.map (CommRingCat.ofHom φ.toRingHom.ulift))

/-- A surjection from a quotient factors through an enlarged ideal and an algebra equivalence. -/
theorem exists_factor_quotientAlgEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] {L : Ideal A} (g : A ⧸ L →ₐ[ℂ] B)
    (hg : Function.Surjective g) :
    ∃ (K : Ideal A) (h : L ≤ K) (e : (A ⧸ K) ≃ₐ[ℂ] B),
      g = e.toAlgHom.comp (Ideal.Quotient.factorₐ ℂ h) := by
  let ψ := g.comp (Ideal.Quotient.mkₐ ℂ L)
  have hψ : Function.Surjective ψ := hg.comp (Ideal.Quotient.mk_surjective (I := L))
  have h : L ≤ RingHom.ker ψ.toRingHom := by
    intro p hp
    change g (Ideal.Quotient.mk L p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  let e := Ideal.quotientKerAlgEquivOfSurjective hψ
  refine ⟨RingHom.ker ψ.toRingHom, h, e, AlgHom.ext fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hψ p).symm

/-- The map of analytic models of a surjective polynomial quotient homomorphism is a
closed inclusion after an isomorphism of the source. -/
theorem toComplexAnalyticSpaceMap_eq_iso_comp_inclusion (hφ : Function.Surjective φ) :
    ∃ (K : Ideal (MvPolynomial (Fin m) ℂ)) (h : I ≤ K)
      (e : J.toComplexAnalyticSpace.{u} ≅ K.toComplexAnalyticSpace.{u}),
      φ.toComplexAnalyticSpaceMap.{u} = e.hom ≫ affineClosedInclusion h := by
  obtain ⟨K, h, e, he⟩ := exists_factor_quotientAlgEquiv φ hφ
  have hmap : affineClosedInclusion.{u} h =
      (Ideal.Quotient.factorₐ ℂ h).toComplexAnalyticSpaceMap := by
    apply (Ideal.Quotient.factorₐ ℂ h).eq_toComplexAnalyticSpaceMap
    rw [show (Ideal.Quotient.factorₐ ℂ h).toRingHom = Ideal.Quotient.factor h from
      Ideal.Quotient.coe_factorₐ ℂ h]
    exact affineClosedInclusion_hom_left_comp_toSpecQuotient h
  refine ⟨K, h, e.toComplexAnalyticSpaceIso, ?_⟩
  rw [he, AlgHom.toComplexAnalyticSpaceMap_comp, ← hmap,
    ← AlgEquiv.toComplexAnalyticSpaceIso_hom]

/-- A surjection of polynomial quotient algebras factors through the closed inclusion
defined by the kernel of the lifted map, up to an isomorphism of analytic models. -/
theorem toComplexAnalyticSpaceMap_stalkMap_surjective (hφ : Function.Surjective φ)
    (z : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Function.Surjective ((φ.toComplexAnalyticSpaceMap.hom.left.stalkMap z).hom) := by
  obtain ⟨K, h, e, heq⟩ := toComplexAnalyticSpaceMap_eq_iso_comp_inclusion φ hφ
  rw [heq, ObjectProperty.FullSubcategory.comp_hom, Over.comp_left,
    LocallyRingedSpace.stalkMap_comp]
  let w := e.hom.hom.left.base z
  have h₂ : Function.Surjective ((e.hom.hom.left.stalkMap z).hom) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.hom.left.stalkMap z)).2
  have h₃ : Function.Surjective (((affineClosedInclusion.{u} h).hom.left.stalkMap w).hom) :=
    affineClosedInclusion_stalkMap_surjective h w
  exact h₂.comp h₃

include hf in
/-- A surjective map of polynomial quotient algebras induces surjections on the analytic stalks
of the corresponding scheme morphism, even when the presentations differ. -/
theorem analytification_stalkMap_surjective_of_surjective (hφ : Function.Surjective φ)
    (x : (complexSchemeAnalytification.obj (specQuotient.{u} J)).obj.left) :
    Function.Surjective (((complexSchemeAnalytification.map f).hom.left.stalkMap x).hom) := by
  have heq : complexSchemeAnalytification.map f =
      (specQuotientAnalytificationIso J).hom ≫ φ.toComplexAnalyticSpaceMap ≫
        (specQuotientAnalytificationIso I).inv := by
    rw [← φ.specQuotientAnalytificationIso_inv_comp_map f hf]
    simp
  have heq' := congrArg (fun k : complexSchemeAnalytification.obj (specQuotient J) ⟶
      complexSchemeAnalytification.obj (specQuotient I) => k.hom.left) heq
  simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left] at heq'
  rw [heq', LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp]
  let z := (specQuotientAnalytificationIso.{u} J).hom.hom.left.base x
  have h₁ : Function.Surjective
      (((specQuotientAnalytificationIso.{u} J).hom.hom.left.stalkMap x).hom) :=
    (ConcreteCategory.bijective_of_isIso
      ((specQuotientAnalytificationIso.{u} J).hom.hom.left.stalkMap x)).2
  have h₂ := toComplexAnalyticSpaceMap_stalkMap_surjective φ hφ z
  have h₄ : Function.Surjective (((specQuotientAnalytificationIso.{u} I).inv.hom.left.stalkMap
      (φ.toComplexAnalyticSpaceMap.hom.left.base z)).hom) :=
    (ConcreteCategory.bijective_of_isIso
      ((specQuotientAnalytificationIso.{u} I).inv.hom.left.stalkMap _)).2
  exact h₁.comp (h₂.comp h₄)

end ClosedQuotient

end TauCeti
