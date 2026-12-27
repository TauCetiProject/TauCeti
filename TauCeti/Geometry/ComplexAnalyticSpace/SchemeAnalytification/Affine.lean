/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.OpenImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.RingTheory.FiniteType.ULift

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
* `TauCeti.specQuotientInclusion h`: for `I ≤ J`, the inclusion of the closed subscheme
  `Spec (ℂ[X] ⧸ J)` into `Spec (ℂ[X] ⧸ I)`.

## Main results

* `Ideal.isAnalytificationOn_toSpecQuotient`: polynomial evaluation exhibits the affine analytic
  model of `I` as an analytification of `Spec (ℂ[X] ⧸ I)`.
* `Ideal.range_map_ofRestrict_basicOpen`: the analytification of `D(p)` is the open subset where
  `p` does not vanish.
* `TauCeti.LocallyOfFiniteTypeComplexScheme.exists_isOpenImmersion_specQuotient`: every complex
  scheme locally of finite type is locally of the form `Spec (ℂ[X] ⧸ I)`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Théorème et définition 1.1 and its proof.
-/

public noncomputable section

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

end Ideal

namespace TauCeti

/-! ### Inclusions of closed subschemes, and charts -/

section

variable {n : ℕ} {I J : Ideal (MvPolynomial (Fin n) ℂ)} (h : I ≤ J)

/-- The closed subscheme `Spec (ℂ[X] ⧸ J)` of `Spec (ℂ[X] ⧸ I)`, for polynomial ideals `I ≤ J`, as a
morphism of complex schemes locally of finite type.

The body is exposed so that its underlying morphism of locally ringed spaces is definitionally the
one induced by the quotient map, as the comparison with analytic models requires. -/
@[expose] def specQuotientInclusion : J.specQuotient.{u} ⟶ I.specQuotient.{u} :=
  ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h).ulift)) (by
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      -- `Ideal.Quotient.factor h` fixes the classes of constants by definition.
      ext c
      rfl))

/-- The underlying morphism of schemes of the inclusion of `Spec (ℂ[X] ⧸ J)` is induced by the
quotient map `ℂ[X] ⧸ I → ℂ[X] ⧸ J`. -/
@[simp]
theorem specQuotientInclusion_hom_left : (specQuotientInclusion.{u} h).hom.left =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h).ulift) :=
  (rfl)

/-- The inclusion of `Spec (ℂ[X] ⧸ J)` into `Spec (ℂ[X] ⧸ I)` is a closed immersion. -/
instance isClosedImmersion_specQuotientInclusion :
    IsClosedImmersion (specQuotientInclusion.{u} h).hom.left := by
  rw [specQuotientInclusion_hom_left]
  refine IsClosedImmersion.spec_of_surjective _ ?_
  rintro ⟨x⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.factor_surjective h x
  exact ⟨⟨y⟩, rfl⟩

end

attribute [local instance] ULift.algebra' in
/-- Every point of a complex scheme locally of finite type has an open neighbourhood of the form
`Spec (ℂ[X₀, …, Xₙ₋₁] ⧸ I)`. -/
theorem LocallyOfFiniteTypeComplexScheme.exists_isOpenImmersion_specQuotient
    {Y : LocallyOfFiniteTypeComplexScheme.{u}} (y : Y.obj.left) :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (j : I.specQuotient.{u} ⟶ Y),
      IsOpenImmersion j.hom.left ∧ y ∈ Set.range j.hom.left := by
  obtain ⟨R, g, _, z, φ, hφ, rfl, hfin⟩ := Y.obj.hom.exists_isOpenImmersion_finiteType y
  let : Algebra (ULift.{u} ℂ) R := φ.hom.toAlgebra
  have : Algebra.FiniteType (ULift.{u} ℂ) R := hfin
  obtain ⟨n, I, ⟨e⟩⟩ := Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv.{0, u, u}
    (R := ℂ) R
  let ψ : CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I)) ≅ R :=
    e.toRingEquiv.toCommRingCatIso
  have hψ : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift ≫ ψ.hom = φ := by
    ext c
    -- `φ` is the algebra map of `R`, and the lift of `algebraMap ℂ _` is that of the source of `e`,
    -- both by definition.
    exact e.commutes c
  have hw : (Spec.map ψ.inv ≫ g) ≫ Y.obj.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift) := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp, ← hψ, Category.assoc, ψ.hom_inv_id,
      Category.comp_id]
  refine ⟨n, I, ObjectProperty.homMk (Over.homMk (Spec.map ψ.inv ≫ g) hw),
    inferInstanceAs (IsOpenImmersion (Spec.map ψ.inv ≫ g)), Spec.map ψ.hom z, ?_⟩
  have hz : Spec.map ψ.hom ≫ Spec.map ψ.inv ≫ g = g := by
    rw [← Spec.map_comp_assoc, ψ.inv_hom_id, Spec.map_id, Category.id_comp]
  exact (Scheme.Hom.comp_apply _ _ z).symm.trans (congrArg (fun k : Spec R ⟶ _ ↦ k z) hz)

end TauCeti
