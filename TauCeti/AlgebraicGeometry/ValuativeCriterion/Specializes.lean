/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Specializations and spectra of valuation rings

The spectrum of a valuation ring `A` has a generic and a closed point, and the first specializes to
the second. Conversely every specialization `x ⤳ y` in a scheme `X` is the image of this one under
a morphism `Spec A ⟶ X`. If `x` is the image of a morphism `p : Spec K ⟶ X` for a field `K`, then
`A` can be chosen as a valuation subring of `K` and the morphism as an extension of `p`; for the
canonical morphism from the spectrum of the residue field at `x`, this gives a valuation subring of
the residue field.

For a morphism `f : Z ⟶ X`, a morphism `q : Spec K ⟶ Z` and a specialization to `y` of the image of
`q ≫ f`, the extension of `q ≫ f` to `Spec A` is a commutative square as in the valuative criteria,
see `AlgebraicGeometry.ValuativeCommSq`.

## Main results

* `AlgebraicGeometry.Scheme.exists_valuationSubring_comp_eq_of_specializes`: a morphism from the
  spectrum of a field `K` extends to the spectrum of a valuation subring of `K` whose closed point
  maps to a given specialization.
* `AlgebraicGeometry.Scheme.exists_valuationSubring_of_specializes`: a specialization `x ⤳ y` is the
  image of the generic and the closed point of the spectrum of a valuation subring of the residue
  field at `x`.

## References

* The Stacks Project, Tag 01KE. The morphism is constructed as in the proof of Mathlib's
  `AlgebraicGeometry.ValuativeCriterion.Existence.specializingMap`.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

/-- Let `p : Spec K ⟶ X` be a morphism from the spectrum of a field with image `x`, and let `y` be a
specialization of `x`. Then `p` extends to a morphism `Spec A ⟶ X` which maps the closed point to
`y`, for some valuation subring `A` of `K`. -/
theorem exists_valuationSubring_comp_eq_of_specializes {X : Scheme.{u}} {K : Type u} [Field K]
    (p : Spec (.of K) ⟶ X) {y : X} (h : p (closedPoint K) ⤳ y) :
    ∃ (A : ValuationSubring K) (g : Spec (.of A) ⟶ X),
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ g = p ∧ g (closedPoint A) = y := by
  -- `A` dominates the image of the local ring at `y` in `K`
  let φ : X.presheaf.stalk y ⟶ .of K := X.presheaf.stalkSpecializes h ≫ stalkClosedPointTo p
  obtain ⟨A, hA, hloc⟩ := exists_factor_valuationRing φ.hom
  let ψ : X.presheaf.stalk y →+* A := φ.hom.codRestrict A.toSubring hA
  refine ⟨A, Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk y, ?_, ?_⟩
  · -- `ψ` is the corestriction of `φ` to `A`
    have hφ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap A K) = φ := rfl
    rw [← Spec.map_comp_assoc, hφ, Spec.map_comp_assoc, SpecMap_stalkSpecializes_fromSpecStalk,
      Spec_stalkClosedPointTo_fromSpecStalk]
  · exact (Scheme.Hom.comp_apply _ _ _).trans <|
      (congrArg _ (comap_closedPoint ψ)).trans X.fromSpecStalk_closedPoint

/-- Every specialization `x ⤳ y` in a scheme `X` is the image of the specialization from the generic
to the closed point of `Spec A` under a morphism `Spec A ⟶ X`, for some valuation subring `A` of the
residue field of `X` at `x`. The morphism extends the canonical morphism from the spectrum of the
residue field. -/
theorem exists_valuationSubring_of_specializes {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    ∃ (A : ValuationSubring (X.residueField x)) (g : Spec (.of A) ⟶ X),
      Spec.map (CommRingCat.ofHom (algebraMap A (X.residueField x))) ≫ g =
          X.fromSpecResidueField x ∧
        g (⊥ : PrimeSpectrum A) = x ∧ g (closedPoint A) = y := by
  obtain ⟨(A : ValuationSubring (X.residueField x)), g, hg, hy⟩ :=
    exists_valuationSubring_comp_eq_of_specializes (X.fromSpecResidueField x)
      ((specializes_of_eq (fromSpecResidueField_apply _ _)).trans h)
  refine ⟨A, g, hg, ?_, hy⟩
  -- the generic point of `Spec A` is the image of the point of the spectrum of the residue field
  have hbot : Spec.map (CommRingCat.ofHom (algebraMap A (X.residueField x)))
      (⊥ : PrimeSpectrum (X.residueField x)) = (⊥ : PrimeSpectrum A) :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ A.subtype_injective)
  exact (congrArg g hbot.symm).trans <| (Scheme.Hom.comp_apply _ _ _).symm.trans <|
    congr($hg _).trans (fromSpecResidueField_apply _ _)

end AlgebraicGeometry.Scheme
