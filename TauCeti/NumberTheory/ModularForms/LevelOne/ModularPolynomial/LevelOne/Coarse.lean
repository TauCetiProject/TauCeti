/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Legendre.Coarse
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOne.Points

/-!
# Universal property of the normalized level-one modular equation

Over an integrally closed domain with 2 invertible and 6 nonzero, the normalization of
Φ₁ = 0 has the universal property of the coarse j-line. This includes the rational case
of Katz–Mazur 8.2.1.
The geometric point conditions are `exists_toLevelOneModularPolynomialNormalization_eq` and
`toLevelOneModularPolynomialNormalization_eq_iff_exists_iso`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §§8.1.3–8.2.1.
* J. Igusa, *Fiber systems of Jacobian varieties III*, §2.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

universe u

variable {K : Type u} [CommRing K] [IsDomain K] [IsIntegrallyClosed K]

local notation "B" => Spec (CommRingCat.of K)
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 K)
  (genericPoint (modularPolynomialPlane 1 K))

/-- The normalized level-one map is natural in the elliptic curve. -/
@[reassoc]
theorem toLevelOneModularPolynomialNormalization_naturality {X Y : EllObj B} (f : X ⟶ Y) :
    f.base ≫ toLevelOneModularPolynomialNormalization Y.curve Y.structureMap =
      toLevelOneModularPolynomialNormalization X.curve X.structureMap := by
  rw [comp_toLevelOneModularPolynomialNormalization Y.structureMap f.isPullback,
    f.base_structureMap]

variable [Invertible (2 : K)]

/-- Every scheme-valued natural invariant factors uniquely through the level-one family maps. -/
theorem existsUnique_toLevelOneModularPolynomialNormalization_desc {T : Scheme.{u}}
    (h6 : (6 : K) ≠ 0) (t : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : (η).normalization ⟶ T, ∀ X : EllObj B,
      toLevelOneModularPolynomialNormalization X.curve X.structureMap ≫ k = t X := by
  obtain ⟨k, hk, hu⟩ := EllObj.existsUnique_toJLine_desc K t ht
    (mem_nonZeroDivisors_iff_ne_zero.mpr h6)
  refine ⟨(jLineNormalizationIso K).inv ≫ k, fun X ↦ ?_, fun l hl ↦ ?_⟩
  · rw [toLevelOneModularPolynomialNormalization_comp_inv_assoc, hk]
  · apply (cancel_epi (jLineNormalizationIso K).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply hu
    intro X
    rw [← toLevelOneModularPolynomialNormalization_comp_inv, Category.assoc, Iso.inv_hom_id_assoc]
    exact hl X

end TauCeti.ModularForm
