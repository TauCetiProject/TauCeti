/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.InvariantExt
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LegendreComparison

/-!
# The normalized level-one modular equation is the rational coarse moduli scheme

Every natural map from elliptic curves over rational schemes to an arbitrary scheme factors
uniquely through the normalization of the level-one modular equation.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

local notation "Qpt" => Spec (CommRingCat.of ℚ)
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 ℚ)
  (genericPoint (modularPolynomialPlane 1 ℚ))

/-- The normalized level-one modular equation is the coarse moduli scheme of rational elliptic
curves: every natural invariant of elliptic curves over rational schemes, with values in any
scheme, factors uniquely through the classifying maps of the families. -/
theorem existsUnique_toLevelOneModularPolynomialNormalization_desc {T : Scheme.{0}}
    (t : ∀ X : EllObj Qpt, X.base ⟶ T)
    (ht : ∀ {W X : EllObj Qpt} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : (η).normalization ⟶ T, ∀ X : EllObj Qpt,
      toLevelOneModularPolynomialNormalization X.curve X.structureMap ≫ k = t X := by
  obtain ⟨k, hk⟩ := exists_levelOneNormalization_invariant_geometricPoints t ht
  let n (X : EllObj Qpt) := toLevelOneModularPolynomialNormalization X.curve X.structureMap
  have hn {W X : EllObj Qpt} (f : W ⟶ X) : f.base ≫ n X = n W := by
    simpa only [n, f.base_structureMap] using
      comp_toLevelOneModularPolynomialNormalization X.structureMap f.isPullback f.zero_total
  have h (X : EllObj Qpt) : n X ≫ k = t X :=
    EllObj.invariant_ext_of_isAlgClosed (fun X ↦ n X ≫ k) t
      (fun {W X} f ↦ by rw [← Category.assoc, hn f]) ht hk X
  refine ⟨k, h, fun l hl ↦ ?_⟩
  apply (cancel_epi legendreParameterNormalizationIso.hom).mp
  apply (EllObj.existsUnique_invariant_rationalLegendre_desc t ht).unique
  · rw [← Category.assoc, comp_legendreParameterNormalizationIso_hom]
    exact hl EllObj.rationalLegendre
  · rw [← Category.assoc, comp_legendreParameterNormalizationIso_hom]
    exact h EllObj.rationalLegendre

end TauCeti.ModularForm
