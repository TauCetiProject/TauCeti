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

In characteristic different from two and three, the normalization of Φ₁ = 0 has the
universal property of the coarse j-line. This includes the rational case of the target in
ModularCurves §6.5. The geometric point conditions over the rationals are
`toLevelOneModularPolynomialNormalization_surjective` and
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

variable {K : Type u} [Field K] [NeZero ((6 : ℕ) : K)]

local notation "B" => Spec (CommRingCat.of K)
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 K)
  (genericPoint (modularPolynomialPlane 1 K))

/-- Every scheme-valued natural invariant factors uniquely through the level-one family maps. -/
theorem existsUnique_toLevelOneModularPolynomialNormalization_desc {T : Scheme.{u}}
    (t : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : (η).normalization ⟶ T, ∀ X : EllObj B,
      toLevelOneModularPolynomialNormalization X.curve X.structureMap ≫ k = t X := by
  have h6 : (6 : K) ≠ 0 := NeZero.ne ((6 : ℕ) : K)
  have h2 : IsUnit (2 : K) := isUnit_of_dvd_unit ⟨3, by norm_num⟩ (isUnit_iff_ne_zero.mpr h6)
  let := h2.invertible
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
