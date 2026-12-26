/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Proper.Lift

/-!
# Uniqueness of the modification by a regular curve

A curve has at most one modification by a regular curve: two modifications `Y₁ ⟶ Y` and `Y₂ ⟶ Y`
by locally Noetherian schemes whose local rings are valuation rings are isomorphic over `Y`, by a
unique isomorphism. By `TauCeti.AlgebraicGeometry.Scheme.valuationRing_stalk_of_isRegular` this
applies when `Y₁` and `Y₂` are regular schemes of dimension at most one. None of the schemes has to
be irreducible.

Each of the two modifications lifts along the other, since the points mapped to the iso locus of the
other are dense, and the lifts are inverse to each other because lifts are unique.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_iso_hom_comp_eq`: the uniqueness of the modification.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.3.8
  (the universal property of the normalization), for integral schemes.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y Y₁ Y₂ : Scheme.{u}}

/-- **A modification by a regular curve is unique.** Two modifications `p₁ : Y₁ ⟶ Y` and
`p₂ : Y₂ ⟶ Y` of a scheme by locally Noetherian schemes whose local rings are valuation rings are
isomorphic over `Y`, by a unique isomorphism. -/
theorem existsUnique_iso_hom_comp_eq (p₁ : Y₁ ⟶ Y) (p₂ : Y₂ ⟶ Y) [IsModification p₁]
    [IsModification p₂] [IsLocallyNoetherian Y₁] [IsLocallyNoetherian Y₂]
    [∀ y : Y₁, IsDomain (Y₁.presheaf.stalk y)] [∀ y : Y₂, IsDomain (Y₂.presheaf.stalk y)]
    (h₁ : ∀ y : Y₁, ValuationRing (Y₁.presheaf.stalk y))
    (h₂ : ∀ y : Y₂, ValuationRing (Y₂.presheaf.stalk y)) :
    ∃! e : Y₁ ≅ Y₂, e.hom ≫ p₂ = p₁ := by
  have hd {Z Z' : Scheme.{u}} (p : Z ⟶ Y) (p' : Z' ⟶ Y) [IsModification p] [IsModification p'] :
      Dense (p ⁻¹' (p'.isoLocus : Set Y)) := by
    rw [← Scheme.Hom.coe_preimage]
    exact IsModification.dense_preimage ‹IsModification p› (IsModification.dense_isoLocus p')
  obtain ⟨a, ha, hau⟩ := p₂.existsUnique_comp_eq_of_valuationRing h₁ p₁ (hd p₁ p₂)
  obtain ⟨b, hb, -⟩ := p₁.existsUnique_comp_eq_of_valuationRing h₂ p₂ (hd p₂ p₁)
  have hab : a ≫ b = 𝟙 Y₁ := (p₁.existsUnique_comp_eq_of_valuationRing h₁ p₁ (hd p₁ p₁)).unique
    (by rw [Category.assoc, hb, ha]) (Category.id_comp _)
  have hba : b ≫ a = 𝟙 Y₂ := (p₂.existsUnique_comp_eq_of_valuationRing h₂ p₂ (hd p₂ p₂)).unique
    (by rw [Category.assoc, ha, hb]) (Category.id_comp _)
  exact ⟨⟨a, b, hab, hba⟩, ha, fun e he ↦ Iso.ext (hau e.hom he)⟩

end AlgebraicGeometry.Scheme.Hom
