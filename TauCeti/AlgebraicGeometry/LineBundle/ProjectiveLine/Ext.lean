/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Ext
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular

/-!
# `Ext` between line bundles on the projective line

The projective line over a field is a regular curve of genus zero whose global functions are
constants. The Riemann–Roch formula for a pair of line bundles therefore gives
`dim Hom(𝒪(a), 𝒪(b)) - dim Ext¹(𝒪(a), 𝒪(b)) = b - a + 1`. Here `Ext` is computed in the category of
coherent sheaves.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.finrank_hom_sub_finrank_ext_one_twistingSheaf`:
  the formula for the twisting sheaves `𝒪(a)` and `𝒪(b)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Theorem 5.1 and Chapter IV, Section 1.
-/

public section

open CategoryTheory AlgebraicGeometry Module

universe w u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

local notation "ℒ" => fun n : ℤ ↦ (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n) inferInstance :
    InvertibleSheaf (projectiveLine k))

/-- On the projective line, `dim Hom(𝒪(a), 𝒪(b)) - dim Ext¹(𝒪(a), 𝒪(b)) = b - a + 1`. The value is
`1` for `(𝒪, 𝒪)`, `2` for `(𝒪, 𝒪(1))` and `0` for `(𝒪(1), 𝒪)`. -/
theorem finrank_hom_sub_finrank_ext_one_twistingSheaf
    [HasExt.{w} (FinitelyPresentedSheaf (projectiveLine k))] (a b : ℤ) :
    (finrank k ((InvertibleSheaf.toFinitelyPresented _).obj (ℒ a) ⟶
        (InvertibleSheaf.toFinitelyPresented _).obj (ℒ b)) : ℤ) -
        finrank k (Abelian.Ext.{w} ((InvertibleSheaf.toFinitelyPresented _).obj (ℒ a))
          ((InvertibleSheaf.toFinitelyPresented _).obj (ℒ b)) 1) = b - a + 1 := by
  rw [InvertibleSheaf.finrank_hom_sub_finrank_ext_one k (bijective_baseRingToGlobalSections k).2,
    genus_eq_zero, eulerDegree_twistingSheaf, eulerDegree_twistingSheaf]
  ring

end TauCeti.AlgebraicGeometry.projectiveLine
