/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant.Constant
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

/-!
# Constant morphisms to the projective line

Over a field `k`, the point with coordinate `a ∈ k` in an affine chart of the projective line is a
`k`-rational point (`TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_id_comp_over`). A
morphism `X ⟶ Spec k ⟶ ℙ¹_k` with this value is therefore not dominant
(`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_polynomialPoint`), by
`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k]

/-- **A constant morphism to the projective line is not dominant**: a morphism `X ⟶ Spec k ⟶ ℙ¹_k`
with value the point with coordinate `a ∈ k` in an affine chart is not dominant. -/
theorem not_isDominant_comp_polynomialPoint {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) (i : Fin 2)
    (a : k) : ¬ IsDominant (c ≫ projectiveLine.polynomialPoint k (RingHom.id k) i a) :=
  not_isDominant_comp_of_section (projectiveLine.polynomialPoint_id_comp_over k i a) c

end AlgebraicGeometry.Scheme.Hom
