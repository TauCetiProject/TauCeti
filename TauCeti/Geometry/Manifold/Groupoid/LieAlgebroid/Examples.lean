/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.Groupoid.LieAlgebroid.Basic
import TauCeti.LinearAlgebra.Prod

/-!
# The Lie algebroids of the unit groupoid and the pair groupoid

This file computes the vector bundle and the anchor of the Lie algebroid of a Lie groupoid
(`TauCeti.IsLieGroupoid.lieAlgebroidFiber`, `TauCeti.IsLieGroupoid.lieAlgebroidAnchor`) in the two
extreme cases.

* The unit groupoid of a manifold has zero Lie algebroid, because its source map is a local
  diffeomorphism.
* For the pair groupoid `M × M ⇉ M`, the anchor `A_x → T_x M` is a linear isomorphism on each
  fibre (`TauCeti.PairGroupoid.bijective_lieAlgebroidAnchor`). It is smooth, so it identifies the
  vector bundle of the Lie algebroid with the tangent bundle
  (`TauCeti.PairGroupoid.lieAlgebroidDiffeomorph`). This file does not compare Lie brackets.

## Main definitions

* `TauCeti.PairGroupoid.lieAlgebroidDiffeomorph`: the anchor of the pair groupoid, as a
  diffeomorphism from the total space of the Lie algebroid to the tangent bundle.

## Main results

* `TauCeti.UnitGroupoid.lieAlgebroidFiber_eq_bot`: the unit groupoid has zero Lie algebroid.
* `TauCeti.PairGroupoid.bijective_lieAlgebroidAnchor`: the anchor of the pair groupoid is bijective
  on fibres.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 3.5.
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The unit groupoid -/

/-- **The Lie algebroid of the unit groupoid of a manifold is zero.** -/
theorem UnitGroupoid.lieAlgebroidFiber_eq_bot {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : Discrete M) :
    IsLieGroupoid.lieAlgebroidFiber I I x = ⊥ :=
  IsLieGroupoid.lieAlgebroidFiber_eq_bot I I one_ne_zero (isLocalDiffeomorph_source _)

/-! ### The pair groupoid -/

namespace PairGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- The anchor of the Lie algebroid of the pair groupoid of a manifold is a linear isomorphism on
each fibre. -/
theorem bijective_lieAlgebroidAnchor (x : Codiscrete M) :
    Function.Bijective (IsLieGroupoid.lieAlgebroidAnchor I (I.prod I) (Codiscrete M) x) := by
  rw [IsLieGroupoid.lieAlgebroidAnchor_eq_domRestrict, IsLieGroupoid.lieAlgebroidFiber_def]
  exact LinearMap.bijective_domRestrict_of_bijective_prod
    (bijective_mfderiv_source_prod_target I ⟨x, x, 𝟙 x⟩)

variable (M) in
/-- **The vector bundle of the Lie algebroid of the pair groupoid of a manifold is the tangent
bundle**: the anchor is a diffeomorphism of total spaces over the identity of the objects, linear
on each fibre. -/
def lieAlgebroidDiffeomorph :
    TotalSpace (Fin (finrank ℝ (E × E) - finrank ℝ E) → ℝ)
        (fun x : Codiscrete M ↦ IsLieGroupoid.lieAlgebroidFiber I (I.prod I) x) ≃ₘ^∞⟮
      I.prod 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ E) → ℝ), I.tangent⟯
      TangentBundle I (Codiscrete M) :=
  IsLieGroupoid.lieAlgebroidAnchorDiffeomorph I (I.prod I) (bijective_lieAlgebroidAnchor I)

/-- The identification of the Lie algebroid of the pair groupoid with the tangent bundle is the
anchor on each fibre. -/
@[simp]
theorem lieAlgebroidDiffeomorph_apply
    (a : TotalSpace (Fin (finrank ℝ (E × E) - finrank ℝ E) → ℝ)
      fun x : Codiscrete M ↦ IsLieGroupoid.lieAlgebroidFiber I (I.prod I) x) :
    lieAlgebroidDiffeomorph I M a =
      ⟨a.proj, IsLieGroupoid.lieAlgebroidAnchor I (I.prod I) (Codiscrete M) a.proj a.snd⟩ :=
  IsLieGroupoid.lieAlgebroidAnchorDiffeomorph_apply _ _ _ _

/-- The inverse of the identification of the Lie algebroid of the pair groupoid with the tangent
bundle is the inverse of the anchor on each fibre. -/
@[simp]
theorem lieAlgebroidDiffeomorph_symm_apply (v : TangentBundle I (Codiscrete M)) :
    (lieAlgebroidDiffeomorph I M).symm v =
      ⟨v.proj, (IsLieGroupoid.lieAlgebroidAnchorEquiv I (I.prod I)
        (bijective_lieAlgebroidAnchor I v.proj)).symm v.snd⟩ :=
  IsLieGroupoid.lieAlgebroidAnchorDiffeomorph_symm_apply _ _ _ _

end PairGroupoid

end TauCeti
