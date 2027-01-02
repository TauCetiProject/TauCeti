/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Discretizations for condensed crossed cocycles

Let `Γ` be a topological monoid, for instance a topological group, with a homomorphism `q : Γ →* Q`,
and let `Q` act on the functor of points of an affine group `Spec H` over a topological ring `k`. A
homomorphism `i : D →* Γ` from an abstract monoid is a *discretization* of `Γ` if its image is dense
and each crossed cocycle of `D` with values in the points of `Spec H` extends to a condensed crossed
cocycle of `Γ`. So the continuity condition on the crossed cocycles of `Γ` is not visible on `D`.
The main example is the discretized Weil group of a local field, modulo an open subgroup of wild
inertia.

## Main definitions

* `TauCeti.CrossedCocycle.IsDiscretization`: discretizations of a topological monoid.

## Main results

* `TauCeti.CrossedCocycle.IsDiscretization.id`: a discrete monoid is a discretization of itself.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1.
-/

public section

open CategoryTheory

universe u v w x a

namespace TauCeti.CrossedCocycle

/-- The functor of points of the affine group `Spec H` on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k : Type u} [CommRing k] [TopologicalSpace k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Monoid Q] {Γ : Type w} [Monoid Γ] [TopologicalSpace Γ]
  (φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)) (q : Γ →* Q)

/-- Let `Γ` be a topological monoid with a homomorphism `q : Γ →* Q`. A homomorphism `i : D →* Γ`
from an abstract monoid is a *discretization* of `Γ` for the crossed cocycles with values in the
affine group if its image is dense and each crossed cocycle of `D` is the restriction of a condensed
crossed cocycle of `Γ`. -/
structure IsDiscretization {D : Type x} [Monoid D] (i : D →* Γ) : Prop where
  /-- The image is dense. -/
  denseRange : DenseRange i
  /-- Each crossed cocycle of `D` extends to a condensed crossed cocycle of `Γ`. -/
  exists_isCondensedFamily (S : CommAlgCat.{a} k) (c : CrossedCocycle ((φ S).comp (q.comp i))) :
    ∃ c' : CrossedCocycle ((φ S).comp q), IsCondensedFamily (R := k) (H := H) (A := S) c' ∧
      ∀ d, c' (i d) = c d

/-- A discrete monoid is a discretization of itself. -/
protected theorem IsDiscretization.id [DiscreteTopology Γ] :
    IsDiscretization (k := k) (H := H) φ q (MonoidHom.id Γ) where
  denseRange := Function.surjective_id.denseRange
  exists_isCondensedFamily _ c :=
    ⟨c.comapOfEq (MonoidHom.id Γ) (by simp only [MonoidHom.comp_id]),
      .of_isLocallyConstant (.of_discrete _), fun _ ↦ by simp⟩

end TauCeti.CrossedCocycle
