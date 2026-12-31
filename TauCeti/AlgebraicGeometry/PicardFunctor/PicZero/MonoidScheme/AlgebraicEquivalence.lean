/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.AlgebraicEquivalence
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.AlgebraicEquivalence

/-!
# Fibrewise algebraic triviality in the rigidified Picard functor

For a proper monoid scheme with geometrically integral fibres, a rigidified class whose
underlying line bundle is algebraically trivial on every geometric fibre belongs to the
translation-invariant rigidified Picard functor. The test scheme is arbitrary. We compare
the two descriptions of a fibre by an isomorphism over the field of the geometric point.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} (G : Over S) [MonObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]

/-- Fibrewise algebraic triviality implies translation invariance on every test scheme. -/
theorem rigidifiedAlgebraicallyTrivialSubgroup_le_rigidifiedPicardZeroSubgroup (T : Over S) :
    rigidifiedAlgebraicallyTrivialSubgroup G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T ≤
      rigidifiedPicardZeroSubgroup G T := by
  intro a ha
  rw [mem_rigidifiedPicardZeroSubgroup_iff]
  intro Ω _ _ t
  have h := (mem_rigidifiedAlgebraicallyTrivialSubgroup_iff _ _ _ a).mp ha Ω t
  let H := Over.mk (pullback.fst (t ≫ T.hom) G.hom)
  have : IsProper H.hom := inferInstanceAs (IsProper (pullback.fst (t ≫ T.hom) G.hom))
  have : GeometricallyIntegral H.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst (t ≫ T.hom) G.hom))
  exact mumfordClass_eq_one_of_mem_algebraicallyTrivial (G := H) h

end TauCeti.GroupScheme
