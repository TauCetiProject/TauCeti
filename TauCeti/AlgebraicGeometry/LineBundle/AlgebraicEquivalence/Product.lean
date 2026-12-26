/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AlgebraicEquivalence.Fiber

/-!
# Line-bundle classes algebraically trivial along both projections

On a fibre product the two projection conditions can be imposed simultaneously. Classes
pulled from the common base belong to this subgroup, and products of maps preserve it.

The two-projection condition follows Xinyi Yuan, proof of Proposition 2.6
(https://arxiv.org/abs/2108.05625v4).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- Classes on `X ×ₛ Y` that are algebraically trivial on the geometric fibres of both
projections. -/
def biFiberwiseAlgebraicallyTrivial : Subgroup (LineBundleClass (Limits.pullback f g)) :=
  fiberwiseAlgebraicallyTrivial (Limits.pullback.fst f g) ⊓
    fiberwiseAlgebraicallyTrivial (Limits.pullback.snd f g)

/-- Membership amounts to the two separate projection conditions. -/
@[simp]
theorem mem_biFiberwiseAlgebraicallyTrivial (a : LineBundleClass (Limits.pullback f g)) :
    a ∈ biFiberwiseAlgebraicallyTrivial f g ↔
      a ∈ fiberwiseAlgebraicallyTrivial (Limits.pullback.fst f g) ∧
      a ∈ fiberwiseAlgebraicallyTrivial (Limits.pullback.snd f g) :=
  Iff.rfl

/-- A class pulled from the common base satisfies both projection conditions. -/
theorem pullback_mem_biFiberwiseAlgebraicallyTrivial (a : LineBundleClass S) :
    pullback (Limits.pullback.fst f g ≫ f) a ∈ biFiberwiseAlgebraicallyTrivial f g := by
  rw [mem_biFiberwiseAlgebraicallyTrivial]
  constructor
  · rw [← pullback_comp]
    exact pullback_mem_fiberwiseAlgebraicallyTrivial _ _
  · rw [Limits.pullback.condition, ← pullback_comp]
    exact pullback_mem_fiberwiseAlgebraicallyTrivial _ _

/-- The product of two maps over a common base morphism preserves both projection conditions. -/
theorem pullback_mem_biFiberwiseAlgebraicallyTrivial_of_mem {S' : Scheme.{u}} {f' : X' ⟶ S'}
    {g' : Y' ⟶ S'} (u : X' ⟶ X) (v : Y' ⟶ Y) (w : S' ⟶ S)
    (hu : f' ≫ w = u ≫ f) (hv : g' ≫ w = v ≫ g)
    {a : LineBundleClass (Limits.pullback f g)} (ha : a ∈ biFiberwiseAlgebraicallyTrivial f g) :
    pullback (Limits.pullback.map f' g' f g u v w hu hv) a ∈
      biFiberwiseAlgebraicallyTrivial f' g' := by
  rw [mem_biFiberwiseAlgebraicallyTrivial] at ha ⊢
  exact ⟨pullback_mem_fiberwiseAlgebraicallyTrivial_of_mem _ u (by simp) ha.1,
    pullback_mem_fiberwiseAlgebraicallyTrivial_of_mem _ v (by simp) ha.2⟩

end AlgebraicGeometry.Scheme.Hom
