/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.DeterminesStabilizer

/-!
# Finitely many values with the stabilizer of a crossed cocycle

Let `H` be a commutative Hopf algebra of finite type over a Noetherian ring `k`. Let a monoid `Q`
act on the functor of points of `Spec H`, and let `c` be a crossed cocycle of a monoid `Γ` with
values in the points over `k`, for the action through a homomorphism `Γ →* Q`. The points over `k`
act on the crossed cocycles by gauge transformations. This file shows that finitely many values of
`c` decide whether a gauge transformation fixes `c`.

This is the case of the rational points of
`TauCeti.crossedCocycleFunctor.exists_finset_determinesStabilizer`, which is about the points in all
`k`-algebras.

## Main results

* `TauCeti.CrossedCocycle.exists_fin_forall_smul_eq`: there is a tuple of elements of `Γ` such that
  a gauge transformation that fixes the values of `c` at this tuple fixes `c`.
-/

public section

open CategoryTheory WithConv

universe u v w

namespace TauCeti.CrossedCocycle

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}

include hφ in
/-- **Finitely many values have the stabilizer of the crossed cocycle.** Let `H` be of finite type
over a Noetherian ring `k`. There is a tuple `δ` of elements of `Γ` such that each gauge
transformation that fixes the values of `c` at `δ` fixes `c`. Here `Γ` can be any monoid. -/
theorem exists_fin_forall_smul_eq {Γ : Type w} [Monoid Γ] {q : Γ →* Q}
    (c : CrossedCocycle ((φ (.of k k)).comp q)) :
    ∃ (n : ℕ) (δ : Fin n → Γ), ∀ g : 𝐏[k, H].obj (.of k k),
      (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨S, hS⟩ := crossedCocycleFunctor.exists_finset_determinesStabilizer
    (φ := fun R ↦ (φ R).comp q) (hφ := fun _ _ f γ n ↦ hφ f (q γ) n) c
  refine ⟨S.card, fun i ↦ S.equivFin.symm i, fun g hg ↦ ?_⟩
  have h := crossedCocycleFunctor.determinesStabilizer_iff.1 hS (.of k k) g
  rw [crossedCocycleFunctor.extendCoeff_self] at h
  exact h fun γ hγ ↦ by simpa using hg (S.equivFin ⟨γ, hγ⟩)

end TauCeti.CrossedCocycle
