/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeCocone
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Cones and cocones over two points in a stable quasicategory

Fix two vertices of a quasicategory, that is, a diagram `p : ∂Δ[1] ⟶ C`. A square `τ` with
corners `p` is a cocone under the cone over `p` given by its span (`SSet.square.toUnder`), and it
is a colimit cocone, respectively a limit cone over its cospan, exactly when `τ` is a pushout,
respectively a pullback square (`SSet.square.isInitialVertex_toUnder_iff`,
`SSet.square.isTerminalVertex_toOver_toUnder_iff`).

In a stable quasicategory every cone and every cocone over two points arises in this way from a
square which is both a pullback and a pushout square (`SSet.IsStable.exists_square_toSlice_eq`,
`SSet.IsStable.exists_square_π_toUnder_eq`). Hence the homotopy categories of cones over `p` and
of cocones under `p` are equivalent (`SSet.IsStable.sliceCosliceEquivalence`).

## References

* J. Lurie, *Higher Topos Theory*, §4.4.2.
* J. Lurie, *Higher Algebra*, §1.1.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {C : SSet.{u}}

namespace IsStable

open slice

variable [Quasicategory C] [IsStable C]

/-- In a stable quasicategory, every cone over two points is the span of a square which is both a
pullback and a pushout square. -/
lemma exists_square_toSlice_eq {p : (∂Δ[1] : SSet.{u}) ⟶ C} (x : (slice p) _⦋0⦌) :
    ∃ (τ : Δ[1] ⊗ Δ[1] ⟶ C) (h : square.corners τ = p), square.toSlice h = x ∧
      IsPullbackSquare τ ∧ IsPushoutSquare τ := by
  obtain ⟨τ, hτ, h⟩ := exists_isPushoutSquare (square.spanIso.inv ≫ (slice.objEquiv x).val)
  obtain ⟨h', hx⟩ := square.exists_toSlice_eq x hτ
  exact ⟨τ, h', hx, h⟩

/-- In a stable quasicategory, every cocone under two points is the cospan of a square which is
both a pullback and a pushout square. -/
lemma exists_square_π_toUnder_eq {p : (∂Δ[1] : SSet.{u}) ⟶ C} (z : (coslice p) _⦋0⦌) :
    ∃ (τ : Δ[1] ⊗ Δ[1] ⟶ C) (h : square.corners τ = p),
      (under.π _).app _ (square.toUnder h) = z ∧ IsPullbackSquare τ ∧ IsPushoutSquare τ := by
  obtain ⟨τ, hτ, h⟩ := exists_isPullbackSquare (square.cospanIso.inv ≫ (coslice.objEquiv z).val)
  obtain ⟨h', hx⟩ := square.exists_π_toUnder_eq z hτ
  exact ⟨τ, h', hx, h⟩

/-- In a stable quasicategory, every cone over two points has a colimit cocone which is also a
limit cone. -/
lemma exists_bicartesian {p : (∂Δ[1] : SSet.{u}) ⟶ C} (x : (slice p) _⦋0⦌) :
    ∃ e : (under (yonedaEquiv.symm x)) _⦋0⦌,
      IsInitialVertex e ∧ IsTerminalVertex (under.toOver e) := by
  obtain ⟨τ, h, rfl, h₁, h₂⟩ := exists_square_toSlice_eq x
  exact ⟨square.toUnder h, (square.isInitialVertex_toUnder_iff h).2 h₂,
    (square.isTerminalVertex_toOver_toUnder_iff h).2 h₁⟩

variable (p : (∂Δ[1] : SSet.{u}) ⟶ C)

/-- A chosen colimit cocone under a cone over two points in a stable quasicategory, which is also
a limit cone. -/
noncomputable def colimitCocone (x : (slice p) _⦋0⦌) : (under (yonedaEquiv.symm x)) _⦋0⦌ :=
  (exists_bicartesian x).choose

/-- The chosen cocone is a colimit cocone. -/
lemma isInitialVertex_colimitCocone (x : (slice p) _⦋0⦌) : IsInitialVertex (colimitCocone p x) :=
  (exists_bicartesian x).choose_spec.1

/-- The chosen cocone, read as a cone, is a limit cone. -/
lemma isTerminalVertex_toOver_colimitCocone (x : (slice p) _⦋0⦌) :
    IsTerminalVertex (under.toOver (colimitCocone p x)) :=
  (exists_bicartesian x).choose_spec.2

/-- In a stable quasicategory, the homotopy categories of cones over two points and of cocones
under them are equivalent: the equivalence completes a span to a pushout square, and its inverse
completes a cospan to a pullback square. -/
noncomputable def sliceCosliceEquivalence :
    (slice p).HomotopyCategory ≌ (coslice p).HomotopyCategory :=
  under.colimitEquivalence (colimitCocone p) (isInitialVertex_colimitCocone p)
    (isTerminalVertex_toOver_colimitCocone p) fun z ↦ by
      obtain ⟨τ, h, hz, _, h₂⟩ := exists_square_π_toUnder_eq z
      exact ⟨_, square.toUnder h, (square.isInitialVertex_toUnder_iff h).2 h₂, hz⟩

/-- The functor underlying `SSet.IsStable.sliceCosliceEquivalence` is given by the chosen colimit
cocones. -/
lemma sliceCosliceEquivalence_functor (p : (∂Δ[1] : SSet.{u}) ⟶ C) :
    (sliceCosliceEquivalence p).functor =
      under.colimitFunctor (colimitCocone p) (isInitialVertex_colimitCocone p) :=
  under.colimitEquivalence_functor _ _ _ _

end IsStable

end SSet

