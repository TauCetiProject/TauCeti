/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Defs

/-!
# Specialization of sign vectors

A sign vector `τ : ι → SignType` specializes `σ` when it is obtained from `σ` by replacing some
of its signs with zero. This is a partial order on sign vectors: the face order of sign cells of
an arrangement, and, read upwards, the order of the critical points of the Euclidean quartic.

## Main definitions

* `TauCeti.SignSpecializes τ σ`: each coordinate of `τ` is zero or equal to that of `σ`.

## Main results

* `TauCeti.SignSpecializes.refl`, `TauCeti.SignSpecializes.trans`,
  `TauCeti.SignSpecializes.antisymm`: specialization is a partial order (an `IsPartialOrder`
  instance).
* `TauCeti.SignSpecializes.neg`: specialization is preserved by negation.

`SignSpecializes`, `signSpecializes_iff`, `SignSpecializes.refl` and `SignSpecializes.trans` are
adapted from `Mei/Geometry/Convex/Polyhedron/SignCell.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- A sign assignment specializes another by replacing some of its signs with zero. -/
def SignSpecializes (τ σ : ι → SignType) : Prop := ∀ j, τ j = 0 ∨ τ j = σ j

/-- A specialization replaces each sign with zero or retains it. -/
theorem signSpecializes_iff {τ σ : ι → SignType} :
    SignSpecializes τ σ ↔ ∀ j, τ j = 0 ∨ τ j = σ j := (Iff.rfl)

instance [Fintype ι] (τ σ : ι → SignType) : Decidable (SignSpecializes τ σ) :=
  decidable_of_iff' _ signSpecializes_iff

/-- Each sign assignment specializes itself. -/
@[refl] theorem SignSpecializes.refl {σ : ι → SignType} : SignSpecializes σ σ :=
  fun _ => Or.inr rfl

/-- Specializing twice is again a specialization. -/
@[trans] theorem SignSpecializes.trans {ρ τ σ : ι → SignType}
    (hρτ : SignSpecializes ρ τ) (hτσ : SignSpecializes τ σ) : SignSpecializes ρ σ := by
  intro j
  rcases hρτ j with hz | ht
  · exact Or.inl hz
  · rcases hτσ j with hz | hs
    · exact Or.inl (ht.trans hz)
    · exact Or.inr (ht.trans hs)

/-- A specialization agrees with the original assignment at its nonzero coordinates. -/
theorem SignSpecializes.apply_eq {τ σ : ι → SignType} (h : SignSpecializes τ σ) {j : ι}
    (hj : τ j ≠ 0) : σ j = τ j :=
  ((h j).resolve_left hj).symm

/-- Two sign assignments that specialize each other are equal. -/
theorem SignSpecializes.antisymm {τ σ : ι → SignType} (hτσ : SignSpecializes τ σ)
    (hστ : SignSpecializes σ τ) : τ = σ := by
  funext j
  rcases hτσ j with hτ | hτ
  · rcases hστ j with hσ | hσ
    · exact hτ.trans hσ.symm
    · exact hσ.symm
  · exact hτ

/-- Negating both sign assignments preserves specialization. -/
theorem SignSpecializes.neg {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    SignSpecializes (-τ) (-σ) := fun j =>
  (h j).imp SignType.neg_eq_zero_iff.2 (congrArg Neg.neg)

/-- Specialization is a partial order on sign assignments. -/
instance : IsPartialOrder (ι → SignType) SignSpecializes where
  refl _ := SignSpecializes.refl
  trans _ _ _ := SignSpecializes.trans
  antisymm _ _ := SignSpecializes.antisymm

end TauCeti
