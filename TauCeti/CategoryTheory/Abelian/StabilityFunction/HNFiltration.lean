/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.HNFiltration
public import TauCeti.CategoryTheory.Abelian.StabilityFunction.Basic

/-!
# Harder–Narasimhan filtrations for stability functions

Let `Z` be a stability function on an abelian category `C`. A *Harder–Narasimhan filtration* of an
object `E` (Bridgeland, *Stability conditions on triangulated categories*, Definition 2.3) is a
chain of subobjects `⊥ = E₀ ≤ E₁ ≤ ⋯ ≤ Eₙ = ⊤` of `E` whose factors `Eᵢ₊₁ / Eᵢ` are semistable with
strictly decreasing phases: a Harder–Narasimhan filtration in the sense of
`CategoryTheory.Abelian.HNFiltration`, for the semistable objects of `Z` and their phases.

Semistable objects are nonzero, and there are no nonzero morphisms from a semistable object to a
semistable object of smaller phase, so these filtrations are unique (the remark after Bridgeland's
Definition 2.3), and an object is semistable exactly when its Harder–Narasimhan filtrations have one
factor (`CategoryTheory.Abelian.HNFiltration.instSubsingleton`,
`CategoryTheory.Abelian.HNFiltration.n_eq_one_iff`).

## Main definitions

* `CategoryTheory.StabilityFunction.HNFiltration Z E`: Harder–Narasimhan filtrations of `E` with
  respect to `Z`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 2.3 and the remark after it.
-/

public section

namespace CategoryTheory

universe w v u

namespace StabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (Z : StabilityFunction C)

/-- A Harder–Narasimhan filtration of `E` with respect to the stability function `Z`: a chain of
subobjects `⊥ = E₀ ≤ E₁ ≤ ⋯` of `E` with `Eᵢ = ⊤` for `i ≥ n`, whose factors `Eᵢ₊₁ / Eᵢ` for
`i < n` are semistable with strictly decreasing phases (Bridgeland, Definition 2.3). -/
abbrev HNFiltration (E : C) :=
  Abelian.HNFiltration Z.IsSemistable Z.phase E

/-- Semistable objects are nonzero. -/
instance : Abelian.HNFiltration.NotIsZero Z.IsSemistable :=
  ⟨fun _ h => h.not_isZero⟩

/-- There are no nonzero morphisms from a semistable object to a semistable object of smaller
phase. -/
instance : Abelian.HNFiltration.HomVanishing Z.IsSemistable Z.phase :=
  ⟨fun _ _ f hX hY h => hX.hom_eq_zero_of_phase_lt hY h f⟩

end StabilityFunction

end CategoryTheory
