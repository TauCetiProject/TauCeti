/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Dissections of a convex polygon with prescribed numbers of sides

Let `S` be a set of natural numbers. An *`S`-dissection* of a convex polygon is a dissection in
which every region has `k + 1` sides for some `k ∈ S`. For `1 ∈ S` this allows regions with two
sides: these lie between parallel copies of a diagonal or of a side of the polygon. A set of
diagonals does not record them, so an `S`-dissection is a pair `(D, μ)` of a dissection `D` and a
function `μ`, where `μ c` is the number of further copies of the chord `c` drawn beside it. Each of
these copies bounds one more region, which has two sides.

## Main definitions

* `TauCeti.Polygon.IsSide N c`: `c` joins two consecutive vertices `i` and `i + 1`.
* `TauCeti.Polygon.IsSDissection S N D μ`: the pair `(D, μ)` is an `S`-dissection of the `N`-gon.
* `TauCeti.Polygon.regionCount D μ`: the number of regions of `(D, μ)`, those with two sides
  included.

## Main results

* `TauCeti.Polygon.isTriangulation_iff_isSDissection`: the triangulations are the `{2}`-dissections
  without two-sided regions.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press (2023),
  Proposition 6.2.1 (vi), p. 184.
-/

public section

open Finset

namespace TauCeti

namespace Polygon

variable {S T : Set ℕ} {N : ℕ} {D : Finset (Fin N × Fin N)} {μ : Fin N × Fin N →₀ ℕ}
  {c : Fin N × Fin N}

/-! ### Sides -/

/-- A side `(i, i + 1)` of a convex polygon with vertices `0, 1, …, N - 1`. The remaining side
`(0, N - 1)` is the root side, see `TauCeti.Polygon.IsRootSide`. -/
def IsSide (N : ℕ) (c : Fin N × Fin N) : Prop :=
  c.1.val + 1 = c.2.val

/-- Unfolding lemma for `IsSide`. -/
theorem isSide_iff : IsSide N c ↔ c.1.val + 1 = c.2.val :=
  Iff.rfl

/-- Being a side is decidable. -/
instance : DecidablePred (IsSide N) := fun _ ↦
  decidable_of_iff _ isSide_iff.symm

/-- A side is not a diagonal. -/
theorem IsSide.not_isDiagonal (hc : IsSide N c) : ¬IsDiagonal N c := fun h ↦ by
  have := ((isDiagonal_iff c).mp h).1
  have := isSide_iff.mp hc
  omega

/-- A chord is a side, the root side or a diagonal. -/
theorem isSide_or_isRootSide_or_isDiagonal (hc : c.1 < c.2) :
    IsSide N c ∨ IsRootSide N c ∨ IsDiagonal N c := by
  simp only [isSide_iff, isRootSide_iff, isDiagonal_iff, Fin.lt_def] at *
  omega

/-! ### `S`-dissections -/

/-- An `S`-dissection of the convex polygon with vertices `0, 1, …, N - 1`: a dissection `D` in
which the regions below the root side and below the diagonals of `D` have `k + 1` sides with
`k ∈ S`, and for every chord `c` the number `μ c` of further copies of `c` drawn beside it. Only the
diagonals of `D` and the sides of the polygon can have further copies, and only if `1 ∈ S`, since
each copy bounds a region with two sides. -/
def IsSDissection (S : Set ℕ) (N : ℕ) (D : Finset (Fin N × Fin N))
    (μ : Fin N × Fin N →₀ ℕ) : Prop :=
  IsDissection N D ∧ (∀ c ∈ μ.support, c ∈ D ∨ IsSide N c ∨ IsRootSide N c) ∧
    (∀ c, c ∈ D ∨ IsRootSide N c → ∃ k ∈ S, #(regionVertices D c) = k + 1) ∧ (μ ≠ 0 → 1 ∈ S)

/-- Unfolding lemma for `IsSDissection`. -/
theorem isSDissection_iff :
    IsSDissection S N D μ ↔
      IsDissection N D ∧ (∀ c ∈ μ.support, c ∈ D ∨ IsSide N c ∨ IsRootSide N c) ∧
        (∀ c, c ∈ D ∨ IsRootSide N c → ∃ k ∈ S, #(regionVertices D c) = k + 1) ∧
          (μ ≠ 0 → 1 ∈ S) :=
  Iff.rfl

/-- The diagonals of an `S`-dissection form a dissection. -/
theorem IsSDissection.isDissection (h : IsSDissection S N D μ) : IsDissection N D :=
  h.1

/-- An `S`-dissection is a `T`-dissection for every larger set `T`. -/
theorem IsSDissection.mono (h : IsSDissection S N D μ) (hST : S ⊆ T) : IsSDissection T N D μ :=
  ⟨h.1, h.2.1, fun c hc ↦ (h.2.2.1 c hc).imp fun _ hk ↦ ⟨hST hk.1, hk.2⟩, fun hμ ↦ hST (h.2.2.2 hμ)⟩

/-- Without two-sided regions, only the regions of the dissection `D` matter. -/
theorem isSDissection_zero_iff :
    IsSDissection S N D 0 ↔ IsDissection N D ∧
      ∀ c, c ∈ D ∨ IsRootSide N c → ∃ k ∈ S, #(regionVertices D c) = k + 1 := by
  simp [isSDissection_iff]

/-- **Triangulations are the `{2}`-dissections.** For `N ≥ 3`, a maximal set of pairwise noncrossing
diagonals of an `N`-gon is the same as a dissection in which every region has three sides. -/
theorem isTriangulation_iff_isSDissection (hN : 3 ≤ N) :
    IsTriangulation N D ↔ IsSDissection {2} N D 0 := by
  simp [isSDissection_zero_iff, isTriangulation_iff_card_regionVertices hN]

/-! ### The number of regions -/

/-- The number of regions of a dissection `D` with `μ c` further copies of each chord `c`: one below
the root side, one below each diagonal of `D`, and one with two sides for each further copy. -/
def regionCount (D : Finset (Fin N × Fin N)) (μ : Fin N × Fin N →₀ ℕ) : ℕ :=
  #D + 1 + μ.sum fun _ j ↦ j

/-- Unfolding lemma for `regionCount`. -/
theorem regionCount_def : regionCount D μ = #D + 1 + μ.sum fun _ j ↦ j := by
  rw [regionCount]

/-- Without two-sided regions, there is one region more than there are diagonals. -/
@[simp]
theorem regionCount_zero : regionCount D 0 = #D + 1 := by
  simp [regionCount_def]

end Polygon

end TauCeti
