/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.Basic
public import Mathlib.Data.Finsupp.Weight

/-!
# Dissections of a convex polygon with prescribed numbers of sides

Let `S` be a set of natural numbers. An *`S`-dissection* of a convex polygon is a dissection in
which every region has `k + 1` sides for some `k ∈ S`. For `1 ∈ S` this allows regions with two
sides: these lie between parallel copies of a diagonal or of a side of the polygon. A set of
diagonals does not record them, so an `S`-dissection is a pair `(D, μ)` of a dissection `D` and a
function `μ`, where `μ c` is the number of further copies of the chord `c` drawn beside it. Each of
these copies bounds one more region, which has two sides.

## Main definitions

* `TauCeti.Polygon.IsSDissection S N D μ`: the pair `(D, μ)` is an `S`-dissection of the `N`-gon.
* `TauCeti.Polygon.regionCount D μ`: the number of regions of `(D, μ)`, those with two sides
  included.

## Main results

* `TauCeti.Polygon.isTriangulation_iff_isSDissection`: for `N ≥ 3`, the triangulations of the
  `N`-gon are the `{2}`-dissections without two-sided regions.
* `TauCeti.Polygon.isSDissection_Ici_two_iff`: for `N ≥ 3`, the dissections of the `N`-gon are the
  `{2, 3, …}`-dissections without two-sided regions.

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
  (isSDissection_iff.1 h).1

/-- Only the diagonals of an `S`-dissection and the sides of the polygon have further copies. -/
theorem IsSDissection.mem_or_isSide_or_isRootSide (h : IsSDissection S N D μ) (hc : c ∈ μ.support) :
    c ∈ D ∨ IsSide N c ∨ IsRootSide N c :=
  (isSDissection_iff.1 h).2.1 c hc

/-- The region of an `S`-dissection below a diagonal or below the root side has `k + 1` sides for
some `k ∈ S`. -/
theorem IsSDissection.exists_card_regionVertices (h : IsSDissection S N D μ)
    (hc : c ∈ D ∨ IsRootSide N c) : ∃ k ∈ S, #(regionVertices D c) = k + 1 :=
  (isSDissection_iff.1 h).2.2.1 c hc

/-- If an `S`-dissection has a region with two sides, then `1 ∈ S`. -/
theorem IsSDissection.one_mem (h : IsSDissection S N D μ) (hμ : μ ≠ 0) : 1 ∈ S :=
  (isSDissection_iff.1 h).2.2.2 hμ

/-- An `S`-dissection is a `T`-dissection for every larger set `T`. -/
theorem IsSDissection.mono (h : IsSDissection S N D μ) (hST : S ⊆ T) : IsSDissection T N D μ :=
  isSDissection_iff.2 ⟨h.isDissection, fun _ ↦ h.mem_or_isSide_or_isRootSide,
    fun _ hc ↦ (h.exists_card_regionVertices hc).imp fun _ hk ↦ ⟨hST hk.1, hk.2⟩,
    fun hμ ↦ hST (h.one_mem hμ)⟩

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

/-- **Dissections are the `{2, 3, …}`-dissections.** For `N ≥ 3`, every region of a dissection of
an `N`-gon has at least three sides. So the `{2, 3, …}`-dissections are the dissections without
two-sided regions. -/
theorem isSDissection_Ici_two_iff (hN : 3 ≤ N) :
    IsSDissection (Set.Ici 2) N D μ ↔ IsDissection N D ∧ μ = 0 := by
  refine ⟨fun h ↦ ⟨h.isDissection, by_contra fun hμ ↦ by simpa using h.one_mem hμ⟩, ?_⟩
  rintro ⟨hD, rfl⟩
  refine isSDissection_zero_iff.2 ⟨hD, fun c hc ↦ ?_⟩
  have := hD.three_le_card_regionVertices hN hc
  exact ⟨#(regionVertices D c) - 1, Set.mem_Ici.2 (by omega), by omega⟩

/-! ### The number of regions -/

/-- The number of regions of a dissection `D` with `μ c` further copies of each chord `c`: one below
the root side, one below each diagonal of `D`, and one with two sides for each further copy. -/
def regionCount (D : Finset (Fin N × Fin N)) (μ : Fin N × Fin N →₀ ℕ) : ℕ :=
  #D + 1 + μ.degree

/-- Unfolding lemma for `regionCount`. -/
theorem regionCount_def : regionCount D μ = #D + 1 + μ.degree := by
  rw [regionCount]

/-- Without two-sided regions, there is one region more than there are diagonals. -/
@[simp]
theorem regionCount_zero : regionCount D 0 = #D + 1 := by
  simp [regionCount_def]

end Polygon

end TauCeti
