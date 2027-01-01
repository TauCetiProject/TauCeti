/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Rectangle
import TauCeti.LowDimTopology.Heegaard.Bigon
import TauCeti.Algebra.BigOperators.Finset.Range
import Mathlib.Algebra.CharP.Two

/-!
# Grids of squares and bigons in a Heegaard diagram

Write `F(i, j)` for the corner reached from a corner `c` of a Heegaard diagram by `j` steps along
the `β`-curves and `i` steps along the `α`-curves (`TauCeti.HeegaardRegionSystem.gridCorner`). In a
grid of squares the two kinds of steps commute. They also commute at a region with two corners, a
bigon: there the two steps lead to the quadrant opposite the one where they start. This file studies
the grids made of squares and bigons (`TauCeti.HeegaardRegionSystem.IsQuadGrid`), such as all grids
without basepoints in a nice diagram.

**Bigons as grids.** Both the embedded rectangles and the embedded bigons of a nice diagram are
covered by such grids. A rectangle is covered once. An embedded bigon is covered twice, by a grid
with `F(k, l)` opposite `F(0, 0)`: the grid then has a half turn, and its middle cell is the bigon
region. To treat the two cases alike, the domain of a grid
(`TauCeti.HeegaardRegionSystem.quadDomain`) counts the bigon regions twice. With this convention its
boundary is always that of a rectangle, and a grid with a half turn covers every region an even
number of times.

**Strips.** Let two grids be juxtaposed along a `β`-curve, the second one being higher, so that the
`α`-curve along the top of the first one enters the second one. If the two grids share their other
`β`-side too, this `α`-curve may run through both of them several times. The regions between it and
the sides of the two grids still form a grid, in which no place of the two grids is used twice
(`TauCeti.HeegaardRegionSystem.exists_strip`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsQuadAt`: the region at a corner is a square or a bigon.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid`: the grids of squares and bigons.
* `TauCeti.HeegaardRegionSystem.quadCell`, `TauCeti.HeegaardRegionSystem.quadDomain`: the region of
  a cell and the domain of a grid, with the bigons counted twice.

## Main results

* `TauCeti.HeegaardRegionSystem.IsQuadGrid.gridCorner_opposite`,
  `TauCeti.HeegaardRegionSystem.IsQuadGrid.gridCorner_crossBeta`: the half turn and the reflection
  of a grid.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.alphaArcBoundary_alphaBoundary_quadDomain`: the corners
  of the domain of a grid.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.two_dvd_quadDomain`: a grid with a half turn covers every
  region an even number of times.
* `TauCeti.HeegaardRegionSystem.exists_strip`: the strip along an `α`-curve through two grids.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §6.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777), §3.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

open Corner Finset

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {σ : Point → Bool} {c : Corner Point}
  {k l : ℕ}

/-! ### Half turns -/

/-- Steps along the `α`-curve, turning back across the `β`-curve. -/
theorem alphaStep_pow_crossBeta_alphaStep_pow (c : Corner Point) (i : ℕ) :
    (H.alphaStep ^ i) ((H.alphaStep ^ i) c).crossBeta = c.crossBeta := by
  induction i with
  | zero => simp
  | succ i ih =>
    nth_rw 1 [pow_succ]
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, alphaStep_crossBeta_alphaStep, ih]

/-- Steps along the `α`-curve from the opposite of their end lead back. -/
theorem alphaStep_pow_opposite_alphaStep_pow (c : Corner Point) (i : ℕ) :
    (H.alphaStep ^ i) ((H.alphaStep ^ i) c).opposite = c.opposite := by
  induction i with
  | zero => simp
  | succ i ih =>
    nth_rw 1 [pow_succ]
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, alphaStep_opposite_alphaStep, ih]

/-- Steps along the `β`-curve from the opposite of their end lead back. -/
theorem betaStep_pow_opposite_betaStep_pow (c : Corner Point) (j : ℕ) :
    (H.betaStep σ ^ j) ((H.betaStep σ ^ j) c).opposite = c.opposite := by
  induction j with
  | zero => simp
  | succ j ih =>
    nth_rw 1 [pow_succ]
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, betaStep_opposite_betaStep, ih]

/-- Steps along the `β`-curve commute with crossing it. -/
theorem betaStep_pow_crossBeta (c : Corner Point) (j : ℕ) :
    (H.betaStep σ ^ j) c.crossBeta = ((H.betaStep σ ^ j) c).crossBeta := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, betaStep_crossBeta]

/-- Steps along the `α`-curve never end in the opposite quadrant: they keep the side of the
`α`-curve. -/
theorem alphaStep_pow_ne_opposite (c : Corner Point) (i : ℕ) :
    (H.alphaStep ^ i) c ≠ c.opposite := by
  have h : ((H.alphaStep ^ i) c).left = c.left := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, left_alphaStep, ih]
  intro e
  simp [e] at h

/-- Steps along the `β`-curve never end in the opposite quadrant: they keep the side of the
`β`-curve. -/
theorem betaStep_pow_ne_opposite (c : Corner Point) (j : ℕ) :
    (H.betaStep σ ^ j) c ≠ c.opposite := by
  have h : (((H.betaStep σ ^ j) c).after ^^ σ ((H.betaStep σ ^ j) c).point) =
      (c.after ^^ σ c.point) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, after_betaStep, ← ih]
      cases ((H.betaStep σ ^ j) c).after <;> cases σ ((H.betaStep σ ^ j) c).point <;>
        cases σ (H.betaStep σ ((H.betaStep σ ^ j) c)).point <;> rfl
  intro e
  simp [e] at h

/-! ### Grids of squares and bigons -/

section Quad

variable [Fintype Point] [DecidableEq Region]

variable (H σ) in
/-- The region at the corner `c` is a square or a bigon. In both cases the steps along the two
curves from `c` commute. -/
def IsQuadAt (c : Corner Point) : Prop :=
  H.cornerCount (H.regionAt c) = 2 ∨ H.IsSquareAt σ c

/-- Unfolding `TauCeti.HeegaardRegionSystem.IsQuadAt`. -/
theorem isQuadAt_iff :
    H.IsQuadAt σ c ↔ H.cornerCount (H.regionAt c) = 2 ∨ H.IsSquareAt σ c :=
  Iff.rfl

/-- In a nice diagram in which the regions without basepoints have connected boundary, these regions
are squares and bigons. -/
theorem IsNice.isQuadAt {χ : Region → ℤ} (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hz : ∀ z, H.basepoint z ≠ H.regionAt c) : H.IsQuadAt σ c :=
  or_iff_not_imp_left.mpr (hN.isSquareAt hσ hz)

/-- From a corner of a bigon the steps along the two curves, taken in either order, lead to the
opposite quadrant. -/
theorem IsCrossingSign.alphaStep_betaStep_of_cornerCount_eq_two (hσ : H.IsCrossingSign σ)
    (h : H.cornerCount (H.regionAt c) = 2) : H.alphaStep (H.betaStep σ c) = c.opposite := by
  have e := hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h
  rw [← crossAlpha_crossAlpha (H.betaStep σ c), ← e, alphaStep_crossAlpha,
    alphaStep_crossBeta_alphaStep, crossAlpha_crossBeta]

/-- At a square or a bigon the steps along the two curves commute. -/
theorem IsQuadAt.betaStep_alphaStep (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) :
    H.betaStep σ (H.alphaStep c) = H.alphaStep (H.betaStep σ c) := by
  rcases h with h | h
  · have e := hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h
    rw [hσ.alphaStep_betaStep_of_cornerCount_eq_two h, ← crossBeta_crossBeta (H.alphaStep c), e,
      betaStep_crossBeta, betaStep_crossAlpha_betaStep, crossBeta_crossAlpha]
  · exact h.betaStep_alphaStep hσ

variable (H σ) in
/-- The `k × l` grid of regions explored from the corner `c` consists of squares and bigons. -/
def IsQuadGrid (c : Corner Point) (k l : ℕ) : Prop :=
  ∀ i < k, ∀ j < l, H.IsQuadAt σ (H.gridCorner σ c i j)

/-- Unfolding `TauCeti.HeegaardRegionSystem.IsQuadGrid`. -/
theorem isQuadGrid_iff :
    H.IsQuadGrid σ c k l ↔ ∀ i < k, ∀ j < l, H.IsQuadAt σ (H.gridCorner σ c i j) :=
  Iff.rfl

/-- A grid of squares is a grid of squares and bigons. -/
theorem IsSquareGrid.isQuadGrid (h : H.IsSquareGrid σ c k l) : H.IsQuadGrid σ c k l :=
  fun i hi j hj => .inr (isSquareGrid_iff.mp h i hi j hj)

namespace IsQuadGrid

/-- The order of the steps does not matter in a grid of squares and bigons. -/
theorem gridCorner_succ_right (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j < l) :
    H.gridCorner σ c i (j + 1) = H.betaStep σ (H.gridCorner σ c i j) :=
  H.gridCorner_succ_right_of_forall σ c fun i' hi' =>
    (h i' (by omega) j hj).betaStep_alphaStep hσ

/-- Exploring the grid from one of its corners. -/
theorem gridCorner_gridCorner (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i₀ j₀ : ℕ}
    (i : ℕ) {j : ℕ} (hi : i₀ ≤ k) (hj : j + j₀ ≤ l) :
    H.gridCorner σ (H.gridCorner σ c i₀ j₀) i j = H.gridCorner σ c (i + i₀) (j + j₀) := by
  have h₀ : H.gridCorner σ (H.gridCorner σ c i₀ j₀) 0 j = H.gridCorner σ c i₀ (j + j₀) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [gridCorner_zero_succ, ih (by omega), show j + 1 + j₀ = j + j₀ + 1 by omega,
        h.gridCorner_succ_right hσ hi (by omega)]
  rw [H.gridCorner_add_left, ← h₀, ← H.gridCorner_add_left, add_zero]

/-- **The half turn of a grid**: the grid explored from the opposite of its last corner. -/
theorem gridCorner_opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ l) :
    H.gridCorner σ (H.gridCorner σ c k l).opposite i j =
      (H.gridCorner σ c (k - i) (l - j)).opposite := by
  have h₁ : (H.betaStep σ ^ j) (H.gridCorner σ c k (l - j)) = H.gridCorner σ c k l := by
    have := h.gridCorner_gridCorner hσ 0 (i₀ := k) (j₀ := l - j) (j := j) le_rfl (by omega)
    rwa [gridCorner_zero_left, zero_add, Nat.add_sub_cancel' hj] at this
  have h₂ : (H.alphaStep ^ i) (H.gridCorner σ c (k - i) (l - j)) =
      H.gridCorner σ c k (l - j) := by
    rw [← gridCorner_add_left, Nat.add_sub_cancel' hi]
  rw [← add_zero i, gridCorner_add_left, gridCorner_zero_left, ← h₁,
    betaStep_pow_opposite_betaStep_pow, ← h₂, alphaStep_pow_opposite_alphaStep_pow, add_zero]

/-- **The reflection of a grid**: the grid explored from across the `β`-curve at the end of its
first row. -/
theorem gridCorner_crossBeta (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ l) :
    H.gridCorner σ (H.gridCorner σ c k 0).crossBeta i j =
      (H.gridCorner σ c (k - i) j).crossBeta := by
  have h₁ : (H.betaStep σ ^ j) (H.gridCorner σ c k 0) = H.gridCorner σ c k j := by
    have := h.gridCorner_gridCorner hσ 0 (i₀ := k) (j₀ := 0) (j := j) le_rfl (by omega)
    rwa [gridCorner_zero_left, zero_add, add_zero] at this
  have h₂ : (H.alphaStep ^ i) (H.gridCorner σ c (k - i) j) = H.gridCorner σ c k j := by
    rw [← gridCorner_add_left, Nat.add_sub_cancel' hi]
  rw [← add_zero i, gridCorner_add_left, gridCorner_zero_left, betaStep_pow_crossBeta, h₁, ← h₂,
    alphaStep_pow_crossBeta_alphaStep_pow, add_zero]

/-- The points of a column of the grid lie on one `β`-curve. -/
theorem beta_point_gridCorner (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ l) :
    H.beta (H.gridCorner σ c i j).point = H.beta (H.gridCorner σ c i 0).point := by
  induction j with
  | zero => rfl
  | succ j ih => rw [h.gridCorner_succ_right hσ hi hj, beta_point_betaStep, ih (by omega)]

/-- The quadrant across the `α`-curve is in the region before the last `β`-step. -/
theorem regionAt_crossAlpha_gridCorner_succ (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    {i j : ℕ} (hi : i ≤ k) (hj : j < l) :
    H.regionAt (H.gridCorner σ c i (j + 1)).crossAlpha = H.regionAt (H.gridCorner σ c i j) := by
  rw [h.gridCorner_succ_right hσ hi hj, hσ.regionAt_crossAlpha_betaStep]

/-- The opposite quadrant is in the region before the last step along each curve. -/
theorem regionAt_opposite_gridCorner_succ (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    {i j : ℕ} (hi : i < k) (hj : j < l) :
    H.regionAt (H.gridCorner σ c (i + 1) (j + 1)).opposite = H.regionAt (H.gridCorner σ c i j) := by
  rw [gridCorner_succ_left, regionAt_opposite_alphaStep,
    h.regionAt_crossAlpha_gridCorner_succ hσ hi.le hj]

end IsQuadGrid

/-! ### The domain of a grid of squares and bigons -/

variable (H) in
/-- The region of the quadrant `c`, counted twice if it is a bigon. -/
def quadCell (c : Corner Point) : Region → ℤ :=
  Pi.single (H.regionAt c) (if H.cornerCount (H.regionAt c) = 2 then 2 else 1)

/-- Unfolding `TauCeti.HeegaardRegionSystem.quadCell`. -/
theorem quadCell_def : H.quadCell c =
    Pi.single (H.regionAt c) (if H.cornerCount (H.regionAt c) = 2 then 2 else 1) :=
  (rfl)

/-- The cell at a corner is a nonnegative domain. -/
theorem quadCell_nonneg : 0 ≤ H.quadCell c := by
  rw [quadCell_def]
  exact Pi.single_nonneg.mpr (by split_ifs <;> norm_num)

/-- The cell at a corner covers the region there. -/
theorem one_le_quadCell : 1 ≤ H.quadCell c (H.regionAt c) := by
  rw [quadCell_def, Pi.single_eq_same]
  split_ifs <;> norm_num

/-- The cell at a corner only depends on the region there. -/
theorem quadCell_congr {d : Corner Point} (h : H.regionAt d = H.regionAt c) :
    H.quadCell d = H.quadCell c := by
  rw [quadCell_def, quadCell_def, h]

/-- A positive quadrant of a square or a bigon starts a grid with one cell, whose domain has the
boundary of a rectangle. -/
private theorem alphaArcBoundary_alphaBoundary_quadCell_of_isPositive [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) (hc : c.IsPositive) :
    H.alphaArcBoundary (H.alphaBoundary (H.quadCell c)) =
      Pi.single (H.alphaStep c).point 1 + Pi.single (H.betaStep σ c).point 1 -
        (Pi.single c.point 1 + Pi.single (H.alphaStep (H.betaStep σ c)).point 1) := by
  rcases h with h | h
  · have e : (H.betaStep σ c).point = (H.alphaStep c).point := by
      simpa using (congrArg Corner.point (hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h)).symm
    have e' : H.quadCell c = (2 : ℤ) • Pi.single (H.regionAt c) 1 := by
      rw [quadCell_def, ite_eq_left h, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hσ.alphaStep_betaStep_of_cornerCount_eq_two h, e, point_opposite, e', map_zsmul, map_zsmul,
      alphaArcBoundary_alphaBoundary_single_of_cornerCount_eq_two h hc]
    abel
  · have hg : H.IsSquareGrid σ c 1 1 := isSquareGrid_iff.mpr fun i hi j hj => by
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rwa [gridCorner_zero_zero]
    have e : H.quadCell c = H.gridDomain σ c 1 1 := by
      simp [quadCell_def, gridDomain_def, (isSquareAt_iff.mp h).1]
    rw [e, hg.alphaArcBoundary_alphaBoundary_gridDomain hσ hc]
    simp [gridCorner_succ_left, gridCorner_zero_left]

/-- **The corners of a cell.** The boundary of the `α`-part of the boundary of a square or a bigon,
counted twice if it is a bigon. -/
theorem IsQuadAt.alphaArcBoundary_alphaBoundary_quadCell [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) :
    H.alphaArcBoundary (H.alphaBoundary (H.quadCell c)) = (if c.IsPositive then 1 else -1 : ℤ) •
      (Pi.single (H.alphaStep c).point 1 + Pi.single (H.betaStep σ c).point 1 -
        (Pi.single c.point 1 + Pi.single (H.alphaStep (H.betaStep σ c)).point 1)) := by
  split_ifs with hc
  · rw [one_smul, alphaArcBoundary_alphaBoundary_quadCell_of_isPositive hσ h hc]
  · -- Start from the quadrant at the other end of the `α`-arc.
    have hr : H.regionAt (H.alphaStep c).crossBeta = H.regionAt c :=
      H.regionAt_crossBeta_alphaStep c
    have hβ : H.betaStep σ (H.alphaStep c).crossBeta =
        (H.alphaStep (H.betaStep σ c)).crossBeta := by
      rw [betaStep_crossBeta, h.betaStep_alphaStep hσ]
    have hd : H.IsQuadAt σ (H.alphaStep c).crossBeta := by
      refine h.imp (fun h => by rwa [hr]) fun h => isSquareAt_iff.mpr ⟨?_, ?_⟩
      · rw [hr, (isSquareAt_iff.mp h).1]
      · rw [alphaStep_crossBeta_alphaStep, crossBeta_crossBeta, hβ, crossAlpha_crossBeta,
          ← h.betaStep_alphaStep hσ]
        intro e
        exact h.betaStep_alphaStep_ne_opposite (by rw [← opposite_opposite (H.betaStep σ _), ← e])
    rw [← quadCell_congr hr, alphaArcBoundary_alphaBoundary_quadCell_of_isPositive hσ hd (by simpa),
      hβ, alphaStep_crossBeta_alphaStep, alphaStep_crossBeta_alphaStep]
    simp only [point_crossBeta]
    abel

variable (H σ) in
/-- The domain covered by the `k × l` grid explored from the corner `c`, in which the bigons are
counted twice. -/
def quadDomain (c : Corner Point) (k l : ℕ) : Region → ℤ :=
  ∑ i ∈ range k, ∑ j ∈ range l, H.quadCell (H.gridCorner σ c i j)

/-- Unfolding `TauCeti.HeegaardRegionSystem.quadDomain`. -/
theorem quadDomain_def : H.quadDomain σ c k l =
    ∑ i ∈ range k, ∑ j ∈ range l, H.quadCell (H.gridCorner σ c i j) :=
  (rfl)

/-- The multiplicity of the domain of a grid at a region. -/
theorem quadDomain_apply (r : Region) : H.quadDomain σ c k l r =
    ∑ i ∈ range k, ∑ j ∈ range l, H.quadCell (H.gridCorner σ c i j) r := by
  simp [quadDomain_def, Finset.sum_apply]

/-- The domain of a grid vanishes outside the regions of the grid. -/
theorem exists_regionAt_eq_of_quadDomain_ne_zero {r : Region} (h : H.quadDomain σ c k l r ≠ 0) :
    ∃ i < k, ∃ j < l, H.regionAt (H.gridCorner σ c i j) = r := by
  contrapose! h
  rw [quadDomain_apply]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [quadCell_def, Pi.single_eq_of_ne (h i (mem_range.mp hi) j (mem_range.mp hj)).symm]

/-- The domain of a grid is nonnegative. -/
theorem quadDomain_nonneg : 0 ≤ H.quadDomain σ c k l := by
  rw [quadDomain_def]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => quadCell_nonneg

/-- The domain of a grid is at least each of its cells. -/
theorem quadCell_le_quadDomain {i j : ℕ} (hi : i < k) (hj : j < l) :
    H.quadCell (H.gridCorner σ c i j) ≤ H.quadDomain σ c k l := by
  rw [quadDomain_def]
  exact (single_le_sum (f := fun j => H.quadCell (H.gridCorner σ c i j))
    (fun _ _ => quadCell_nonneg) (mem_range.mpr hj)).trans
      (single_le_sum (f := fun i => ∑ j ∈ range l, H.quadCell (H.gridCorner σ c i j))
        (fun _ _ => sum_nonneg fun _ _ => quadCell_nonneg) (mem_range.mpr hi))

/-- The domain of a grid covers the cells of the grid. -/
theorem one_le_quadDomain {i j : ℕ} (hi : i < k) (hj : j < l) :
    1 ≤ H.quadDomain σ c k l (H.regionAt (H.gridCorner σ c i j)) :=
  one_le_quadCell.trans (quadCell_le_quadDomain hi hj _)

/-- A grid is cut into two along one of its rows. -/
theorem quadDomain_add_right (l' : ℕ) : H.quadDomain σ c k (l + l') =
    H.quadDomain σ c k l + H.quadDomain σ (H.gridCorner σ c 0 l) k l' := by
  simp only [quadDomain_def, sum_range_add, sum_add_distrib, gridCorner_gridCorner_zero_left,
    add_comm _ l]

namespace IsQuadGrid

/-- A part of a grid of squares and bigons. -/
theorem mono (h : H.IsQuadGrid σ c k l) {k' l' : ℕ} (hk : k' ≤ k) (hl : l' ≤ l) :
    H.IsQuadGrid σ c k' l' :=
  fun i hi j hj => h i (hi.trans_le hk) j (hj.trans_le hl)

/-- The part of a grid of squares and bigons after some of its rows. -/
theorem gridCorner_zero (h : H.IsQuadGrid σ c k l) {j l' : ℕ} (hj : j + l' ≤ l) :
    H.IsQuadGrid σ (H.gridCorner σ c 0 j) k l' := fun i hi j' hj' => by
  rw [gridCorner_gridCorner_zero_left]
  exact h i hi _ (by omega)

/-- Two grids of squares and bigons which are juxtaposed along an `α`-curve. -/
theorem add_right (h : H.IsQuadGrid σ c k l) {l' : ℕ}
    (h' : H.IsQuadGrid σ (H.gridCorner σ c 0 l) k l') : H.IsQuadGrid σ c k (l + l') := by
  intro i hi j hj
  rcases lt_or_ge j l with hj' | hj'
  · exact h i hi j hj'
  · have := h' i hi (j - l) (by omega)
    rwa [gridCorner_gridCorner_zero_left, Nat.sub_add_cancel hj'] at this

/-- Two grids of squares and bigons which are juxtaposed along a `β`-curve. -/
theorem add_left (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {k' : ℕ}
    (h' : H.IsQuadGrid σ (H.gridCorner σ c k 0) k' l) : H.IsQuadGrid σ c (k + k') l := by
  intro i hi j hj
  rcases lt_or_ge i k with hi' | hi'
  · exact h i hi' j hj
  · have := h' (i - k) (by omega) j hj
    rwa [h.gridCorner_gridCorner hσ _ le_rfl hj.le, Nat.sub_add_cancel hi'] at this

/-- A grid is cut into two along one of its columns. -/
theorem quadDomain_add_left (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) (k' : ℕ) :
    H.quadDomain σ c (k + k') l =
      H.quadDomain σ c k l + H.quadDomain σ (H.gridCorner σ c k 0) k' l := by
  simp only [quadDomain_def, sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [h.gridCorner_gridCorner hσ _ le_rfl (mem_range.mp hj).le, add_zero, add_comm]

/-- **The corners of a grid.** The boundary of the `α`-part of the boundary of the domain of a grid
of squares and bigons is supported at the corners of the grid. -/
theorem alphaArcBoundary_alphaBoundary_quadDomain [DecidableEq Point] (hσ : H.IsCrossingSign σ)
    (h : H.IsQuadGrid σ c k l) : H.alphaArcBoundary (H.alphaBoundary (H.quadDomain σ c k l)) =
      (if c.IsPositive then 1 else -1 : ℤ) •
        (Pi.single (H.gridCorner σ c k 0).point 1 + Pi.single (H.gridCorner σ c 0 l).point 1 -
          (Pi.single c.point 1 + Pi.single (H.gridCorner σ c k l).point 1)) := by
  have key : ∀ i ∈ range k, ∀ j ∈ range l,
      H.alphaArcBoundary (H.alphaBoundary (H.quadCell (H.gridCorner σ c i j))) =
        (if c.IsPositive then 1 else -1 : ℤ) •
          (Pi.single (H.gridCorner σ c (i + 1) j).point 1 +
            Pi.single (H.gridCorner σ c i (j + 1)).point 1 -
            (Pi.single (H.gridCorner σ c i j).point 1 +
              Pi.single (H.gridCorner σ c (i + 1) (j + 1)).point 1)) := fun i hi j hj => by
    rw [mem_range] at hi hj
    rw [(h i hi j hj).alphaArcBoundary_alphaBoundary_quadCell hσ]
    simp only [isPositive_gridCorner]
    rw [← h.gridCorner_succ_right hσ hi.le hj, gridCorner_succ_left, gridCorner_succ_left]
  have tele (f : ℕ → ℕ → Point → ℤ) : ∑ i ∈ range k, ∑ j ∈ range l,
      (f (i + 1) j + f i (j + 1) - (f i j + f (i + 1) (j + 1))) =
        f k 0 + f 0 l - (f 0 0 + f k l) := by
    rw [show f k 0 + f 0 l - (f 0 0 + f k l) = -(f 0 0 - f k 0 - f 0 l + f k l) by abel,
      ← sum_range_sum_range_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by abel
  simp only [quadDomain_def, map_sum]
  rw [sum_congr rfl fun i hi => sum_congr rfl (key i hi)]
  simp only [← smul_sum]
  rw [tele fun i j => Pi.single (H.gridCorner σ c i j).point 1, gridCorner_zero_zero]

/-- The regions of a grid, in the order of the grid explored from the opposite of its last
corner. -/
theorem regionAt_gridCorner_opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    {i j : ℕ} (hi : i < k) (hj : j < l) :
    H.regionAt (H.gridCorner σ (H.gridCorner σ c k l).opposite i j) =
      H.regionAt (H.gridCorner σ c (k - 1 - i) (l - 1 - j)) := by
  rw [h.gridCorner_opposite hσ hi.le hj.le, show k - i = k - 1 - i + 1 by omega,
    show l - j = l - 1 - j + 1 by omega,
    h.regionAt_opposite_gridCorner_succ hσ (by omega) (by omega)]

/-- The domain of a grid explored from the opposite of its last corner. -/
theorem quadDomain_opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) :
    H.quadDomain σ (H.gridCorner σ c k l).opposite k l = H.quadDomain σ c k l := by
  rw [quadDomain_def, quadDomain_def, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [quadCell_congr (h.regionAt_gridCorner_opposite hσ (by omega) (by omega))]
  congr 2 <;> omega

/-- The domain of a grid explored from across the `β`-curve at the end of its first row. -/
theorem quadDomain_crossBeta (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) :
    H.quadDomain σ (H.gridCorner σ c k 0).crossBeta k l = H.quadDomain σ c k l := by
  rw [quadDomain_def, quadDomain_def, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => quadCell_congr ?_
  rw [mem_range] at hi hj
  rw [h.gridCorner_crossBeta hσ (by omega) hj.le, show k - (k - 1 - i) = i + 1 by omega,
    regionAt_crossBeta_gridCorner_succ]

/-- **A grid with a half turn covers every region an even number of times.** The cell in the middle
of such a grid, if there is one, is a bigon. -/
theorem two_dvd_quadDomain (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    (hc : H.gridCorner σ c k l = c.opposite) (r : Region) : 2 ∣ H.quadDomain σ c k l r := by
  have hturn {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
      H.gridCorner σ c i j = (H.gridCorner σ c (k - i) (l - j)).opposite := by
    rw [← h.gridCorner_opposite hσ hi hj, hc, opposite_opposite]
  have hcell {i j : ℕ} (hi : i < k) (hj : j < l) : H.quadCell (H.gridCorner σ c (k - 1 - i)
      (l - 1 - j)) = H.quadCell (H.gridCorner σ c i j) := by
    rw [← quadCell_congr (h.regionAt_gridCorner_opposite hσ hi hj), hc, opposite_opposite]
  rw [← Nat.cast_ofNat, ← ZMod.intCast_zmod_eq_zero_iff_dvd, quadDomain_apply, ← sum_product',
    Int.cast_sum]
  refine sum_involution (fun p _ => (k - 1 - p.1, l - 1 - p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [hcell hp.1 hp.2, CharTwo.add_self_eq_zero]
  · rintro ⟨i, j⟩ hp h₀ e
    simp only [mem_product, mem_range] at hp
    rw [Prod.mk.injEq] at e
    refine h₀ ?_
    have h₁ := hturn (i := i + 1) (j := j + 1) (by omega) (by omega)
    rw [show k - (i + 1) = i by omega, show l - (j + 1) = j by omega, gridCorner_succ_left,
      h.gridCorner_succ_right hσ hp.1.le hp.2] at h₁
    have h₂ := (isQuadAt_iff.mp (h i hp.1 j hp.2)).resolve_right fun hs =>
      hs.betaStep_alphaStep_ne_opposite ((hs.betaStep_alphaStep hσ).trans h₁)
    rw [quadCell_def, ite_eq_left h₂, Pi.single_apply]
    split_ifs <;> simp; rfl
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp ⊢
    omega
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp
    rw [Prod.mk.injEq]
    omega

end IsQuadGrid

end Quad

/-! ### The strip along an `α`-curve -/

/-- The rows of the second grid which are met by the strip, and the first row, are different. -/
private theorem sum_rows_add_le {g : ℕ → ℤ} (hg : ∀ j, 0 ≤ g j) {d m l h : ℕ} (hhd : h < d)
    (hdm : d ≤ m) (hml : m + h ≤ l) :
    ∑ j ∈ range h, g (j + m) + (∑ j ∈ range h, g (j + (d - h)) + ∑ j ∈ range (m - d), g (j + d)) +
      g 0 ≤ ∑ j ∈ range l, g j := by
  have e (a b : ℕ) : ∑ j ∈ range a, g (j + b) = ∑ j ∈ Ico b (b + a), g j := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun j _ => by rw [add_comm]
  rw [e, e, e, Nat.sub_add_cancel hhd.le, Nat.add_sub_cancel' hdm,
    sum_Ico_consecutive _ (Nat.sub_le d h) hdm, add_comm (∑ j ∈ Ico m _, _),
    sum_Ico_consecutive _ (by omega) (by omega), add_comm, ← sum_insert (by simp; omega)]
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => by simp only [mem_insert, mem_Ico, mem_range] at hj ⊢; omega) fun j _ _ => hg j

variable (H σ) in
/-- The `K × h` grid from the corner at height `l₁` of the first column of the `k₂ × l₂` grid from
`b` ends at `a`, and for all weights of the quadrants it weighs, together with the first row of the
second grid, at most as much as the `k₁ × l₁` grid from `a` and the second grid. -/
private structure IsStrip [Fintype Point] [DecidableEq Region] (a b : Corner Point)
    (k₁ l₁ k₂ l₂ K h : ℕ) : Prop where
  le_width : k₂ ≤ K
  height_pos : 0 < h
  add_height_lt : l₁ + h < l₂
  isQuadGrid : H.IsQuadGrid σ (H.gridCorner σ b 0 l₁) K h
  gridCorner_eq : H.gridCorner σ (H.gridCorner σ b 0 l₁) K h = a
  sum_le : ∀ g : Corner Point → ℤ, (∀ d, 0 ≤ g d) →
    ∑ i ∈ range K, ∑ j ∈ range h, g (H.gridCorner σ (H.gridCorner σ b 0 l₁) i j) +
        ∑ i ∈ range k₂, g (H.gridCorner σ b i 0) ≤
      ∑ i ∈ range k₁, ∑ j ∈ range l₁, g (H.gridCorner σ a i j) +
        ∑ i ∈ range k₂, ∑ j ∈ range l₂, g (H.gridCorner σ b i j)

/-- The strip when the `α`-curve leaves the second grid below the first one. -/
private theorem isStrip_of_lt [Fintype Point] [DecidableEq Region] {k₁ k₂ l₁ d : ℕ}
    {a b : Corner Point} (hl₁ : 0 < l₁) (h₁ : l₁ < d)
    (hb : H.IsQuadGrid σ b k₂ (l₁ + d)) (hbd : H.gridCorner σ b k₂ d = a) :
    H.IsStrip σ a b k₁ l₁ k₂ (l₁ + d) k₂ (d - l₁) := by
  refine ⟨le_rfl, by omega, by omega, fun i hi j hj => ?_, ?_, fun g hg => ?_⟩
  · rw [gridCorner_gridCorner_zero_left]
    exact hb i hi _ (by omega)
  · rw [gridCorner_gridCorner_zero_left, Nat.sub_add_cancel h₁.le, hbd]
  · refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg _) ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [gridCorner_gridCorner_zero_left]
    rw [show ∑ j ∈ range (d - l₁), g (H.gridCorner σ b i (j + l₁)) =
        ∑ j ∈ Ico l₁ d, g (H.gridCorner σ b i j) by
      rw [sum_Ico_eq_sum_range]
      exact sum_congr rfl fun j _ => by rw [add_comm], add_comm,
      ← sum_insert (f := fun j => g (H.gridCorner σ b i j)) (a := 0) (by simp; omega)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => by simp only [mem_insert, mem_Ico, mem_range] at hj ⊢; omega) fun _ _ _ => hg _

/-- The strip when the `α`-curve enters the first grid: it crosses the second grid, then follows the
strip with the two grids exchanged, and crosses the second grid once more. Before the exchange the
second grid is cut off above its first `l₁` rows and below the first grid. -/
private theorem IsStrip.of_exchange [Fintype Point] [DecidableEq Region] (hσ : H.IsCrossingSign σ)
    {k₁ k₂ l₁ d K h : ℕ} {a b : Corner Point} (h₁ : d < l₁) (hb : H.IsQuadGrid σ b k₂ (l₁ + d))
    (hbd : H.gridCorner σ b k₂ d = a) (hr : H.gridCorner σ a 0 (l₁ - d) = H.gridCorner σ b k₂ l₁)
    (hS : H.IsStrip σ (H.gridCorner σ b 0 d) a k₂ (l₁ - d) k₁ l₁ K h) :
    H.IsStrip σ a b k₁ l₁ k₂ (l₁ + d) (k₂ + (K + k₂)) h := by
  obtain ⟨-, hh, hhl, hQ', hend, hsum⟩ := hS
  rw [hr] at hQ' hend hsum
  -- The three parts of the strip.
  have p₁ (i j : ℕ) : H.gridCorner σ (H.gridCorner σ b 0 l₁) i j = H.gridCorner σ b i (j + l₁) :=
    H.gridCorner_gridCorner_zero_left σ b i l₁ j
  have p₂ (i : ℕ) {j : ℕ} (hj : j ≤ h) : H.gridCorner σ (H.gridCorner σ b 0 l₁) (k₂ + i) j =
      H.gridCorner σ (H.gridCorner σ b k₂ l₁) i j := by
    rw [p₁, hb.gridCorner_gridCorner hσ i le_rfl (by omega), add_comm]
  have p₃ (i : ℕ) {j : ℕ} (hj : j ≤ h) :
      H.gridCorner σ (H.gridCorner σ b 0 l₁) (k₂ + (K + i)) j =
        H.gridCorner σ b i (j + (d - h)) := by
    have h₂ : H.gridCorner σ (H.gridCorner σ b k₂ l₁) K j = H.gridCorner σ b 0 (j + (d - h)) := by
      have h₃ := hQ'.gridCorner_gridCorner hσ 0 (i₀ := K) (j₀ := j) (j := h - j) le_rfl (by omega)
      rw [zero_add, Nat.sub_add_cancel hj, hend, gridCorner_zero_left] at h₃
      have h₄ := H.gridCorner_gridCorner_zero_left σ b 0 (j + (d - h)) (h - j)
      rw [show h - j + (j + (d - h)) = d by omega, gridCorner_zero_left] at h₄
      exact (H.betaStep σ ^ (h - j)).injective (h₃.trans h₄.symm)
    rw [p₂ _ hj, add_comm K i, gridCorner_add_left, h₂, ← gridCorner_add_left, add_zero]
  refine ⟨by omega, hh, by omega, fun i hi j hj => ?_, ?_, fun g hg => ?_⟩
  · rcases lt_or_ge i k₂ with h₂ | h₂
    · rw [p₁]
      exact hb i h₂ _ (by omega)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₂
    rcases lt_or_ge i K with h₃ | h₃
    · rw [p₂ _ hj.le]
      exact hQ' i h₃ j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₃
    rw [p₃ _ hj.le]
    exact hb i (by omega) _ (by omega)
  · rw [p₃ _ le_rfl, Nat.add_sub_cancel' (by omega), hbd]
  · have hs := hsum g hg
    have e₂ : ∑ i ∈ range K, ∑ j ∈ range h, g (H.gridCorner σ (H.gridCorner σ b 0 l₁) (k₂ + i) j) =
        ∑ i ∈ range K, ∑ j ∈ range h, g (H.gridCorner σ (H.gridCorner σ b k₂ l₁) i j) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [p₂ _ (mem_range.mp hj).le]
    have e₃ : ∑ i ∈ range k₂, ∑ j ∈ range h,
        g (H.gridCorner σ (H.gridCorner σ b 0 l₁) (k₂ + (K + i)) j) =
          ∑ i ∈ range k₂, ∑ j ∈ range h, g (H.gridCorner σ b i (j + (d - h))) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [p₃ _ (mem_range.mp hj).le]
    rw [sum_range_add, sum_range_add, e₂, e₃]
    simp only [gridCorner_gridCorner_zero_left] at hs ⊢
    have hrows := sum_le_sum fun i (_ : i ∈ range k₂) =>
      sum_rows_add_le (fun j => hg (H.gridCorner σ b i j)) (d := d) (m := l₁) (l := l₁ + d)
        (h := h) (by omega) h₁.le (by omega)
    simp only [sum_add_distrib] at hrows
    have h₀ := sum_nonneg fun i (_ : i ∈ range k₁) => hg (H.gridCorner σ a i 0)
    linarith

/-- The form of `TauCeti.HeegaardRegionSystem.exists_strip` for weights of the quadrants. -/
private theorem exists_isStrip [Fintype Point] [DecidableEq Region] (hσ : H.IsCrossingSign σ)
    {k₁ k₂ l₁ l₂ : ℕ} {a b : Corner Point} (hl : l₁ < l₂) (hl₁ : 0 < l₁)
    (ha : H.IsQuadGrid σ a k₁ l₁) (hb : H.IsQuadGrid σ b k₂ l₂) (hab : H.gridCorner σ a k₁ 0 = b)
    (hba : H.gridCorner σ b k₂ l₂ = H.gridCorner σ a 0 l₁)
    (hne : ∀ m, (H.alphaStep ^ m) (H.gridCorner σ b 0 l₁) ≠ a) :
    ∃ K h, H.IsStrip σ a b k₁ l₁ k₂ l₂ K h := by
  induction l₁ using Nat.strong_induction_on generalizing k₁ k₂ l₂ a b with
  | _ l₁ ih =>
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ l₂ = l₁ + d := ⟨l₂ - l₁, by omega, by omega⟩
  -- The first grid starts on the last column of the second one, at height `d`.
  have hbd : H.gridCorner σ b k₂ d = a := by
    have h := hb.gridCorner_gridCorner hσ 0 (i₀ := k₂) (j₀ := d) (j := l₁) le_rfl le_rfl
    rw [zero_add, hba, gridCorner_zero_left, gridCorner_zero_left] at h
    exact (H.betaStep σ ^ l₁).injective h
  rcases Nat.lt_trichotomy l₁ d with h₁ | rfl | h₁
  · exact ⟨_, _, isStrip_of_lt hl₁ h₁ hb hbd⟩
  · exact absurd (by rw [← gridCorner_add_left, add_zero, hbd]) (hne k₂)
  · have hr : H.gridCorner σ a 0 (l₁ - d) = H.gridCorner σ b k₂ l₁ := by
      have h := hb.gridCorner_gridCorner hσ 0 (i₀ := k₂) (j₀ := d) (j := l₁ - d) le_rfl (by omega)
      rwa [hbd, zero_add, Nat.sub_add_cancel h₁.le] at h
    have hr' : H.gridCorner σ b k₂ l₁ = (H.alphaStep ^ k₂) (H.gridCorner σ b 0 l₁) := by
      rw [← gridCorner_add_left, add_zero]
    obtain ⟨K, h, hS⟩ := ih (l₁ - d) (by omega) (k₁ := k₂) (k₂ := k₁)
      (l₂ := l₁) (a := H.gridCorner σ b 0 d) (b := a) (by omega) (by omega)
      (fun i hi j hj => by
        rw [gridCorner_gridCorner_zero_left]; exact hb i hi _ (by omega)) ha
      (by rw [gridCorner_gridCorner_zero_left, zero_add, hbd])
      (by
        have h := ha.gridCorner_gridCorner hσ 0 (i₀ := k₁) (j₀ := 0) (j := l₁) le_rfl le_rfl
        rw [hab, zero_add, add_zero] at h
        rw [gridCorner_gridCorner_zero_left, Nat.sub_add_cancel h₁.le, h])
      (fun m e => hne (k₂ + (m + k₂)) (by
        rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hr', ← hr, e,
          ← gridCorner_add_left, add_zero, hbd]))
    exact ⟨_, _, hS.of_exchange hσ h₁ hb hbd hr⟩

/-- **The strip along an `α`-curve through two grids.** Let a `k₁ × l₁` grid from `a` and a higher
`k₂ × l₂` grid from `b` be juxtaposed along the `β`-curve of `b`, and let the last corner of the
second grid be the end of the first column of the first one. Follow the `α`-curve along the top of
the first grid from the corner `r` where it enters the second one. If it does not lead to `a`, then
some `K × h` grid from `r` ends at `a`. This grid uses no place of the two grids twice, and it does
not use the first row of the second grid. -/
theorem exists_strip [Fintype Point] [DecidableEq Region] (hσ : H.IsCrossingSign σ)
    {k₁ k₂ l₁ l₂ : ℕ} {a b : Corner Point} (hl : l₁ < l₂) (hl₁ : 0 < l₁)
    (ha : H.IsQuadGrid σ a k₁ l₁) (hb : H.IsQuadGrid σ b k₂ l₂) (hab : H.gridCorner σ a k₁ 0 = b)
    (hba : H.gridCorner σ b k₂ l₂ = H.gridCorner σ a 0 l₁)
    (hne : ∀ m, (H.alphaStep ^ m) (H.gridCorner σ b 0 l₁) ≠ a) :
    ∃ K h, k₂ ≤ K ∧ 0 < h ∧ H.IsQuadGrid σ (H.gridCorner σ b 0 l₁) K h ∧
      H.gridCorner σ (H.gridCorner σ b 0 l₁) K h = a ∧
      H.quadDomain σ (H.gridCorner σ b 0 l₁) K h + H.quadDomain σ b k₂ 1 ≤
        H.quadDomain σ a k₁ l₁ + H.quadDomain σ b k₂ l₂ := by
  obtain ⟨K, h, hS⟩ := exists_isStrip hσ hl hl₁ ha hb hab hba hne
  refine ⟨K, h, hS.le_width, hS.height_pos, hS.isQuadGrid, hS.gridCorner_eq, fun s => ?_⟩
  simpa [quadDomain_apply] using hS.sum_le (fun d => H.quadCell d s) fun d => quadCell_nonneg s

end HeegaardRegionSystem

end TauCeti
