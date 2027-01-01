/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Rectangle
import TauCeti.Algebra.BigOperators.Finset.Range
import Mathlib.Algebra.CharP.Two

/-!
# Grids of squares and bigons in a Heegaard diagram

Write `F(i, j)` for the corner reached from a corner `c` of a Heegaard diagram by `j` steps along
the `β`-curves and `i` steps along the `α`-curves (`TauCeti.HeegaardRegionSystem.gridCorner`). In a
grid of squares the two kinds of steps commute. They also commute at a region with two corners, a
bigon: there the two steps lead to the quadrant opposite the one where they start. This file studies
the grids made of squares and bigons (`TauCeti.HeegaardRegionSystem.IsQuadGrid`, defined in
`TauCeti.LowDimTopology.Heegaard.Rectangle`), such as all grids without basepoints in a nice diagram
whose regions without basepoints have connected boundary.

**Bigons as grids.** Both the embedded rectangles and the embedded bigons of a nice diagram are
covered by such grids. A rectangle is covered once. An embedded bigon is covered twice, by a grid
with `F(k, l)` opposite `F(0, 0)`: the grid then has a half turn, and its middle cell is the bigon
region. To treat the two cases alike, the domain of a grid
(`TauCeti.HeegaardRegionSystem.quadDomain`, also defined there) counts the bigon regions twice. With
this convention the boundary of the `α`-part of its boundary is always given by the four corners of
the grid, with alternating signs, as for a rectangle
(`TauCeti.HeegaardRegionSystem.IsQuadGrid.alphaArcBoundary_alphaBoundary_quadDomain`), and a grid
with a half turn covers every region an even number of times.

**Strips.** Let two grids be juxtaposed along a `β`-curve, the second one being higher, so that the
`α`-curve along the top of the first one enters the second one. If the two grids share their other
`β`-side too, this `α`-curve may run through both of them several times. If it does not return to
the first corner of the first grid, there is still a grid along it which ends at this corner, and
the domain of this grid, together with that of the first row of the second grid, is at most the sum
of the domains of the two grids (`TauCeti.HeegaardRegionSystem.exists_strip`). Informally, the
regions between the curve and the sides of the two grids use no place of the grids twice.

## Main results

* `TauCeti.HeegaardRegionSystem.IsQuadGrid.gridCorner_gridCorner`: a grid explored from one of its
  corners.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.gridCorner_opposite`,
  `TauCeti.HeegaardRegionSystem.IsQuadGrid.gridCorner_crossBeta`: the half turn and the reflection
  of a grid.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.opposite`: the grid explored from the opposite of its
  last corner consists of squares and bigons too.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.gridCorner_eq_opposite`,
  `TauCeti.HeegaardRegionSystem.IsQuadGrid.quadCell_gridCorner_sub`: the symmetry of the corners and
  of the cells of a grid with a half turn.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.two_dvd_quadDomain`: a grid with a half turn covers every
  region an even number of times.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.exists_quadDomain_eq_two_smul`: a grid with a half turn,
  from a point of a generator `x`, covers twice a domain whose corners are those of a domain between
  `x` and some generator, in the direction given by the sign of the first corner.
* `TauCeti.HeegaardRegionSystem.exists_strip`: the strip along an `α`-curve through two grids, and
  the bound of its domain by those of the two grids.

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

/-! ### Half turns and reflections of grids of squares and bigons -/

section Quad

variable [Fintype Point] [DecidableEq Region]

namespace IsQuadGrid

/-- The steps along a column of the grid, from one of its corners. -/
theorem betaStep_pow_gridCorner (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i₀ j₀ j : ℕ}
    (hi : i₀ ≤ k) (hj : j + j₀ ≤ l) :
    (H.betaStep σ ^ j) (H.gridCorner σ c i₀ j₀) = H.gridCorner σ c i₀ (j + j₀) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), show j + 1 + j₀ = j + j₀ + 1 by omega,
      h.gridCorner_succ_right hσ hi (by omega)]

/-- Exploring the grid from one of its corners. -/
theorem gridCorner_gridCorner (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i₀ j₀ : ℕ}
    (i : ℕ) {j : ℕ} (hi : i₀ ≤ k) (hj : j + j₀ ≤ l) :
    H.gridCorner σ (H.gridCorner σ c i₀ j₀) i j = H.gridCorner σ c (i + i₀) (j + j₀) := by
  rw [H.gridCorner_add_left, ← h.betaStep_pow_gridCorner hσ hi hj, ← gridCorner_zero_left,
    ← H.gridCorner_add_left, add_zero]

/-- **The half turn of a grid**: the grid explored from the opposite of its last corner. -/
theorem gridCorner_opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ l) :
    H.gridCorner σ (H.gridCorner σ c k l).opposite i j =
      (H.gridCorner σ c (k - i) (l - j)).opposite := by
  have h₁ : (H.betaStep σ ^ j) (H.gridCorner σ c k (l - j)) = H.gridCorner σ c k l := by
    rw [h.betaStep_pow_gridCorner hσ le_rfl (by omega), Nat.add_sub_cancel' hj]
  have h₂ : (H.alphaStep ^ i) (H.gridCorner σ c (k - i) (l - j)) =
      H.gridCorner σ c k (l - j) := by
    rw [← gridCorner_add_left, Nat.add_sub_cancel' hi]
  rw [← add_zero i, gridCorner_add_left, gridCorner_zero_left, ← h₁,
    betaStep_pow_opposite_betaStep_pow, ← h₂, alphaStep_pow_opposite_alphaStep_pow, add_zero]

/-- In a grid with a half turn, whose last corner is opposite its first one, each corner is opposite
the one at the same place counted from the end. -/
theorem gridCorner_eq_opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    (hc : H.gridCorner σ c k l = c.opposite) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    H.gridCorner σ c i j = (H.gridCorner σ c (k - i) (l - j)).opposite := by
  rw [← h.gridCorner_opposite hσ hi hj, hc, opposite_opposite]

/-- The grid explored from the opposite of the last corner of a grid of squares and bigons consists
of squares and bigons. -/
theorem opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) :
    H.IsQuadGrid σ (H.gridCorner σ c k l).opposite k l := isQuadGrid_iff.mpr fun i hi j hj => by
  rw [h.gridCorner_opposite hσ hi.le hj.le, show k - i = k - 1 - i + 1 by omega,
    show l - j = l - 1 - j + 1 by omega, h.gridCorner_succ_right hσ (by omega) (by omega),
    gridCorner_succ_left]
  exact (isQuadGrid_iff.mp h _ (by omega) _ (by omega)).opposite_betaStep_alphaStep hσ

/-- **The reflection of a grid**: the grid explored from across the `β`-curve at the end of its
first row. -/
theorem gridCorner_crossBeta (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ l) :
    H.gridCorner σ (H.gridCorner σ c k 0).crossBeta i j =
      (H.gridCorner σ c (k - i) j).crossBeta := by
  have h₁ : (H.betaStep σ ^ j) (H.gridCorner σ c k 0) = H.gridCorner σ c k j := by
    rw [h.betaStep_pow_gridCorner hσ le_rfl (by omega), add_zero]
  have h₂ : (H.alphaStep ^ i) (H.gridCorner σ c (k - i) j) = H.gridCorner σ c k j := by
    rw [← gridCorner_add_left, Nat.add_sub_cancel' hi]
  rw [← add_zero i, gridCorner_add_left, gridCorner_zero_left, betaStep_pow_crossBeta, h₁, ← h₂,
    alphaStep_pow_crossBeta_alphaStep_pow, add_zero]

/-- The last corner of a grid is the end of its last column. -/
theorem gridCorner_gridCorner_zero (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) :
    H.gridCorner σ (H.gridCorner σ c k 0) 0 l = H.gridCorner σ c k l := by
  rw [h.gridCorner_gridCorner hσ 0 le_rfl le_rfl, zero_add, add_zero]

/-- The last corner of a grid juxtaposed to a grid at the end of its first row is on the `α`-curve
of the last corner of the grid. -/
theorem alpha_point_gridCorner_gridCorner (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    (k' : ℕ) : H.alpha (H.gridCorner σ (H.gridCorner σ c k 0) k' l).point =
      H.alpha (H.gridCorner σ c k l).point := by
  rw [alpha_point_gridCorner, h.gridCorner_gridCorner_zero hσ]

end IsQuadGrid

/-! ### Cutting and turning the domain of a grid -/

/-- A grid is cut into two along one of its rows. -/
theorem quadDomain_add_right (l' : ℕ) : H.quadDomain σ c k (l + l') =
    H.quadDomain σ c k l + H.quadDomain σ (H.gridCorner σ c 0 l) k l' := by
  simp only [quadDomain_def, sum_range_add, sum_add_distrib, gridCorner_gridCorner_zero_left,
    add_comm _ l]

namespace IsQuadGrid

/-- A part of a grid of squares and bigons. -/
theorem mono (h : H.IsQuadGrid σ c k l) {k' l' : ℕ} (hk : k' ≤ k) (hl : l' ≤ l) :
    H.IsQuadGrid σ c k' l' :=
  isQuadGrid_iff.mpr fun i hi j hj => isQuadGrid_iff.mp h i (hi.trans_le hk) j (hj.trans_le hl)

/-- The part of a grid of squares and bigons after some of its rows. -/
theorem gridCorner_zero (h : H.IsQuadGrid σ c k l) {j l' : ℕ} (hj : j + l' ≤ l) :
    H.IsQuadGrid σ (H.gridCorner σ c 0 j) k l' := isQuadGrid_iff.mpr fun i hi j' hj' => by
  rw [gridCorner_gridCorner_zero_left]
  exact isQuadGrid_iff.mp h i hi _ (by omega)

/-- Two grids of squares and bigons which are juxtaposed along an `α`-curve. -/
theorem add_right (h : H.IsQuadGrid σ c k l) {l' : ℕ}
    (h' : H.IsQuadGrid σ (H.gridCorner σ c 0 l) k l') : H.IsQuadGrid σ c k (l + l') := by
  refine isQuadGrid_iff.mpr fun i hi j hj => ?_
  rcases lt_or_ge j l with hj' | hj'
  · exact isQuadGrid_iff.mp h i hi j hj'
  · have := isQuadGrid_iff.mp h' i hi (j - l) (by omega)
    rwa [gridCorner_gridCorner_zero_left, Nat.sub_add_cancel hj'] at this

/-- Two grids of squares and bigons which are juxtaposed along a `β`-curve. -/
theorem add_left (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {k' : ℕ}
    (h' : H.IsQuadGrid σ (H.gridCorner σ c k 0) k' l) : H.IsQuadGrid σ c (k + k') l := by
  refine isQuadGrid_iff.mpr fun i hi j hj => ?_
  rcases lt_or_ge i k with hi' | hi'
  · exact isQuadGrid_iff.mp h i hi' j hj
  · have := isQuadGrid_iff.mp h' (i - k) (by omega) j hj
    rwa [h.gridCorner_gridCorner hσ _ le_rfl hj.le, Nat.sub_add_cancel hi'] at this

/-- A grid is cut into two along one of its columns. -/
theorem quadDomain_add_left (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) (k' : ℕ) :
    H.quadDomain σ c (k + k') l =
      H.quadDomain σ c k l + H.quadDomain σ (H.gridCorner σ c k 0) k' l := by
  simp only [quadDomain_def, sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [h.gridCorner_gridCorner hσ _ le_rfl (mem_range.mp hj).le, add_zero, add_comm]

/-- The regions of a grid, in the order of the grid explored from the opposite of its last
corner. -/
theorem regionAt_gridCorner_opposite (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    {i j : ℕ} (hi : i < k) (hj : j < l) :
    H.regionAt (H.gridCorner σ (H.gridCorner σ c k l).opposite i j) =
      H.regionAt (H.gridCorner σ c (k - 1 - i) (l - 1 - j)) := by
  rw [h.gridCorner_opposite hσ hi.le hj.le, show k - i = k - 1 - i + 1 by omega,
    show l - j = l - 1 - j + 1 by omega,
    h.regionAt_opposite_gridCorner_succ hσ (by omega) (by omega)]

/-- In a grid with a half turn, each cell is equal to the one at the same place counted from the
end. -/
theorem quadCell_gridCorner_sub (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    (hc : H.gridCorner σ c k l = c.opposite) {i j : ℕ} (hi : i < k) (hj : j < l) :
    H.quadCell (H.gridCorner σ c (k - 1 - i) (l - 1 - j)) = H.quadCell (H.gridCorner σ c i j) := by
  rw [← quadCell_congr (h.regionAt_gridCorner_opposite hσ hi hj), hc, opposite_opposite]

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
  rw [← Nat.cast_ofNat, ← ZMod.intCast_zmod_eq_zero_iff_dvd, quadDomain_apply, ← sum_product',
    Int.cast_sum]
  refine sum_involution (fun p _ => (k - 1 - p.1, l - 1 - p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [h.quadCell_gridCorner_sub hσ hc hp.1 hp.2, CharTwo.add_self_eq_zero]
  · rintro ⟨i, j⟩ hp h₀ e
    simp only [mem_product, mem_range] at hp
    rw [Prod.mk.injEq] at e
    refine h₀ ?_
    have h₁ := h.gridCorner_eq_opposite hσ hc (i := i + 1) (j := j + 1) (by omega) (by omega)
    rw [show k - (i + 1) = i by omega, show l - (j + 1) = j by omega, gridCorner_succ_left,
      h.gridCorner_succ_right hσ hp.1.le hp.2] at h₁
    have h₂ := (isQuadAt_iff.mp (isQuadGrid_iff.mp h i hp.1 j hp.2)).resolve_right fun hs =>
      hs.betaStep_alphaStep_ne_opposite ((hs.betaStep_alphaStep hσ).trans h₁)
    rw [quadCell_of_cornerCount_eq_two h₂, Pi.single_apply]
    split_ifs <;> simp [CharTwo.two_eq_zero]
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp ⊢
    omega
  · rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp
    rw [Prod.mk.injEq]
    omega

/-- A grid with a half turn, explored from a corner `c` at a point of `x`, covers twice a domain `E`
whose corners are those of a domain between `x` and some generator `y`: from `x` to `y` if `c` is
positive, and from `y` to `x` otherwise. -/
theorem exists_quadDomain_eq_two_smul (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    {x : H.Generator} (hs : H.point x (H.alpha c.point) = c.point)
    (hc : H.gridCorner σ c k l = c.opposite) :
    ∃ (E : Region → ℤ) (y : H.Generator), H.quadDomain σ c k l = (2 : ℤ) • E ∧
      H.alphaArcBoundary (H.alphaBoundary E) =
        (if c.IsPositive then 1 else -1 : ℤ) • (H.generatorChain y - H.generatorChain x) := by
  classical
  choose E hE' using h.two_dvd_quadDomain hσ hc
  have hE : H.quadDomain σ c k l = (2 : ℤ) • E :=
    funext fun r => by rw [hE' r, Pi.smul_apply, smul_eq_mul]
  -- The point of `x` moves to the end of the first row, which is also the end of the first column.
  have htop : (H.gridCorner σ c 0 l).point = (H.gridCorner σ c k 0).point := by
    rw [h.gridCorner_eq_opposite hσ hc (Nat.zero_le k) le_rfl, point_opposite, Nat.sub_zero,
      Nat.sub_self]
  have hβ := h.beta_point_gridCorner hσ le_rfl le_rfl
  rw [hc, point_opposite] at hβ
  obtain ⟨y, hy⟩ := H.exists_point_eq_update x (q := (H.gridCorner σ c k 0).point) (by
    rw [alpha_point_gridCorner_zero, ← hβ, ← H.beta_coe x, ← HeegaardIntersectionSystem.point_apply,
      hs])
  have hxy : H.generatorChain y - H.generatorChain x =
      Pi.single (H.gridCorner σ c k 0).point 1 - Pi.single c.point 1 := by
    rw [H.generatorChain_sub_generatorChain_of_point_eq_update hy, alpha_point_gridCorner_zero, hs]
  -- The four corners of the grid are the two moved points, each counted twice.
  have hbd := h.alphaArcBoundary_alphaBoundary_quadDomain hσ
  rw [hc, htop, point_opposite, ← two_zsmul, ← two_zsmul, ← smul_sub, ← hxy] at hbd
  rw [hE, map_zsmul, map_zsmul, smul_comm] at hbd
  exact ⟨E, y, hE, smul_right_injective _ (two_ne_zero (α := ℤ)) hbd⟩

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
  -- The rows of the second grid met by the strip form one interval, not containing the first row.
  have h₁ : ∑ j ∈ range h, g (j + (d - h)) + ∑ j ∈ range (m - d), g (j + d) =
      ∑ j ∈ Ico (d - h) m, g j := by
    rw [e, e, Nat.sub_add_cancel hhd.le, Nat.add_sub_cancel' hdm,
      sum_Ico_consecutive _ (Nat.sub_le d h) hdm]
  have h₂ : ∑ j ∈ range h, g (j + m) + ∑ j ∈ Ico (d - h) m, g j =
      ∑ j ∈ Ico (d - h) (m + h), g j := by
    rw [e, add_comm, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [h₁, h₂]
  exact sum_Ico_add_le_sum_range (fun j _ => hg j) (by omega) hml (by omega)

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
  refine ⟨le_rfl, by omega, by omega, hb.gridCorner_zero (by omega), ?_, fun g hg => ?_⟩
  · rw [gridCorner_gridCorner_zero_left, Nat.sub_add_cancel h₁.le, hbd]
  · refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg _) ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simpa [gridCorner_gridCorner_zero_left] using
      sum_rows_add_le (fun j => hg (H.gridCorner σ b i j)) (h := 0) (d := l₁) (m := d)
        (l := l₁ + d) hl₁ h₁.le (by omega)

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
      have h₃ := hQ'.betaStep_pow_gridCorner hσ (j₀ := j) (j := h - j) le_rfl (by omega)
      rw [Nat.sub_add_cancel hj, hend] at h₃
      have h₄ := H.gridCorner_gridCorner_zero_left σ b 0 (j + (d - h)) (h - j)
      rw [show h - j + (j + (d - h)) = d by omega, gridCorner_zero_left] at h₄
      exact (H.betaStep σ ^ (h - j)).injective (h₃.trans h₄.symm)
    rw [p₂ _ hj, add_comm K i, gridCorner_add_left, h₂, ← gridCorner_add_left, add_zero]
  refine ⟨by omega, hh, by omega, isQuadGrid_iff.mpr fun i hi j hj => ?_, ?_, fun g hg => ?_⟩
  · rcases lt_or_ge i k₂ with h₂ | h₂
    · rw [p₁]
      exact isQuadGrid_iff.mp hb i h₂ _ (by omega)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₂
    rcases lt_or_ge i K with h₃ | h₃
    · rw [p₂ _ hj.le]
      exact isQuadGrid_iff.mp hQ' i h₃ j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₃
    rw [p₃ _ hj.le]
    exact isQuadGrid_iff.mp hb i (by omega) _ (by omega)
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
  have hbd : H.gridCorner σ b k₂ d = a := (H.betaStep σ ^ l₁).injective <| by
    rw [hb.betaStep_pow_gridCorner hσ le_rfl le_rfl, hba, gridCorner_zero_left]
  rcases Nat.lt_trichotomy l₁ d with h₁ | rfl | h₁
  · exact ⟨_, _, isStrip_of_lt hl₁ h₁ hb hbd⟩
  · exact absurd (by rw [← gridCorner_add_left, add_zero, hbd]) (hne k₂)
  · have hr : H.gridCorner σ a 0 (l₁ - d) = H.gridCorner σ b k₂ l₁ := by
      rw [gridCorner_zero_left, ← hbd, hb.betaStep_pow_gridCorner hσ le_rfl (by omega),
        Nat.sub_add_cancel h₁.le]
    have hr' : H.gridCorner σ b k₂ l₁ = (H.alphaStep ^ k₂) (H.gridCorner σ b 0 l₁) := by
      rw [← gridCorner_add_left, add_zero]
    obtain ⟨K, h, hS⟩ := ih (l₁ - d) (by omega) (k₁ := k₂) (k₂ := k₁)
      (l₂ := l₁) (a := H.gridCorner σ b 0 d) (b := a) (by omega) (by omega)
      (hb.gridCorner_zero (by omega)) ha
      (by rw [gridCorner_gridCorner_zero_left, zero_add, hbd])
      (by
        rw [gridCorner_gridCorner_zero_left, Nat.sub_add_cancel h₁.le, gridCorner_zero_left, ← hab,
          ha.betaStep_pow_gridCorner hσ le_rfl le_rfl, add_zero])
      (fun m e => hne (k₂ + (m + k₂)) (by
        rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hr', ← hr, e,
          ← gridCorner_add_left, add_zero, hbd]))
    exact ⟨_, _, hS.of_exchange hσ h₁ hb hbd hr⟩

/-- **The strip along an `α`-curve through two grids.** Let a `k₁ × l₁` grid from `a` and a higher
`k₂ × l₂` grid from `b` be juxtaposed along the `β`-curve of `b`, and let the last corner of the
second grid be the end of the first column of the first one. Follow the `α`-curve along the top of
the first grid from the corner `r` where it enters the second one. If it does not lead to `a`, then
some `K × h` grid from `r`, with `k₂ ≤ K` and `0 < h`, ends at `a`, and its domain together with
that of the first row of the second grid is at most the sum of the domains of the two grids. In
these domains the bigons are counted twice. -/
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
