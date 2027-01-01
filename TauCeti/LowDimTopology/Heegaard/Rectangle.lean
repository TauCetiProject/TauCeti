/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConvexCorners
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
import TauCeti.LowDimTopology.Heegaard.Bigon
import TauCeti.Algebra.BigOperators.Finset.Range
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Empty embedded rectangles in a nice Heegaard diagram

In a nice Heegaard diagram every region without basepoints is a bigon or a square. The hat
differential `TauCeti.HeegaardRegionSystem.hatDifferential` counts nonnegative domains `D` of Maslov
index one avoiding the basepoints. This file proves that the counted domains from a generator `x` to
a generator `y` which differs from `x` on two `α`-curves are exactly the empty embedded rectangles
from `x` to `y` (Sarkar and Wang; Ozsváth, Stipsicz and Szabó). They are thus found by inspecting
the diagram. No admissibility hypothesis is needed.

**Rectangles.** Write `F(i, j)` for the corner reached from a corner `c` by `j` steps along the
`β`-curves and `i` steps along the `α`-curves (`TauCeti.HeegaardRegionSystem.gridCorner`). An empty
embedded rectangle (`TauCeti.HeegaardRegionSystem.IsEmptyRectangle`) is a `k × l` grid of squares
without basepoints whose `(k + 1)(l + 1)` points are distinct, such that `x` uses the points of
`F(0, 0)` and `F(k, l)`, `y` uses those of `F(k, 0)` and `F(0, l)`, the two generators agree
elsewhere, and no other point of the closed rectangle is used by `x`. Its domain
`TauCeti.HeegaardRegionSystem.gridDomain` is the sum of its regions, which are distinct.

**The proof.** In a nice diagram the index estimate is an equality for a counted domain `D` moving
two points, so `D` is made of squares, has a convex corner at each of the four moved points, and
vanishes near the other points of `x` (`TauCeti.LowDimTopology.Heegaard.Nice`).

* *Sweeping out the rectangle.* Start from the quadrant of `D` at a moved point of `x`. The boundary
  of `D` follows the `α`- and the `β`-curve from there to two points of `y`, after `k` and `l`
  steps. At a point which is not a corner of `D`, the multiplicities `D(i, j)` of `D` at the four
  quadrants have alternating sum zero, so by induction
  `D(i, j) + 1 = D(i, 0) + D(0, j)` for `i < k` and `j < l`. In particular all these multiplicities
  are nonzero, so all these regions are squares.
* *The rectangle is embedded.* If two points of the closed grid agree, then two of its corners are
  equal or opposite. Equal corners can be moved back to a corner of the rectangle, where `D` would
  have two quadrants of nonzero multiplicity. Opposite corners would give a half turn of a part of
  the grid, which would fix a point, an arc or a square in its middle
  (`TauCeti.HeegaardRegionSystem.IsSquareGrid.gridCorner_ne_opposite`).
* *The rectangle is `D`.* The rectangle is itself a counted domain, from a generator `x'` to `y`,
  and it is at most `D`. The difference is a nonnegative domain of Maslov index zero, so it is zero.

**The hypothesis on the regions.** Niceness of the incidence data asks for regions with two or four
corners and Euler characteristic one, but the Euler characteristics are supplied by the user. That a
region with four corners is a square and not an annulus with two corners on each boundary circle is
therefore a separate hypothesis: the boundary of every region without basepoints is a single closed
walk, for the given signs of the crossings
(`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`). It holds for the geometric signs of a nice
diagram on a surface.

The counted domains moving one point are the empty embedded bigons, described in
`TauCeti.LowDimTopology.Heegaard.EmptyBigon`. The two proofs share the statements on domains with
convex corners (`TauCeti.LowDimTopology.Heegaard.ConvexCorners`) and on grids of squares.

## Main definitions

* `TauCeti.HeegaardRegionSystem.gridCorner`: the corners of the grid explored from a corner.
* `TauCeti.HeegaardRegionSystem.IsSquareGrid`: the grid consists of squares.
* `TauCeti.HeegaardRegionSystem.IsQuadAt`, `TauCeti.HeegaardRegionSystem.IsQuadGrid`: the region at
  a corner is a square or a bigon, and the grids made of such regions, in which the steps along the
  two curves still commute.
* `TauCeti.HeegaardRegionSystem.gridDomain`: the sum of the regions of the grid.
* `TauCeti.HeegaardRegionSystem.quadCell`, `TauCeti.HeegaardRegionSystem.quadDomain`: the region of
  a cell and the domain of a grid, with the bigons counted twice. On a grid of squares this is
  `TauCeti.HeegaardRegionSystem.gridDomain`.
* `TauCeti.HeegaardRegionSystem.IsEmptyRectangle`: the empty embedded rectangles from `x` to `y`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsEmptyRectangle.gridDomain_mem_hatDomains`: an empty embedded
  rectangle whose regions have Euler characteristic one is counted by the hat differential.
* `TauCeti.HeegaardRegionSystem.IsNice.exists_isEmptyRectangle`: a counted domain moving two points
  is an empty embedded rectangle.
* `TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_iff_exists_isEmptyRectangle`: the resulting
  description of the counted domains moving two points.
* `TauCeti.HeegaardRegionSystem.IsSquareGrid.eq_of_point_eq`: a grid of squares which does not
  return to its first corner, and whose two sides from there do not meet again, is embedded.
* `TauCeti.HeegaardRegionSystem.IsQuadAt.crossBeta_alphaStep`,
  `TauCeti.HeegaardRegionSystem.IsQuadAt.crossAlpha_betaStep`,
  `TauCeti.HeegaardRegionSystem.IsQuadAt.opposite_betaStep_alphaStep`: whether a region is a square
  or a bigon can be read off at any of its quadrants.
* `TauCeti.HeegaardRegionSystem.IsQuadGrid.alphaArcBoundary_alphaBoundary_quadDomain`: the corners
  of the domain of a grid of squares and bigons.
* `TauCeti.HeegaardRegionSystem.HasConvexCorners.regionAt_gridCorner_add_one`: the multiplicities of
  a domain with convex corners on a grid of squares are determined by those along its sides, when
  these are positive and the multiplicity at the common first quadrant of the two sides is one.

## References

* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777), §3 (the domains
  counted in a nice diagram are empty embedded bigons and rectangles).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §6
  (Propositions 6.9 and 6.10, on bigons and rectangles).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

open Corner Finset

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) (σ : Point → Bool)

/-! ### Grids of corners -/

/-- The corner reached from `c` by `j` steps along the `β`-curve followed by `i` steps along the
`α`-curve. -/
def gridCorner (c : Corner Point) (i j : ℕ) : Corner Point :=
  (H.alphaStep ^ i) ((H.betaStep σ ^ j) c)

variable (c : Corner Point)

@[simp]
theorem gridCorner_zero_zero : H.gridCorner σ c 0 0 = c := (rfl)

theorem gridCorner_zero_right (i : ℕ) : H.gridCorner σ c i 0 = (H.alphaStep ^ i) c := by
  simp [gridCorner]

theorem gridCorner_zero_left (j : ℕ) : H.gridCorner σ c 0 j = (H.betaStep σ ^ j) c := by
  simp [gridCorner]

theorem gridCorner_succ_left (i j : ℕ) :
    H.gridCorner σ c (i + 1) j = H.alphaStep (H.gridCorner σ c i j) := by
  rw [gridCorner, gridCorner, pow_succ', Equiv.Perm.mul_apply]

theorem gridCorner_add_left (t i j : ℕ) :
    H.gridCorner σ c (t + i) j = (H.alphaStep ^ t) (H.gridCorner σ c i j) := by
  rw [gridCorner, gridCorner, pow_add, Equiv.Perm.mul_apply]

theorem gridCorner_zero_succ (j : ℕ) :
    H.gridCorner σ c 0 (j + 1) = H.betaStep σ (H.gridCorner σ c 0 j) := by
  simp only [gridCorner, pow_zero, Equiv.Perm.one_apply]
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- The order of the steps does not matter at the end of a row along which the steps along the two
curves commute. -/
theorem gridCorner_succ_right_of_forall {i j : ℕ}
    (h : ∀ i' < i, H.betaStep σ (H.alphaStep (H.gridCorner σ c i' j)) =
      H.alphaStep (H.betaStep σ (H.gridCorner σ c i' j))) :
    H.gridCorner σ c i (j + 1) = H.betaStep σ (H.gridCorner σ c i j) := by
  induction i with
  | zero => exact H.gridCorner_zero_succ σ c j
  | succ i ih =>
    rw [gridCorner_succ_left, ih fun i' hi' => h i' (by omega), gridCorner_succ_left,
      h i i.lt_succ_self]

/-- The grid explored from a corner of the first column of a grid is a part of that grid. -/
@[simp]
theorem gridCorner_gridCorner_zero_left (i j j' : ℕ) :
    H.gridCorner σ (H.gridCorner σ c 0 j) i j' = H.gridCorner σ c i (j' + j) := by
  simp only [gridCorner, pow_zero, Equiv.Perm.one_apply, pow_add, Equiv.Perm.mul_apply]

/-- If the first row and the first column of a grid meet again, after `i` and `j` steps, then the
corner `(k - i, j)` is the corner `(k, 0)`. -/
theorem gridCorner_sub_eq_of_gridCorner_zero_eq {i j k : ℕ} (hi : i ≤ k)
    (e : H.gridCorner σ c 0 j = H.gridCorner σ c i 0) :
    H.gridCorner σ c (k - i) j = H.gridCorner σ c k 0 := by
  rw [← add_zero (k - i), gridCorner_add_left, e, ← gridCorner_add_left, Nat.sub_add_cancel hi]

@[simp]
theorem isPositive_gridCorner (i j : ℕ) :
    (H.gridCorner σ c i j).IsPositive ↔ c.IsPositive := by
  induction i with
  | zero =>
    induction j with
    | zero => rw [gridCorner_zero_zero]
    | succ j ih => rw [gridCorner_zero_succ, isPositive_betaStep, ih]
  | succ i ih => rw [gridCorner_succ_left, isPositive_alphaStep, ih]

@[simp]
theorem alpha_point_gridCorner (i j : ℕ) :
    H.alpha (H.gridCorner σ c i j).point = H.alpha (H.gridCorner σ c 0 j).point := by
  induction i with
  | zero => rfl
  | succ i ih => rw [gridCorner_succ_left, alpha_point_alphaStep, ih]

/-- The first row of a grid stays on the `α`-curve of its first corner. -/
theorem alpha_point_gridCorner_zero (i : ℕ) :
    H.alpha (H.gridCorner σ c i 0).point = H.alpha c.point := by
  rw [alpha_point_gridCorner, gridCorner_zero_zero]

@[simp]
theorem beta_point_gridCorner_zero (j : ℕ) :
    H.beta (H.gridCorner σ c 0 j).point = H.beta c.point := by
  induction j with
  | zero => rw [gridCorner_zero_zero]
  | succ j ih => rw [gridCorner_zero_succ, beta_point_betaStep, ih]

/-- The quadrant across the `β`-curve is in the region before the last `α`-step. -/
@[simp]
theorem regionAt_crossBeta_gridCorner_succ (i j : ℕ) :
    H.regionAt (H.gridCorner σ c (i + 1) j).crossBeta = H.regionAt (H.gridCorner σ c i j) := by
  rw [gridCorner_succ_left, regionAt_crossBeta_alphaStep]

variable [DecidableEq Region]

/-! ### The domain of a grid -/

/-- The domain covered by the `k × l` grid explored from the corner `c`: the sum of the regions of
the grid. -/
def gridDomain (c : Corner Point) (k l : ℕ) : Region → ℤ :=
  ∑ i ∈ range k, ∑ j ∈ range l, Pi.single (H.regionAt (H.gridCorner σ c i j)) 1

variable {H σ c} {k l : ℕ}

theorem gridDomain_def : H.gridDomain σ c k l =
    ∑ i ∈ range k, ∑ j ∈ range l, Pi.single (H.regionAt (H.gridCorner σ c i j)) 1 :=
  (rfl)

/-- The multiplicity of the domain of a grid at a region counts the places of the region in the
grid. -/
theorem gridDomain_apply (r : Region) : H.gridDomain σ c k l r =
    #{p ∈ range k ×ˢ range l | H.regionAt (H.gridCorner σ c p.1 p.2) = r} := by
  rw [gridDomain_def, ← sum_product', Finset.sum_apply, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [Pi.single_apply, eq_comm]

theorem gridDomain_nonneg : 0 ≤ H.gridDomain σ c k l := fun r => by
  rw [gridDomain_apply]
  exact Int.natCast_nonneg _

theorem one_le_gridDomain {i j : ℕ} (hi : i < k) (hj : j < l) :
    1 ≤ H.gridDomain σ c k l (H.regionAt (H.gridCorner σ c i j)) := by
  rw [gridDomain_apply]
  exact_mod_cast card_pos.mpr ⟨(i, j), by simp [hi, hj]⟩

/-- The domain of a grid vanishes outside the regions of the grid. -/
theorem gridDomain_eq_zero {r : Region}
    (h : ∀ i < k, ∀ j < l, H.regionAt (H.gridCorner σ c i j) ≠ r) :
    H.gridDomain σ c k l r = 0 := by
  rw [gridDomain_apply, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨i, j⟩ hp
  rw [mem_product, mem_range, mem_range] at hp
  exact h i hp.1 j hp.2

variable [Fintype Point]

variable (H σ) in
/-- The `k × l` grid of regions explored from the corner `c` consists of squares. -/
def IsSquareGrid (c : Corner Point) (k l : ℕ) : Prop :=
  ∀ i < k, ∀ j < l, H.IsSquareAt σ (H.gridCorner σ c i j)

theorem isSquareGrid_iff :
    H.IsSquareGrid σ c k l ↔ ∀ i < k, ∀ j < l, H.IsSquareAt σ (H.gridCorner σ c i j) :=
  Iff.rfl

/-! ### Grids of squares and bigons -/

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

/-- At a square or a bigon the steps along the two curves commute. -/
theorem IsQuadAt.betaStep_alphaStep (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) :
    H.betaStep σ (H.alphaStep c) = H.alphaStep (H.betaStep σ c) := by
  rcases h with h | h
  · have e := hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h
    rw [hσ.alphaStep_betaStep_eq_opposite_of_cornerCount_eq_two h,
      ← crossBeta_crossBeta (H.alphaStep c), e, betaStep_crossBeta, betaStep_crossAlpha_betaStep,
      crossBeta_crossAlpha]
  · exact h.betaStep_alphaStep hσ

/-- A region which is a square or a bigon at one quadrant is so at the quadrant at the other end of
the `α`-arc bounding it. -/
theorem IsQuadAt.crossBeta_alphaStep (h : H.IsQuadAt σ c) :
    H.IsQuadAt σ (H.alphaStep c).crossBeta := by
  rw [isQuadAt_iff, isSquareAt_iff, regionAt_crossBeta_alphaStep]
  refine h.imp_right fun h => ⟨(isSquareAt_iff.mp h).1, fun e => ?_⟩
  rw [alphaStep_crossBeta_alphaStep, crossBeta_crossBeta, betaStep_crossBeta,
    crossAlpha_crossBeta] at e
  exact h.betaStep_alphaStep_ne_opposite ((opposite_opposite _).symm.trans (congrArg _ e.symm))

/-- A region which is a square or a bigon at one quadrant is so at the quadrant at the other end of
the `β`-arc bounding it. -/
theorem IsQuadAt.crossAlpha_betaStep (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) :
    H.IsQuadAt σ (H.betaStep σ c).crossAlpha := by
  rw [isQuadAt_iff, isSquareAt_iff, hσ.regionAt_crossAlpha_betaStep]
  refine h.imp_right fun h => ⟨(isSquareAt_iff.mp h).1, fun e => ?_⟩
  rw [betaStep_crossAlpha_betaStep, crossAlpha_crossAlpha, alphaStep_crossAlpha,
    crossBeta_crossAlpha, ← h.betaStep_alphaStep hσ] at e
  exact h.betaStep_alphaStep_ne_opposite ((opposite_opposite _).symm.trans (congrArg _ e))

/-- A region which is a square or a bigon at one quadrant is so at the quadrant opposite the end of
the two steps from it. -/
theorem IsQuadAt.opposite_betaStep_alphaStep (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) :
    H.IsQuadAt σ (H.betaStep σ (H.alphaStep c)).opposite := by
  simpa only [betaStep_crossBeta, crossAlpha_crossBeta] using
    h.crossBeta_alphaStep.crossAlpha_betaStep hσ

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

/-- In a grid of squares and bigons the order of the steps does not matter. -/
theorem gridCorner_succ_right (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j < l) :
    H.gridCorner σ c i (j + 1) = H.betaStep σ (H.gridCorner σ c i j) :=
  H.gridCorner_succ_right_of_forall σ c fun i' hi' =>
    (h i' (by omega) j hj).betaStep_alphaStep hσ

/-- The points of a column of a grid of squares and bigons lie on one `β`-curve. -/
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

/-- Equal corners of a grid of squares and bigons can be moved back along the `β`-curves. -/
theorem gridCorner_eq_of_add_right (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l)
    {i i' j j' t : ℕ} (hi : i ≤ k) (hi' : i' ≤ k) (hj : j + t ≤ l) (hj' : j' + t ≤ l)
    (e : H.gridCorner σ c i (j + t) = H.gridCorner σ c i' (j' + t)) :
    H.gridCorner σ c i j = H.gridCorner σ c i' j' := by
  induction t with
  | zero => exact e
  | succ t ih =>
    refine ih (by omega) (by omega) ((H.betaStep σ).injective ?_)
    rwa [← h.gridCorner_succ_right hσ hi (by omega), ← h.gridCorner_succ_right hσ hi' (by omega)]

end IsQuadGrid

namespace IsSquareGrid

/-- The case of `TauCeti.HeegaardRegionSystem.IsSquareGrid.gridCorner_ne_opposite` where the two
corners are in the same column or in adjacent ones. -/
private theorem gridCorner_ne_opposite_of_le_one (hσ : H.IsCrossingSign σ)
    (h : H.IsSquareGrid σ c k l) {i j a j' : ℕ} (hi : i + a ≤ k) (ha : a ≤ 1) (hj : j ≤ l)
    (hj' : j' ≤ l) : H.gridCorner σ c i j ≠ (H.gridCorner σ c (i + a) j').opposite := by
  have hs {i j : ℕ} (hi : i ≤ k) (hj : j < l) := h.isQuadGrid.gridCorner_succ_right hσ hi hj
  induction hd : (j - j') + (j' - j) using Nat.strong_induction_on generalizing j j' with
  | _ d ih =>
  subst hd
  intro e
  have e' : H.gridCorner σ c (i + a) j' = (H.gridCorner σ c i j).opposite := by
    rw [e, opposite_opposite]
  rcases lt_trichotomy j j' with hjj | rfl | hjj
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hjj
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · -- The two ends of a `β`-arc, or two opposite corners of a square.
      rw [add_zero, hs hi (by omega)] at e'
      interval_cases a
      · exact H.betaStep_ne_opposite σ _ e'
      · rw [gridCorner_succ_left] at e'
        exact (h i (by omega) j (by omega)).betaStep_alphaStep_ne_opposite e'
    · refine ih _ (by omega) (j := j + 1) (j' := j + b) (by omega) (by omega) rfl ?_
      rw [hs (by omega) (by omega), e, hs hi (by omega), betaStep_opposite_betaStep]
  · interval_cases a
    · exact opposite_ne _ e.symm
    · rw [gridCorner_succ_left] at e'
      exact H.alphaStep_ne_opposite _ e'
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hjj
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [add_zero, hs (by omega) (by omega)] at e e'
      interval_cases a
      · exact H.betaStep_ne_opposite σ _ e
      · rw [gridCorner_succ_left] at e'
        exact (h i (by omega) j' (by omega)).alphaStep_ne_opposite_betaStep e'
    · refine ih _ (by omega) (j := j' + b) (j' := j' + 1) (by omega) (by omega) rfl ?_
      rw [hs hi (by omega), e', hs (by omega) (by omega), betaStep_opposite_betaStep,
        opposite_opposite]

/-- **A grid of squares has no rotational symmetry.** No corner of the grid is opposite another. -/
theorem gridCorner_ne_opposite (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l)
    {i j i' j' : ℕ} (hi : i ≤ k) (hj : j ≤ l) (hi' : i' ≤ k) (hj' : j' ≤ l) :
    H.gridCorner σ c i j ≠ (H.gridCorner σ c i' j').opposite := by
  -- Otherwise the half turn exchanging the two would preserve the part of the grid between them,
  -- and a point, an arc or a square in the middle would be mapped to itself.
  wlog hii : i ≤ i' generalizing i j i' j'
  · exact fun e => this hi' hj' hi hj (by omega) (by rw [e, opposite_opposite])
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hii
  induction a using Nat.strong_induction_on generalizing i with
  | _ a ih =>
  rcases Nat.lt_or_ge 1 a with ha | ha
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha
    intro e
    refine ih a (by omega) (i := i + 1) (by omega) (by omega) (by omega) ?_
    rw [gridCorner_succ_left, e, show i + (1 + a + 1) = (i + 1 + a) + 1 by omega,
      gridCorner_succ_left, alphaStep_opposite_alphaStep]
  · exact h.gridCorner_ne_opposite_of_le_one hσ hi' ha hj hj'

/-- **A grid of squares is embedded** when it does not return to its first corner and its two sides
from there do not meet again: then the points of the closed grid are distinct. -/
theorem eq_of_point_eq (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l)
    (h₀ : ∀ i ≤ k, ∀ j ≤ l, H.gridCorner σ c i j = c → i = 0 ∧ j = 0)
    (h₁ : ∀ i ≤ k, ∀ j ≤ l, 0 < i → 0 < j → H.gridCorner σ c 0 j ≠ H.gridCorner σ c i 0)
    {i j i' j' : ℕ} (hi : i ≤ k) (hj : j ≤ l) (hi' : i' ≤ k) (hj' : j' ≤ l)
    (e : (H.gridCorner σ c i j).point = (H.gridCorner σ c i' j').point) : i = i' ∧ j = j' := by
  wlog hii : i ≤ i' generalizing i j i' j'
  · exact (this hi' hj' hi hj e.symm (by omega)).imp Eq.symm Eq.symm
  replace e := (eq_or_eq_opposite_of_point_eq e (by simp)).resolve_right
    (h.gridCorner_ne_opposite hσ hi hj hi' hj')
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hii
  -- Move back along the `α`-curves to the first column.
  have e₁ : H.gridCorner σ c 0 j = H.gridCorner σ c a j' := by
    rw [gridCorner_add_left, ← add_zero i, gridCorner_add_left, add_zero] at e
    exact (H.alphaStep ^ i).injective e
  -- Move back along the `β`-curves to the first row.
  have back (t : ℕ) {b b' : ℕ} := h.isQuadGrid.gridCorner_eq_of_add_right hσ (i := 0) (i' := a)
    (j := b) (j' := b') (t := t) k.zero_le (by omega)
  rcases le_total j j' with hjj | hjj
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hjj
    have := h₀ _ (by omega) _ (by omega)
      ((back j (b := 0) (b' := b) (by omega) hj' (by simpa using e₁)).symm.trans
        (H.gridCorner_zero_zero σ c))
    omega
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hjj
    have e₂ := back j' (b := b) (b' := 0) hj (by omega) (by simpa using e₁)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have := h₀ _ (by omega) _ (by omega) (e₂.symm.trans (H.gridCorner_zero_zero σ c))
      omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · have := h₀ 0 (by omega) _ (by omega) (e₂.trans (H.gridCorner_zero_zero σ c))
        omega
      · exact absurd e₂ (h₁ a (by omega) b (by omega) ha hb)

end IsSquareGrid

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

/-- The cell of a square is its region, counted once. -/
theorem IsSquareAt.quadCell_eq (h : H.IsSquareAt σ c) :
    H.quadCell c = Pi.single (H.regionAt c) 1 := by
  simp [quadCell_def, (isSquareAt_iff.mp h).1]

/-- The cell of a bigon is its region, counted twice. -/
theorem quadCell_of_cornerCount_eq_two (h : H.cornerCount (H.regionAt c) = 2) :
    H.quadCell c = Pi.single (H.regionAt c) 2 := by
  rw [quadCell_def, ite_eq_left h]

variable (H σ) in
/-- The domain covered by the `k × l` grid explored from the corner `c`, in which the bigons are
counted twice. -/
def quadDomain (c : Corner Point) (k l : ℕ) : Region → ℤ :=
  ∑ i ∈ range k, ∑ j ∈ range l, H.quadCell (H.gridCorner σ c i j)

/-- Unfolding `TauCeti.HeegaardRegionSystem.quadDomain`. -/
theorem quadDomain_def : H.quadDomain σ c k l =
    ∑ i ∈ range k, ∑ j ∈ range l, H.quadCell (H.gridCorner σ c i j) :=
  (rfl)

/-- On a grid of squares, the domain of the grid is the sum of its regions. -/
theorem IsSquareGrid.quadDomain_eq_gridDomain (h : H.IsSquareGrid σ c k l) :
    H.quadDomain σ c k l = H.gridDomain σ c k l := by
  rw [quadDomain_def, gridDomain_def]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    (isSquareGrid_iff.mp h i (mem_range.mp hi) j (mem_range.mp hj)).quadCell_eq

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

/-! ### Sweeping out a rectangle -/

section Sweep

variable {D : Region → ℤ}

variable (H σ D c k l) in
/-- The `k × l` grid explored from the corner `c` consists of squares of nonzero multiplicity in
`D`, which has convex corners, and its corners `(0, 0)`, `(k, 0)` and `(0, l)` are corners of `D`
with the coefficients of the boundary of the `α`-part of a rectangle. -/
private structure IsSwept : Prop where
  convex : HasConvexCorners H D
  sign : H.IsCrossingSign σ
  isPositive : c.IsPositive
  width_pos : 0 < k
  height_pos : 0 < l
  grid : H.IsSquareGrid σ c k l
  one_le : ∀ i < k, ∀ j < l, 1 ≤ D (H.regionAt (H.gridCorner σ c i j))
  corner_zero : H.alphaArcBoundary (H.alphaBoundary D) c.point = -1
  corner_width : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c k 0).point = 1
  corner_height : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c 0 l).point = 1

/-- **The multiplicities on a grid from those on its sides.** Suppose that `D` has convex corners,
nonzero multiplicity on the regions along the two sides from `c`, and multiplicity one at `c`. Then
the multiplicities `D(i, j)` of `D` on the grid spanned by the two sides are determined by those
along the sides: `D(i, j) + 1 = D(i, 0) + D(0, j)`. In particular they are nonzero before the last
column. Only the regions before the last row have to be squares. -/
theorem HasConvexCorners.regionAt_gridCorner_add_one (hD : HasConvexCorners H D)
    (hσ : H.IsCrossingSign σ)
    (hsq : ∀ i < k, ∀ j, j + 1 < l → 1 ≤ D (H.regionAt (H.gridCorner σ c i j)) →
      H.IsSquareAt σ (H.gridCorner σ c i j)) (hc₁ : D (H.regionAt c) = 1)
    (hk : ∀ i < k, 1 ≤ D (H.regionAt (H.gridCorner σ c i 0)))
    (hl : ∀ j < l, 1 ≤ D (H.regionAt (H.gridCorner σ c 0 j))) {i j : ℕ} (hi : i ≤ k) (hj : j < l) :
    D (H.regionAt (H.gridCorner σ c i j)) + 1 =
      D (H.regionAt (H.gridCorner σ c i 0)) + D (H.regionAt (H.gridCorner σ c 0 j)) := by
  induction j using Nat.strong_induction_on generalizing i with
  | _ j ihj =>
  induction i with
  | zero => rw [gridCorner_zero_zero, hc₁, add_comm]
  | succ i ihi =>
    obtain _ | j := j
    · rw [gridCorner_zero_zero, hc₁]
    have hpos (j' : ℕ) (hj' : j' < j + 1) (i' : ℕ) (hi' : i' < k) :
        1 ≤ D (H.regionAt (H.gridCorner σ c i' j')) := by
      have := ihj j' hj' hi'.le (by omega)
      have := hk i' hi'
      have := hl j' (by omega)
      omega
    have hgrid : H.IsSquareGrid σ c k (j + 1) := fun i' hi' j' hj' =>
      hsq i' hi' j' (by omega) (hpos j' hj' i' hi')
    -- The other three quadrants at the new point belong to regions already reached.
    have e₁ := H.regionAt_crossBeta_gridCorner_succ σ c i (j + 1)
    have e₂ := hgrid.isQuadGrid.regionAt_crossAlpha_gridCorner_succ hσ hi j.lt_succ_self
    have e₃ := hgrid.isQuadGrid.regionAt_opposite_gridCorner_succ hσ hi j.lt_succ_self
    have h₀ := ihi (by omega)
    have hz : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c (i + 1) (j + 1)).point =
        0 := by
      rw [← point_opposite]
      refine hD.alphaArcBoundary_alphaBoundary_eq_zero
        (d := (H.gridCorner σ c (i + 1) (j + 1)).opposite)
        (e := (H.gridCorner σ c (i + 1) (j + 1)).crossBeta) (by simp)
        (opposite_ne_crossBeta _).symm (by rw [e₃]; exact hpos j j.lt_succ_self i hi) ?_
      have := hk i hi
      have := hl (j + 1) hj
      rw [e₁]
      omega
    rw [H.alphaArcBoundary_alphaBoundary_eq_corner D, e₁, e₂, e₃] at hz
    have := ihj j j.lt_succ_self (i := i) (by omega) (by omega)
    have := ihj j j.lt_succ_self hi (by omega)
    split_ifs at hz <;> omega

/-- From a convex corner of a domain made of squares a rectangle can be swept out. -/
private theorem exists_isSwept (hσ : H.IsCrossingSign σ) (hD : HasConvexCorners H D)
    (hsq : ∀ d, 1 ≤ D (H.regionAt d) → H.IsSquareAt σ d) (hc : c.IsPositive)
    (hc₁ : 1 ≤ D (H.regionAt c)) (hc₀ : H.alphaArcBoundary (H.alphaBoundary D) c.point ≠ 0) :
    ∃ k l, IsSwept H σ c k l D := by
  obtain ⟨k, l, hk, hl, hk₁, hl₁, hk₂, hl₂⟩ := hD.exists_sides hσ hc hc₁ hc₀
  simp only [← H.gridCorner_zero_right σ, ← gridCorner_zero_left] at hk₁ hl₁ hk₂ hl₂
  have hone : ∀ i < k, ∀ j < l, 1 ≤ D (H.regionAt (H.gridCorner σ c i j)) := by
    intro i hi j hj
    have := (hk₂ i hi).2.1
    have := (hl₂ j hj).2.1
    have := hD.regionAt_gridCorner_add_one hσ (fun _ _ _ _ => hsq _) (hD.regionAt_eq_one hc₀ hc₁)
      (fun i hi => (hk₂ i hi).2.1) (fun j hj => (hl₂ j hj).2.1) hi.le hj
    omega
  exact ⟨k, l, hD, hσ, hc, hk, hl, fun i hi j hj => hsq _ (hone i hi j hj), hone,
    hD.alphaArcBoundary_alphaBoundary_eq_neg_one hc hc₀ hc₁, hk₁, hl₁⟩

namespace IsSwept

/-- The quadrant across the `β`-curve at a point of the grid after the first column is in a square
of the grid. -/
private theorem one_le_crossBeta (h : IsSwept H σ c k l D) {i j : ℕ} (hi₀ : 0 < i) (hi : i ≤ k)
    (hj : j < l) : 1 ≤ D (H.regionAt (H.gridCorner σ c i j).crossBeta) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
  rw [regionAt_crossBeta_gridCorner_succ]
  exact h.one_le _ hi _ hj

/-- The quadrant across the `α`-curve at a point of the grid after the first row is in a square of
the grid. -/
private theorem one_le_crossAlpha (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i < k) (hj₀ : 0 < j)
    (hj : j ≤ l) : 1 ≤ D (H.regionAt (H.gridCorner σ c i j).crossAlpha) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  rw [h.grid.isQuadGrid.regionAt_crossAlpha_gridCorner_succ h.sign hi.le hj]
  exact h.one_le _ hi _ hj

/-- The quadrant opposite a point of the grid after the first row and column is in a square of the
grid. -/
private theorem one_le_opposite (h : IsSwept H σ c k l D) {i j : ℕ} (hi₀ : 0 < i) (hi : i ≤ k)
    (hj₀ : 0 < j) (hj : j ≤ l) : 1 ≤ D (H.regionAt (H.gridCorner σ c i j).opposite) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  rw [h.grid.isQuadGrid.regionAt_opposite_gridCorner_succ h.sign hi hj]
  exact h.one_le _ hi _ hj

/-- At every point of the closed grid some quadrant has nonzero multiplicity. -/
private theorem exists_one_le (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    ∃ d : Corner Point, d.point = (H.gridCorner σ c i j).point ∧ 1 ≤ D (H.regionAt d) := by
  have hk := h.width_pos
  have hl := h.height_pos
  rcases hi.eq_or_lt with rfl | hi <;> rcases hj.eq_or_lt with rfl | hj
  · exact ⟨_, point_opposite _, h.one_le_opposite hk le_rfl hl le_rfl⟩
  · exact ⟨_, point_crossBeta _, h.one_le_crossBeta hk le_rfl hj⟩
  · exact ⟨_, point_crossAlpha _, h.one_le_crossAlpha hi hl le_rfl⟩
  · exact ⟨_, rfl, h.one_le _ hi _ hj⟩

/-- `D` has no corner at the points of the closed grid other than its four corners: two quadrants
there have nonzero multiplicity. -/
private theorem eq_zero (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (hij : 0 < i ∧ i < k ∨ 0 < j ∧ j < l) :
    H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c i j).point = 0 := by
  have hk := h.width_pos
  have hl := h.height_pos
  set d := H.gridCorner σ c i j
  rcases hij with ⟨hi₀, hi₁⟩ | ⟨hj₀, hj₁⟩
  · rcases hj.eq_or_lt with rfl | hj₁
    · rw [← point_crossAlpha]
      exact h.convex.alphaArcBoundary_alphaBoundary_eq_zero (by simp) (opposite_ne_crossAlpha d)
        (h.one_le_crossAlpha hi₁ hl hj) (h.one_le_opposite hi₀ hi hl hj)
    · exact h.convex.alphaArcBoundary_alphaBoundary_eq_zero (point_crossBeta d) (crossBeta_ne d)
        (h.one_le _ hi₁ _ hj₁) (h.one_le_crossBeta hi₀ hi hj₁)
  · rcases hi.eq_or_lt with rfl | hi₁
    · rw [← point_crossBeta]
      exact h.convex.alphaArcBoundary_alphaBoundary_eq_zero (by simp) (opposite_ne_crossBeta d)
        (h.one_le_crossBeta hk hi hj₁) (h.one_le_opposite hk hi hj₀ hj)
    · exact h.convex.alphaArcBoundary_alphaBoundary_eq_zero (point_crossAlpha d) (crossAlpha_ne d)
        (h.one_le _ hi₁ _ hj₁) (h.one_le_crossAlpha hi₁ hj₀ hj)

/-- The closed grid does not return to the corner where it starts. -/
private theorem eq_zero_of_gridCorner_eq (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k)
    (hj : j ≤ l) (e : H.gridCorner σ c i j = c) : i = 0 ∧ j = 0 := by
  have h₀ := h.corner_zero
  have h₁ := h.corner_width
  have h₂ := h.corner_height
  have hij : ¬(0 < i ∧ i < k ∨ 0 < j ∧ j < l) := fun hij => by
    have := h.eq_zero hi hj hij
    rw [e, h₀] at this
    omega
  rcases Nat.eq_zero_or_pos i with rfl | hi₀ <;> rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · exact ⟨rfl, rfl⟩
  · obtain rfl : j = l := by omega
    rw [e] at h₂
    omega
  · obtain rfl : i = k := by omega
    rw [e] at h₁
    omega
  · -- The last corner of the grid would have two quadrants of nonzero multiplicity.
    obtain rfl : i = k := by omega
    obtain rfl : j = l := by omega
    have h₃ := h.convex.alphaArcBoundary_alphaBoundary_eq_zero (d := c) (e := c.opposite)
      (point_opposite c) (opposite_ne c) (by simpa using h.one_le 0 hi₀ 0 hj₀)
      (by rw [← e]; exact h.one_le_opposite hi₀ le_rfl hj₀ le_rfl)
    omega

/-- The two sides of the grid from `c` do not meet again. -/
private theorem gridCorner_zero_ne (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (hi₀ : 0 < i) (hj₀ : 0 < j) : H.gridCorner σ c 0 j ≠ H.gridCorner σ c i 0 := by
  intro e
  have h₁ := h.corner_width
  -- Move along the `α`-curves until the end of the side.
  have e' := H.gridCorner_sub_eq_of_gridCorner_zero_eq σ c hi e
  have hij : ¬(0 < k - i ∧ k - i < k ∨ 0 < j ∧ j < l) := fun hij => by
    have := h.eq_zero (Nat.sub_le k i) hj hij
    rw [e', h₁] at this
    omega
  obtain rfl : i = k := by omega
  obtain rfl : j = l := by omega
  have h₂ := h.convex.alphaArcBoundary_alphaBoundary_eq_zero
    (d := (H.gridCorner σ c i 0).crossBeta) (e := (H.gridCorner σ c i 0).crossAlpha) (by simp)
    (crossAlpha_ne_crossBeta _) (h.one_le_crossBeta hi₀ le_rfl hj₀)
    (by rw [← e]; exact h.one_le_crossAlpha hi₀ hj₀ le_rfl)
  rw [point_crossBeta, h₁] at h₂
  omega

/-- **The swept rectangle is embedded**: the points of the closed grid are distinct. -/
private theorem eq_of_point_eq (h : IsSwept H σ c k l D) {i j i' j' : ℕ} (hi : i ≤ k)
    (hj : j ≤ l) (hi' : i' ≤ k) (hj' : j' ≤ l)
    (e : (H.gridCorner σ c i j).point = (H.gridCorner σ c i' j').point) : i = i' ∧ j = j' :=
  h.grid.eq_of_point_eq h.sign (fun _ hi _ hj => h.eq_zero_of_gridCorner_eq hi hj)
    (fun _ hi _ hj hi₀ hj₀ => h.gridCorner_zero_ne hi hj hi₀ hj₀) hi hj hi' hj' e

end IsSwept

end Sweep

/-! ### The corners of the domain of a grid -/

/-- The sum over the quadrants at `p` of the multiplicities of a square, with weights `w`. -/
private theorem sum_quadrants_single [DecidableEq Point] (hσ : H.IsCrossingSign σ)
    {d : Corner Point} (hd : H.IsSquareAt σ d) (w : Corner Point → ℤ) (p : Point) :
    ∑ e : Corner Point, (if e.point = p then w e * (Pi.single (H.regionAt d) 1 : Region → ℤ)
        (H.regionAt e) else 0) =
      (if d.point = p then w d else 0) +
        (if (H.alphaStep d).point = p then w (H.alphaStep d).crossBeta else 0) +
      ((if (H.betaStep σ d).point = p then w (H.betaStep σ d).crossAlpha else 0) +
        if (H.betaStep σ (H.alphaStep d)).point = p then
          w (H.betaStep σ (H.alphaStep d)).opposite else 0) := by
  have h := hd.sum_ite_regionAt_eq hσ fun e => if e.point = p then w e else 0
  simp only [point_crossAlpha, point_crossBeta, point_opposite] at h
  rw [← h]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.single_apply]
  split_ifs <;> simp

/-- The boundary of the `α`-part of the boundary of a square is supported at its corners. -/
private theorem IsSquareAt.alphaArcBoundary_alphaBoundary_single [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsSquareAt σ c) (hc : c.IsPositive) :
    H.alphaArcBoundary (H.alphaBoundary (Pi.single (H.regionAt c) 1)) =
      Pi.single (H.alphaStep c).point 1 + Pi.single (H.betaStep σ c).point 1 -
        (Pi.single c.point 1 + Pi.single (H.alphaStep (H.betaStep σ c)).point 1) := by
  ext p
  let q : Corner Point := ⟨p, true, true⟩
  have hq : q.IsPositive := q.isPositive_iff.mpr rfl
  have h₁ := sum_quadrants_single hσ h (fun e => if e.IsPositive then 1 else -1) p
  rw [sum_ite_point_eq _ q, h.betaStep_alphaStep hσ] at h₁
  simp only [isPositive_crossAlpha, isPositive_crossBeta, isPositive_opposite,
    isPositive_alphaStep, isPositive_betaStep, hc, hq, not_true, ite_true, ite_false] at h₁
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner _ q, ite_eq_left hq]
  have hp (d : Corner Point) : (Pi.single d.point 1 : Point → ℤ) p =
      if d.point = p then 1 else 0 := by
    simp only [Pi.single_apply, eq_comm]
  simp only [Pi.add_apply, Pi.sub_apply, hp]
  split_ifs at h₁ ⊢ <;> linarith

/-- The corners of the cell at a positive quadrant of a square or a bigon. -/
private theorem alphaArcBoundary_alphaBoundary_quadCell_of_isPositive [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsQuadAt σ c) (hc : c.IsPositive) :
    H.alphaArcBoundary (H.alphaBoundary (H.quadCell c)) =
      Pi.single (H.alphaStep c).point 1 + Pi.single (H.betaStep σ c).point 1 -
        (Pi.single c.point 1 + Pi.single (H.alphaStep (H.betaStep σ c)).point 1) := by
  rcases isQuadAt_iff.mp h with h | h
  · have e : (H.betaStep σ c).point = (H.alphaStep c).point := by
      simpa using (congrArg Corner.point (hσ.crossBeta_alphaStep_eq_of_cornerCount_eq_two h)).symm
    have e' : H.quadCell c = (2 : ℤ) • Pi.single (H.regionAt c) 1 := by
      rw [quadCell_of_cornerCount_eq_two h, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hσ.alphaStep_betaStep_eq_opposite_of_cornerCount_eq_two h, e, point_opposite, e',
      map_zsmul, map_zsmul, alphaArcBoundary_alphaBoundary_single_of_cornerCount_eq_two h hc]
    abel
  · rw [h.quadCell_eq, h.alphaArcBoundary_alphaBoundary_single hσ hc]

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
      refine isQuadAt_iff.mpr <| (isQuadAt_iff.mp h).imp (fun h => by rwa [hr]) fun h =>
        isSquareAt_iff.mpr ⟨?_, ?_⟩
      · rw [hr, (isSquareAt_iff.mp h).1]
      · rw [alphaStep_crossBeta_alphaStep, crossBeta_crossBeta, hβ, crossAlpha_crossBeta,
          ← h.betaStep_alphaStep hσ]
        intro e
        exact h.betaStep_alphaStep_ne_opposite (by rw [← opposite_opposite (H.betaStep σ _), ← e])
    rw [← quadCell_congr hr, alphaArcBoundary_alphaBoundary_quadCell_of_isPositive hσ hd (by simpa),
      hβ, alphaStep_crossBeta_alphaStep, alphaStep_crossBeta_alphaStep]
    simp only [point_crossBeta]
    abel

/-- **The corners of a grid.** The boundary of the `α`-part of the boundary of the domain of a grid
of squares and bigons is supported at the corners of the grid. -/
theorem IsQuadGrid.alphaArcBoundary_alphaBoundary_quadDomain [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsQuadGrid σ c k l) :
    H.alphaArcBoundary (H.alphaBoundary (H.quadDomain σ c k l)) =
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
    rw [(isQuadGrid_iff.mp h i hi j hj).alphaArcBoundary_alphaBoundary_quadCell hσ]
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

/-- **The corners of a grid of squares.** The boundary of the `α`-part of the boundary of the domain
of a grid is supported at the corners of the grid. -/
theorem IsSquareGrid.alphaArcBoundary_alphaBoundary_gridDomain [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l) (hc : c.IsPositive) :
    H.alphaArcBoundary (H.alphaBoundary (H.gridDomain σ c k l)) =
      Pi.single (H.gridCorner σ c k 0).point 1 + Pi.single (H.gridCorner σ c 0 l).point 1 -
        (Pi.single c.point 1 + Pi.single (H.gridCorner σ c k l).point 1) := by
  rw [← h.quadDomain_eq_gridDomain, h.isQuadGrid.alphaArcBoundary_alphaBoundary_quadDomain hσ,
    ite_eq_left hc, one_smul]

/-- The point measure of the domain of a grid of squares is a quarter of the number of places of
the point among the corners of the squares. -/
theorem IsSquareGrid.pointMeasure_gridDomain [DecidableEq Point] (hσ : H.IsCrossingSign σ)
    (h : H.IsSquareGrid σ c k l) (p : Point) :
    H.pointMeasure (H.gridDomain σ c k l) p = ((∑ i ∈ range k, ∑ j ∈ range l,
      ((if (H.gridCorner σ c i j).point = p then 1 else 0) +
        (if (H.gridCorner σ c (i + 1) j).point = p then 1 else 0) +
        ((if (H.gridCorner σ c i (j + 1)).point = p then 1 else 0) +
          if (H.gridCorner σ c (i + 1) (j + 1)).point = p then 1 else 0)) : ℤ) : ℚ) / 4 := by
  let q : Corner Point := ⟨p, true, true⟩
  simp only [gridDomain_def, map_sum, Finset.sum_apply, Int.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have h₁ := sum_quadrants_single hσ (h i hi j hj) (fun _ => 1) p
  rw [sum_ite_point_eq _ q] at h₁
  simp only [one_mul] at h₁
  rw [H.pointMeasure_eq_sum_regionAt _ q, h₁, ← h.isQuadGrid.gridCorner_succ_right hσ hi.le hj,
    ← gridCorner_succ_left, ← h.isQuadGrid.gridCorner_succ_right hσ hi hj]

/-- The domain of a grid of squares of Euler characteristic one has Euler measure zero. -/
theorem IsSquareGrid.eulerMeasure_gridDomain [Fintype Region] {χ : Region → ℤ}
    (h : H.IsSquareGrid σ c k l)
    (hχ : ∀ i < k, ∀ j < l, χ (H.regionAt (H.gridCorner σ c i j)) = 1) :
    H.eulerMeasure χ (H.gridDomain σ c k l) = 0 := by
  rw [gridDomain_def, map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [map_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hi hj
  rw [eulerMeasure_single, hχ i hi j hj, (isSquareAt_iff.mp (h i hi j hj)).1]
  norm_num

/-! ### Empty embedded rectangles -/

variable {χ : Region → ℤ} {x y : H.Generator} {D : Region → ℤ}

variable (H σ) in
/-- **An empty embedded rectangle** from the generator `x` to the generator `y`: the `k × l` grid of
squares without basepoints explored from the corner `c`, such that

* the points of the closed grid are distinct, so that the closed rectangle is embedded;
* the generators `x` and `y` differ on two `α`-curves, where `x` uses the corners `(0, 0)` and
  `(k, l)` of the rectangle and `y` uses the corners `(k, 0)` and `(0, l)`;
* the closed rectangle contains no other points of `x`, so it is empty. -/
structure IsEmptyRectangle (x y : H.Generator) (c : Corner Point) (k l : ℕ) : Prop where
  /-- The rectangle has positive width. -/
  width_pos : 0 < k
  /-- The rectangle has positive height. -/
  height_pos : 0 < l
  /-- The rectangle runs from `x` to `y`, not from `y` to `x`. -/
  isPositive : c.IsPositive
  /-- The rectangle is a grid of squares. -/
  isSquareGrid : H.IsSquareGrid σ c k l
  /-- The rectangle contains no basepoint. -/
  basepoint_ne : ∀ i < k, ∀ j < l, ∀ z, H.basepoint z ≠ H.regionAt (H.gridCorner σ c i j)
  /-- The closed rectangle is embedded. -/
  eq_of_point_eq : ∀ i ≤ k, ∀ j ≤ l, ∀ i' ≤ k, ∀ j' ≤ l,
    (H.gridCorner σ c i j).point = (H.gridCorner σ c i' j').point → i = i' ∧ j = j'
  /-- The generators use opposite corners of the rectangle, and agree elsewhere. -/
  exists_corners : ∃ a b, a ≠ b ∧
    H.point x a = c.point ∧ H.point x b = (H.gridCorner σ c k l).point ∧
      H.point y a = (H.gridCorner σ c k 0).point ∧ H.point y b = (H.gridCorner σ c 0 l).point ∧
        ∀ i, i ≠ a → i ≠ b → H.point x i = H.point y i
  /-- The rectangle contains no point of `x` other than its two corners. -/
  empty : ∀ i ≤ k, ∀ j ≤ l, ∀ a, H.point x a = (H.gridCorner σ c i j).point →
    i = 0 ∧ j = 0 ∨ i = k ∧ j = l

namespace IsEmptyRectangle

/-- The regions of an embedded rectangle are distinct. -/
theorem eq_of_regionAt_eq (hσ : H.IsCrossingSign σ) (h : H.IsEmptyRectangle σ x y c k l)
    {i j i' j' : ℕ} (hi : i < k) (hj : j < l) (hi' : i' < k) (hj' : j' < l)
    (e : H.regionAt (H.gridCorner σ c i j) = H.regionAt (H.gridCorner σ c i' j')) :
    i = i' ∧ j = j' := by
  have hp (i j : ℕ) := (H.isPositive_gridCorner σ c i j).mpr h.isPositive
  rcases ((h.isSquareGrid i' hi' j' hj').regionAt_eq_iff hσ).mp e with e | e | e | e
  · exact h.eq_of_point_eq i hi.le j hj.le i' hi'.le j' hj'.le (congrArg Corner.point e)
  · have := hp i j
    simp [e, hp i' j'] at this
  · have := hp i j
    simp [e, hp i' j'] at this
  · rw [← gridCorner_succ_left, ← h.isSquareGrid.isQuadGrid.gridCorner_succ_right hσ hi' hj'] at e
    exact absurd e (h.isSquareGrid.gridCorner_ne_opposite hσ hi.le hj.le hi' hj')

/-- The domain of an embedded rectangle has multiplicities zero and one. -/
theorem gridDomain_le_one (hσ : H.IsCrossingSign σ) (h : H.IsEmptyRectangle σ x y c k l) :
    H.gridDomain σ c k l ≤ 1 := fun r => by
  rw [gridDomain_apply, Pi.one_apply]
  refine mod_cast card_le_one.mpr ?_
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp'
  simp only [mem_filter, mem_product, mem_range] at hp hp'
  exact Prod.ext_iff.mpr (h.eq_of_regionAt_eq hσ hp.1.1 hp.1.2 hp'.1.1 hp'.1.2
    (hp.2.trans hp'.2.symm))

/-- A nonnegative domain of nonzero multiplicity on the regions of an embedded rectangle is at least
the domain of the rectangle. -/
theorem gridDomain_le (hσ : H.IsCrossingSign σ) (h : H.IsEmptyRectangle σ x y c k l) (hD0 : 0 ≤ D)
    (hD : ∀ i < k, ∀ j < l, 1 ≤ D (H.regionAt (H.gridCorner σ c i j))) :
    H.gridDomain σ c k l ≤ D := fun r => by
  by_cases hr : ∃ i < k, ∃ j < l, H.regionAt (H.gridCorner σ c i j) = r
  · obtain ⟨i, hi, j, hj, rfl⟩ := hr
    exact (h.gridDomain_le_one hσ _).trans (hD i hi j hj)
  · push Not at hr
    exact (gridDomain_eq_zero hr).trans_le (hD0 r)

/-- The generators joined by a rectangle differ exactly on the `α`-curves of its first and last
corners. -/
theorem point_ne_iff (h : H.IsEmptyRectangle σ x y c k l) (i : Fin n) :
    H.point x i ≠ H.point y i ↔ i = H.alpha c.point ∨ i = H.alpha (H.gridCorner σ c k l).point := by
  obtain ⟨a, b, -, hxa, hxb, hya, hyb, hxy⟩ := h.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  obtain rfl : H.alpha (H.gridCorner σ c k l).point = b := by rw [← hxb]; simp
  have hk := h.width_pos
  refine ⟨fun hi => ?_, ?_⟩
  · by_contra! hi'
    exact hi (hxy i hi'.1 hi'.2)
  · rintro (rfl | rfl) e
    · rw [hxa, hya, ← H.gridCorner_zero_zero σ c] at e
      have := h.eq_of_point_eq 0 k.zero_le 0 l.zero_le k le_rfl 0 l.zero_le e
      omega
    · rw [hxb, hyb] at e
      have := h.eq_of_point_eq k le_rfl l le_rfl 0 k.zero_le l le_rfl e
      omega

/-- The generators joined by a rectangle differ on exactly two `α`-curves. -/
theorem hammingDist_eq_two [DecidableEq Point] (h : H.IsEmptyRectangle σ x y c k l) :
    hammingDist (H.point x) (H.point y) = 2 := by
  obtain ⟨a, b, hab, hxa, hxb, -⟩ := h.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  obtain rfl : H.alpha (H.gridCorner σ c k l).point = b := by rw [← hxb]; simp
  rw [hammingDist, show ({i | H.point x i ≠ H.point y i} : Finset (Fin n)) =
      {H.alpha c.point, H.alpha (H.gridCorner σ c k l).point} by
    ext i
    simp only [mem_filter_univ, mem_insert, mem_singleton, h.point_ne_iff], card_pair hab]

/-- The domain of a rectangle from `x` to `y` is a domain from `x` to `y`. -/
theorem isDomainBetween (hσ : H.IsCrossingSign σ) (h : H.IsEmptyRectangle σ x y c k l) :
    H.IsDomainBetween x y (H.gridDomain σ c k l) := by
  classical
  obtain ⟨a, b, hab, hxa, hxb, hya, hyb, hxy⟩ := h.exists_corners
  have hα : H.alphaArcBoundary (H.alphaBoundary (H.gridDomain σ c k l)) =
      H.generatorChain y - H.generatorChain x := by
    rw [h.isSquareGrid.alphaArcBoundary_alphaBoundary_gridDomain hσ h.isPositive,
      H.generatorChain_eq_sum_single, H.generatorChain_eq_sum_single, ← sum_sub_distrib,
      sum_eq_add a b hab (fun i _ hi => by rw [hxy i hi.1 hi.2, sub_self]) (by simp) (by simp),
      hxa, hxb, hya, hyb]
    abel
  refine isDomainBetween_iff.mpr ⟨hα, ?_⟩
  rw [eq_neg_of_add_eq_zero_right (H.boundary_boundary_eq_zero _), hα, neg_sub]

/-- The point measure of the domain of a rectangle is `1 / 4` at its four corners. -/
private theorem pointMeasure_corner (hσ : H.IsCrossingSign σ) (h : H.IsEmptyRectangle σ x y c k l)
    {i₀ j₀ : ℕ} (hi₀ : i₀ = 0 ∨ i₀ = k) (hj₀ : j₀ = 0 ∨ j₀ = l) :
    H.pointMeasure (H.gridDomain σ c k l) (H.gridCorner σ c i₀ j₀).point = 1 / 4 := by
  classical
  have hk := h.width_pos
  have hl := h.height_pos
  -- An end of a segment is the end of exactly one of its unit segments.
  have hsum {m m₀ : ℕ} (hm : 0 < m) (hm₀ : m₀ = 0 ∨ m₀ = m) :
      ∑ i ∈ range m, ((if i = m₀ then 1 else 0) + if i + 1 = m₀ then 1 else 0 : ℤ) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [sum_add_distrib]
    rcases hm₀ with rfl | rfl
    · simp
    · simp [Nat.succ_eq_add_one, sum_ite_eq']
  have hiff {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
      (H.gridCorner σ c i j).point = (H.gridCorner σ c i₀ j₀).point ↔ i = i₀ ∧ j = j₀ :=
    ⟨h.eq_of_point_eq i hi j hj i₀ (by omega) j₀ (by omega), by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [h.isSquareGrid.pointMeasure_gridDomain hσ]
  congr 1
  rw [Int.cast_eq_one]
  refine Eq.trans ?_ ((congrArg₂ _ (hsum hk hi₀) (hsum hl hj₀)).trans (one_mul 1))
  rw [sum_mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  simp only [hiff hi.le hj.le, hiff hi hj.le, hiff hi.le hj, hiff hi hj, ite_and]
  split_ifs <;> simp

/-- The point measure of the domain of a rectangle vanishes at the points outside it. -/
private theorem pointMeasure_eq_zero (hσ : H.IsCrossingSign σ)
    (h : H.IsEmptyRectangle σ x y c k l) {p : Point}
    (hp : ∀ i ≤ k, ∀ j ≤ l, (H.gridCorner σ c i j).point ≠ p) :
    H.pointMeasure (H.gridDomain σ c k l) p = 0 := by
  classical
  rw [h.isSquareGrid.pointMeasure_gridDomain hσ, sum_eq_zero, Int.cast_zero, zero_div]
  refine fun i hi => sum_eq_zero fun j hj => ?_
  rw [mem_range] at hi hj
  simp [hp i hi.le j hj.le, hp (i + 1) hi j hj.le, hp i hi.le (j + 1) hj, hp (i + 1) hi (j + 1) hj]

variable [Fintype Region]

/-- **The domain of an empty embedded rectangle from `x` to `y` is counted by the hat differential
from `x` to `y`** when the regions of the rectangle have Euler characteristic one. The rest of the
diagram need not be nice. -/
theorem gridDomain_mem_hatDomains (hσ : H.IsCrossingSign σ) (h : H.IsEmptyRectangle σ x y c k l)
    (hχ : ∀ i < k, ∀ j < l, χ (H.regionAt (H.gridCorner σ c i j)) = 1) :
    H.gridDomain σ c k l ∈ H.hatDomains χ x y := by
  classical
  -- The domain has Euler measure zero, and point measure `1 / 4` at its four corners, so its
  -- Maslov index is one.
  refine mem_hatDomains_iff.mpr ⟨h.isDomainBetween hσ, fun z =>
    gridDomain_eq_zero fun i hi j hj e => h.basepoint_ne i hi j hj z e.symm, gridDomain_nonneg, ?_⟩
  obtain ⟨a, b, hab, hxa, hxb, hya, hyb, hxy⟩ := h.exists_corners
  have hout (i : Fin n) (hi : i ≠ a ∧ i ≠ b) :
      H.pointMeasure (H.gridDomain σ c k l) (H.point x i) = 0 := by
    refine h.pointMeasure_eq_zero hσ fun i' hi' j' hj' e => ?_
    rcases h.empty i' hi' j' hj' i e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [gridCorner_zero_zero, ← hxa] at e
      exact hi.1 (by simpa using congrArg H.alpha e.symm)
    · exact hi.2 (by simpa using congrArg H.alpha (e.symm.trans hxb.symm))
  rw [maslovIndex_apply, h.isSquareGrid.eulerMeasure_gridDomain hχ,
    generatorPointMeasure_apply, generatorPointMeasure_apply,
    sum_eq_add a b hab (fun i _ hi => hout i hi) (by simp) (by simp),
    sum_eq_add a b hab (fun i _ hi => by rw [← hxy i hi.1 hi.2, hout i hi]) (by simp) (by simp),
    hxa, hxb, hya, hyb, h.pointMeasure_corner hσ (.inr rfl) (.inr rfl),
    h.pointMeasure_corner hσ (.inr rfl) (.inl rfl), h.pointMeasure_corner hσ (.inl rfl) (.inr rfl)]
  have hc := h.pointMeasure_corner hσ (.inl rfl) (.inl rfl)
  rw [gridCorner_zero_zero] at hc
  rw [hc]
  norm_num

end IsEmptyRectangle

/-! ### The domains moving two points in a nice diagram -/

/-- A swept rectangle in a domain from `x` to `y` moving two points runs from some generator `x'` to
`y`. The last corner of the rectangle is on the right curves to be the second point of `x`, but it
is not known yet to be that point. -/
private theorem IsSwept.exists_isEmptyRectangle [DecidableEq Point] (h : IsSwept H σ c k l D)
    (hD : H.IsDomainBetween x y D) (hz : ∀ z, D (H.basepoint z) = 0)
    (hm : hammingDist (H.point x) (H.point y) = 2)
    (hfix : ∀ i, H.point x i = H.point y i → H.pointMeasure D (H.point x i) = 0)
    {a : Fin n} (hxa : H.point x a = c.point) : ∃ x', H.IsEmptyRectangle σ x' y c k l := by
  have hk := h.width_pos
  have hαa : H.alpha c.point = a := by rw [← hxa, H.point_apply, H.alpha_coe]
  obtain ⟨hya, hay⟩ := hD.alphaArcBoundary_alphaBoundary_eq_one_iff.mp h.corner_width
  rw [alpha_point_gridCorner, gridCorner_zero_zero, hαa] at hya hay
  obtain ⟨hyb, hby⟩ := hD.alphaArcBoundary_alphaBoundary_eq_one_iff.mp h.corner_height
  set b := H.alpha (H.gridCorner σ c 0 l).point with hb
  have hab : a ≠ b := fun e => by
    rw [← e, hya] at hyb
    have := h.eq_of_point_eq le_rfl l.zero_le k.zero_le le_rfl hyb
    omega
  -- The generators agree on the other curves.
  have hxy (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) : H.point x i = H.point y i := by
    by_contra hi
    have hS : ({a, b, i} : Finset (Fin n)) ⊆
        ({i | H.point x i ≠ H.point y i} : Finset (Fin n)) := by
      simp [insert_subset_iff, -HeegaardIntersectionSystem.point_apply, hay, hby, hi]
    have := card_le_card hS
    rw [card_insert_of_notMem (by simp [hab, hia.symm]), card_pair hib.symm] at this
    exact absurd (this.trans hm.le) (by omega)
  -- The last corner is on the two curves of the second point of `x`, so it can replace it.
  have hβ (g : H.Generator) (i : Fin n) : H.beta (H.point g i) = g.1 i := by
    rw [H.point_apply, H.beta_coe]
  have hβb : x.1 b = y.1 a := H.fst_eq_of_forall_ne hxy (by
    rw [← hβ, ← hβ, hyb, hxa, beta_point_gridCorner_zero])
  have hαq : H.alpha (H.gridCorner σ c k l).point = b := H.alpha_point_gridCorner σ c k l
  obtain ⟨x', hx'⟩ := H.exists_point_eq_update x (q := (H.gridCorner σ c k l).point) (by
    rw [hαq, hβb, h.grid.isQuadGrid.beta_point_gridCorner h.sign le_rfl le_rfl, ← hya, hβ])
  rw [hαq] at hx'
  refine ⟨x', hk, h.height_pos, h.isPositive, h.grid, fun i hi j hj z e => ?_,
    fun i hi j hj i' hi' j' hj' => h.eq_of_point_eq hi hj hi' hj',
    ⟨a, b, hab, by rw [hx', Function.update_of_ne hab, hxa], by rw [hx', Function.update_self],
      hya, hyb, fun i hia hib => by rw [hx', Function.update_of_ne hib, hxy i hia hib]⟩,
    fun i hi j hj t e => ?_⟩
  · have := h.one_le i hi j hj
    rw [← e, hz] at this
    omega
  · rw [hx'] at e
    by_cases htb : t = b
    · rw [htb, Function.update_self] at e
      exact .inr (h.eq_of_point_eq hi hj le_rfl le_rfl e.symm)
    · rw [Function.update_of_ne htb] at e
      by_cases hta : t = a
      · rw [hta, hxa, ← H.gridCorner_zero_zero σ c] at e
        exact .inl (h.eq_of_point_eq hi hj k.zero_le l.zero_le e.symm)
      · obtain ⟨d, hd, hd₁⟩ := h.exists_one_le hi hj
        have := (H.pointMeasure_eq_zero_iff_regionAt h.convex.nonneg _).mp
          (hfix t (hxy t hta htb)) d (hd.trans e.symm)
        omega

variable [Fintype Region]

/-- In a nice diagram in which the regions without basepoints have connected boundary, the regions
of a counted domain moving two points are squares. -/
private theorem IsNice.isSquareAt_of_mem_hatDomains [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 2) {d : Corner Point}
    (hd : 1 ≤ D (H.regionAt d)) : H.IsSquareAt σ d := by
  obtain ⟨hD, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have hr (z : Basepoint) : H.basepoint z ≠ H.regionAt d := fun e => by
    rw [← e, hz] at hd
    omega
  have he := (hN.eulerMeasure_eq_zero_iff hD0 hz).mp
    (hN.eulerMeasure_eq_zero_of_hammingDist_eq_two hD hD0 hz hm hμ.le) (H.regionAt d)
  refine hN.isSquareAt hσ hr fun h2 => ?_
  have := he h2
  omega

/-- **The counted domains moving two points are empty embedded rectangles**
(Sarkar and Wang; Ozsváth, Stipsicz and Szabó). In a nice diagram in which the regions without
basepoints have connected boundary, let `D` be a domain counted by the hat differential from `x` to
`y`, which differ on two `α`-curves. Then `D` is the domain of an empty embedded rectangle from `x`
to `y`. -/
theorem IsNice.exists_isEmptyRectangle [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 2) :
    ∃ c k l, H.IsEmptyRectangle σ x y c k l ∧ H.gridDomain σ c k l = D := by
  obtain ⟨hDd, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have hle := hN.maslovIndex_le_eulerMeasure_add_half_hammingDist_of_hammingDist_eq_two hD0 hz hm
    hμ.le
  have hsq (d : Corner Point) := hN.isSquareAt_of_mem_hatDomains hσ hD hm (d := d)
  obtain ⟨a, ha⟩ : ∃ a, H.point x a ≠ H.point y a := by
    by_contra! h
    rw [funext h, hammingDist_self] at hm
    omega
  obtain ⟨c, hca, hc, hc₁⟩ := hDd.exists_isPositive_one_le hD0 ha
  obtain ⟨k, l, hS⟩ := exists_isSwept hσ.isCrossingSign (hDd.hasConvexCorners hD0 hle) hsq hc hc₁
    (by rw [hca, hDd.alphaArcBoundary_alphaBoundary_point_left ha]; omega)
  -- The swept rectangle is a counted domain to `y` below `D`, so it starts at `x` and is `D`.
  obtain ⟨x', hR⟩ := hS.exists_isEmptyRectangle hDd hz hm
    (fun i hi => hDd.pointMeasure_point_eq_zero_of_maslovIndex_le χ hD0 hle hi) hca.symm
  have hmem := hR.gridDomain_mem_hatDomains hS.sign fun i hi j hj =>
    (isNice_iff.mp hN _ (hR.basepoint_ne i hi j hj)).1
  have hRD := hR.gridDomain_le hS.sign hD0 hS.one_le
  obtain rfl := hN.left_eq_of_mem_hatDomains_of_le hD hmem hRD
  exact ⟨c, k, l, hR, ((hN.weaklyAdmissibleAt y).eq_of_mem_hatDomains_of_le hD hmem hRD).symm⟩

/-- **The hat differential counts empty embedded rectangles.** In a nice diagram in which the
regions without basepoints have connected boundary, the domains counted by the hat differential
between two generators which differ on two `α`-curves are exactly the domains of the empty embedded
rectangles from the first to the second. No admissibility is assumed. -/
theorem IsNice.mem_hatDomains_iff_exists_isEmptyRectangle [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hm : hammingDist (H.point x) (H.point y) = 2) :
    D ∈ H.hatDomains χ x y ↔ ∃ c k l, H.IsEmptyRectangle σ x y c k l ∧ H.gridDomain σ c k l = D :=
  ⟨fun hD => hN.exists_isEmptyRectangle hσ hD hm, fun ⟨_, _, _, hR, hD⟩ =>
    hD ▸ hR.gridDomain_mem_hatDomains hσ.isCrossingSign fun i hi j hj =>
      (isNice_iff.mp hN _ (hR.basepoint_ne i hi j hj)).1⟩

end HeegaardRegionSystem

end TauCeti
