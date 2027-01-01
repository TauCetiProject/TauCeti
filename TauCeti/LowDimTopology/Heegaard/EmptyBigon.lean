/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Rectangle
import TauCeti.LowDimTopology.Heegaard.Bigon
import TauCeti.LowDimTopology.Heegaard.Nice.NonSquareRegion
import TauCeti.InformationTheory.Hamming

/-!
# Empty embedded bigons in a nice Heegaard diagram

In a nice Heegaard diagram every region without basepoints is a bigon or a square. The hat
differential `TauCeti.HeegaardRegionSystem.hatDifferential` counts nonnegative domains `D` of Maslov
index one avoiding the basepoints. This file proves that the counted domains from a generator `x` to
a generator `y` which differs from `x` on one `α`-curve are exactly the empty embedded bigons from
`x` to `y`. With the description of the domains moving two points in
`TauCeti.LowDimTopology.Heegaard.Rectangle`, the counted domains are exactly the empty embedded
bigons and the empty embedded rectangles (Sarkar and Wang; Ozsváth, Stipsicz and Szabó). They are
thus found by inspecting the diagram. No admissibility hypothesis is needed.

**Bigons.** An embedded bigon in a nice diagram is a union of squares and one bigon region. Write
`F(i, j)` for the corner reached from its corner `c` by `j` steps along the `β`-curves and `i` steps
along the `α`-curves (`TauCeti.HeegaardRegionSystem.gridCorner`). The bigon
(`TauCeti.HeegaardRegionSystem.IsEmptyBigon`) consists of

* a `(2 * k + 1) × l` grid of squares, whose first row lies along its `α`-side; and
* a last row of `k` squares and the bigon region, at `F(k, l)`. This row is folded there: the
  quadrants `F(i, l)` and `F(j, l)` with `i + j = 2 * k + 1` are at the two ends of a `β`-arc across
  the row (`TauCeti.HeegaardRegionSystem.IsCrossingSign.alphaStep_pow_eq_opposite_betaStep`).

Its two corners are at `F(0, 0)`, used by `x`, and at `F(2 * k + 1, 0)`, used by `y`. The points of
the closed grid are distinct, the regions contain no basepoints, the two generators agree elsewhere,
and `x` uses no other point of the closed bigon. The domain
`TauCeti.HeegaardRegionSystem.bigonDomain` is the sum of the regions, which are distinct.

**The proof.** A counted domain `D` moving one point covers a bigon region
(`TauCeti.HeegaardRegionSystem.IsNice.exists_cornerCount_eq_two`). So the index estimate is an
equality: `D` covers one bigon region, once, it has a convex corner at each of the two moved points,
and it vanishes near the other points of `x` (`TauCeti.LowDimTopology.Heegaard.Nice`).

* *Sweeping out the bigon.* Start from the quadrant of `D` at the moved point of `x`. The boundary
  of `D` follows the `α`- and the `β`-curve from there up to the moved point of `y`. The rows
  explored from the `α`-side stay in `D` as long as they consist of squares. If none of them met the
  bigon, they would sweep out a rectangle, and `D` would have two corners at points of `y`.
* *The fold is in the middle.* The multiplicities along the row with the bigon are those along the
  first row, up to a constant, and they are symmetric with respect to the fold. So the first row
  leaves `D` after `2 * k + 1` steps.
* *The bigon is embedded, and it is `D`.* This is proved as for rectangles.

As there, the boundary of every region without basepoints is assumed to be connected, for the given
signs of the crossings (`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`).

This description of the counted domains is used in
`TauCeti.LowDimTopology.Heegaard.Nice.DifferentialSquared` to prove that the hat differential of a
nice diagram squares to zero, when the regions without basepoints have connected boundary and every
component of the complement of the `α`-curves and of the `β`-curves contains a basepoint.

## Main definitions

* `TauCeti.HeegaardRegionSystem.bigonDomain`: the sum of the regions of a bigon.
* `TauCeti.HeegaardRegionSystem.IsEmptyBigon`: the empty embedded bigons from `x` to `y`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsEmptyBigon.bigonDomain_mem_hatDomains`: an empty embedded bigon
  whose regions have Euler characteristic one is counted by the hat differential.
* `TauCeti.HeegaardRegionSystem.IsNice.exists_isEmptyBigon`: a counted domain moving one point is an
  empty embedded bigon.
* `TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_iff_exists_isEmptyBigon`: the resulting
  description of the counted domains moving one point.
* `TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_iff`: the counted domains are exactly the
  empty embedded bigons and the empty embedded rectangles.
* `TauCeti.HeegaardRegionSystem.IsNice.le_one_of_mem_hatDomains`: the counted domains have
  multiplicities zero and one.
* `TauCeti.HeegaardRegionSystem.IsNice.hasConvexCorners_of_mem_hatDomains`,
  `TauCeti.HeegaardRegionSystem.IsNice.regionAt_eq_zero_of_mem_hatDomains`: the counted domains have
  convex corners, and vanish near the points which they do not move.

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
  {H : HeegaardRegionSystem n Point Region Basepoint} {σ : Point → Bool} {c : Corner Point}
  {k l : ℕ} {D : Region → ℤ} {x y : H.Generator}

/-! ### Empty embedded bigons -/

variable [DecidableEq Region]

variable (H σ) in
/-- The domain of the bigon explored from the corner `c`: the regions of a `(2 * k + 1) × l` grid,
and the first `k + 1` regions of the next row, which is folded at the last of them. -/
def bigonDomain (c : Corner Point) (k l : ℕ) : Region → ℤ :=
  H.gridDomain σ c (2 * k + 1) l + H.gridDomain σ (H.gridCorner σ c 0 l) (k + 1) 1

theorem bigonDomain_def : H.bigonDomain σ c k l =
    H.gridDomain σ c (2 * k + 1) l + H.gridDomain σ (H.gridCorner σ c 0 l) (k + 1) 1 :=
  (rfl)

/-- The bigon explored in zero steps is the region of the corner. -/
@[simp]
theorem bigonDomain_zero_zero : H.bigonDomain σ c 0 0 = Pi.single (H.regionAt c) 1 := by
  simp [bigonDomain_def, gridDomain_def]

theorem bigonDomain_nonneg : 0 ≤ H.bigonDomain σ c k l :=
  add_nonneg gridDomain_nonneg gridDomain_nonneg

/-- The domain of a bigon vanishes outside the regions explored. -/
theorem bigonDomain_eq_zero {r : Region}
    (h : ∀ i < 2 * k + 1, ∀ j ≤ l, H.regionAt (H.gridCorner σ c i j) ≠ r) :
    H.bigonDomain σ c k l r = 0 := by
  rw [bigonDomain_def, Pi.add_apply, gridDomain_eq_zero fun i hi j hj => h i hi j hj.le,
    gridDomain_eq_zero, add_zero]
  intro i hi j hj
  obtain rfl : j = 0 := by omega
  rw [gridCorner_gridCorner_zero_left, zero_add]
  exact h i (by omega) l le_rfl

/-- The domain of a bigon: a grid, the squares of the folded row, and the region where it is
folded. -/
theorem bigonDomain_eq_add_single : H.bigonDomain σ c k l = H.gridDomain σ c (2 * k + 1) l +
    (H.gridDomain σ (H.gridCorner σ c 0 l) k 1 +
      Pi.single (H.regionAt (H.gridCorner σ c k l)) 1) := by
  rw [bigonDomain_def, gridDomain_def (k := k + 1), sum_range_succ, sum_range_one,
    gridCorner_gridCorner_zero_left, zero_add, ← gridDomain_def]

variable [Fintype Point]

/-- The row folded at a bigon: the corners at the two ends of a `β`-arc across it. -/
theorem gridCorner_eq_opposite_betaStep (hσ : H.IsCrossingSign σ)
    (hsq : ∀ i < k, H.IsSquareAt σ (H.gridCorner σ c i l))
    (h2 : H.cornerCount (H.regionAt (H.gridCorner σ c k l)) = 2) {i j : ℕ}
    (hij : i + j = 2 * k + 1) :
    H.gridCorner σ c j l = (H.betaStep σ (H.gridCorner σ c i l)).opposite := by
  have e (i : ℕ) : H.gridCorner σ c i l = (H.alphaStep ^ i) (H.gridCorner σ c 0 l) := by
    rw [← gridCorner_zero_right, gridCorner_gridCorner_zero_left, zero_add]
  rw [e i, e j]
  exact hσ.alphaStep_pow_eq_opposite_betaStep (fun i hi => e i ▸ hsq i hi) (e k ▸ h2) hij

/-- The row folded at a bigon runs through the same regions before and after the bigon. -/
private theorem regionAt_gridCorner_eq (hσ : H.IsCrossingSign σ)
    (hsq : ∀ i < k, H.IsSquareAt σ (H.gridCorner σ c i l))
    (h2 : H.cornerCount (H.regionAt (H.gridCorner σ c k l)) = 2) {i j : ℕ} (hij : i + j = 2 * k) :
    H.regionAt (H.gridCorner σ c j l) = H.regionAt (H.gridCorner σ c i l) := by
  rw [← regionAt_crossBeta_gridCorner_succ,
    gridCorner_eq_opposite_betaStep hσ hsq h2 (i := i) (by omega), crossBeta_opposite,
    hσ.regionAt_crossAlpha_betaStep]

variable (H σ) in
/-- **An empty embedded bigon** from the generator `x` to the generator `y`. It is explored from its
corner `c` at a point of `x` by a `(2 * k + 1) × l` grid of squares and one more row, which consists
of `k` squares and a region with two corners, where it is folded. The conditions are:

* the points of the closed grid are distinct, so that the closed bigon is embedded;
* no region contains a basepoint;
* the generators `x` and `y` differ on one `α`-curve, where `x` uses the corner `(0, 0)` and `y`
  uses the corner `(2 * k + 1, 0)`;
* the closed bigon contains no other points of `x`, so it is empty.

For `k = l = 0` the bigon is a single region with two corners. -/
structure IsEmptyBigon (x y : H.Generator) (c : Corner Point) (k l : ℕ) : Prop where
  /-- The bigon runs from `x` to `y`, not from `y` to `x`. -/
  isPositive : c.IsPositive
  /-- The rows before the last one consist of squares. -/
  isSquareGrid : H.IsSquareGrid σ c (2 * k + 1) l
  /-- The last row consists of squares up to its fold. -/
  isSquareAt : ∀ i < k, H.IsSquareAt σ (H.gridCorner σ c i l)
  /-- The last row is folded at a region with two corners. -/
  cornerCount_eq_two : H.cornerCount (H.regionAt (H.gridCorner σ c k l)) = 2
  /-- The bigon contains no basepoint. -/
  basepoint_ne : ∀ i < 2 * k + 1, ∀ j ≤ l, ∀ z,
    H.basepoint z ≠ H.regionAt (H.gridCorner σ c i j)
  /-- The closed bigon is embedded. -/
  eq_of_point_eq : ∀ i ≤ 2 * k + 1, ∀ j ≤ l, ∀ i' ≤ 2 * k + 1, ∀ j' ≤ l,
    (H.gridCorner σ c i j).point = (H.gridCorner σ c i' j').point → i = i' ∧ j = j'
  /-- The generators use the two corners of the bigon, and agree elsewhere. -/
  exists_corners : ∃ a, H.point x a = c.point ∧
    H.point y a = (H.gridCorner σ c (2 * k + 1) 0).point ∧ ∀ i, i ≠ a → H.point x i = H.point y i
  /-- The bigon contains no point of `x` other than its corner. -/
  empty : ∀ i ≤ 2 * k + 1, ∀ j ≤ l, ∀ a, H.point x a = (H.gridCorner σ c i j).point →
    i = 0 ∧ j = 0

namespace IsEmptyBigon

/-- The quadrants of the regions of a bigon. -/
private theorem of_regionAt_eq (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l) {i j : ℕ}
    (hi : i < 2 * k + 1) (hj : j ≤ l) {e : Corner Point}
    (he : H.regionAt e = H.regionAt (H.gridCorner σ c i j)) :
    e = H.gridCorner σ c i j ∨ (j = l ∧ e = H.gridCorner σ c (2 * k - i) l) ∨
      ∃ i' ≤ 2 * k + 1, ∃ j' ≤ l, 0 < i' ∧ e = (H.gridCorner σ c i' j').crossBeta ∨
        0 < j' ∧ e = (H.gridCorner σ c i' j').crossAlpha ∨
          0 < i' ∧ 0 < j' ∧ e = (H.gridCorner σ c i' j').opposite := by
  have hfold {i j : ℕ} := gridCorner_eq_opposite_betaStep hσ h.isSquareAt h.cornerCount_eq_two
    (i := i) (j := j)
  -- The last row up to its fold.
  have hrow {i : ℕ} (hi : i ≤ k) (he : H.regionAt e = H.regionAt (H.gridCorner σ c i l)) :
      e = H.gridCorner σ c i l ∨ e = H.gridCorner σ c (2 * k - i) l ∨
        ∃ i' ≤ 2 * k + 1, 0 < i' ∧ e = (H.gridCorner σ c i' l).crossBeta := by
    rcases hi.lt_or_eq with hi | rfl
    · rcases ((h.isSquareAt i hi).regionAt_eq_iff hσ).mp he with e | e | e | e
      · exact .inl e
      · exact .inr (.inr ⟨i + 1, by omega, i.succ_pos, by rw [e, gridCorner_succ_left]⟩)
      · refine .inr (.inr ⟨2 * k + 1 - i, by omega, by omega, ?_⟩)
        rw [e, hfold (i := i) (j := 2 * k + 1 - i) (by omega), crossBeta_opposite]
      · refine .inr (.inl ?_)
        rw [e, ← gridCorner_succ_left, hfold (i := i + 1) (j := 2 * k - i) (by omega)]
    · rcases (regionAt_eq_iff_of_cornerCount_eq_two h.cornerCount_eq_two).mp he with e | e
      · exact .inl e
      · exact .inr (.inr ⟨i + 1, by omega, i.succ_pos, by rw [e, gridCorner_succ_left]⟩)
  rcases hj.lt_or_eq with hj | rfl
  · have hs := isSquareGrid_iff.mp h.isSquareGrid i hi j hj
    rcases (hs.regionAt_eq_iff hσ).mp he with e | e | e | e
    · exact .inl e
    · exact .inr (.inr ⟨i + 1, hi, j, hj.le, .inl ⟨i.succ_pos, by rw [e, gridCorner_succ_left]⟩⟩)
    · exact .inr (.inr ⟨i, hi.le, j + 1, hj, .inr (.inl ⟨j.succ_pos, by
        rw [e, h.isSquareGrid.isQuadGrid.gridCorner_succ_right hσ hi.le hj]⟩)⟩)
    · exact .inr (.inr ⟨i + 1, hi, j + 1, hj, .inr (.inr ⟨i.succ_pos, j.succ_pos, by
        rw [e, h.isSquareGrid.isQuadGrid.gridCorner_succ_right hσ hi hj, gridCorner_succ_left]⟩)⟩)
  · rcases le_or_gt i k with hik | hik
    · rcases hrow hik he with e | e | ⟨i', hi', h₀, e⟩
      · exact .inl e
      · exact .inr (.inl ⟨rfl, e⟩)
      · exact .inr (.inr ⟨i', hi', j, le_rfl, .inl ⟨h₀, e⟩⟩)
    · rw [regionAt_gridCorner_eq hσ h.isSquareAt h.cornerCount_eq_two (i := 2 * k - i)
        (by omega)] at he
      rcases hrow (by omega) he with e | e | ⟨i', hi', h₀, e⟩
      · exact .inr (.inl ⟨rfl, e⟩)
      · exact .inl (by rwa [show 2 * k - (2 * k - i) = i by omega] at e)
      · exact .inr (.inr ⟨i', hi', j, le_rfl, .inl ⟨h₀, e⟩⟩)

/-- The regions of an embedded bigon are distinct, except that the last row runs twice through the
regions before its fold. -/
theorem eq_or_add_eq_of_regionAt_eq (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l)
    {i j i' j' : ℕ} (hi : i < 2 * k + 1) (hj : j ≤ l) (hi' : i' < 2 * k + 1) (hj' : j' ≤ l)
    (e : H.regionAt (H.gridCorner σ c i j) = H.regionAt (H.gridCorner σ c i' j')) :
    j = j' ∧ (i = i' ∨ j = l ∧ i + i' = 2 * k) := by
  have hp (i j : ℕ) := (H.isPositive_gridCorner σ c i j).mpr h.isPositive
  rcases h.of_regionAt_eq hσ hi' hj' e with e | ⟨rfl, e⟩ |
    ⟨i₁, hi₁, j₁, hj₁, ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩⟩
  · have := h.eq_of_point_eq i hi.le j hj i' hi'.le j' hj' (congrArg Corner.point e)
    omega
  · have := h.eq_of_point_eq i hi.le j hj _ (by omega) _ le_rfl (congrArg Corner.point e)
    omega
  · have := hp i j
    simp [e, hp i₁ j₁] at this
  · have := hp i j
    simp [e, hp i₁ j₁] at this
  · obtain ⟨rfl, rfl⟩ := h.eq_of_point_eq i hi.le j hj i₁ hi₁ j₁ hj₁
      (by rw [e, point_opposite])
    exact absurd e.symm (opposite_ne _)

/-- The domain of an embedded bigon has multiplicities zero and one. -/
theorem bigonDomain_le_one (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l) :
    H.bigonDomain σ c k l ≤ 1 := fun r => by
  have h₁ : H.gridDomain σ c (2 * k + 1) l r ≤ 1 := by
    rw [gridDomain_apply]
    refine mod_cast card_le_one.mpr ?_
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp'
    simp only [mem_filter, mem_product, mem_range] at hp hp'
    have := h.eq_or_add_eq_of_regionAt_eq hσ hp.1.1 hp.1.2.le hp'.1.1 hp'.1.2.le
      (hp.2.trans hp'.2.symm)
    exact Prod.ext (by omega) this.1
  have h₂ : H.gridDomain σ (H.gridCorner σ c 0 l) (k + 1) 1 r ≤ 1 := by
    rw [gridDomain_apply]
    refine mod_cast card_le_one.mpr ?_
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp'
    simp only [mem_filter, mem_product, mem_range, Nat.lt_one_iff] at hp hp'
    obtain ⟨⟨hi, rfl⟩, hr⟩ := hp
    obtain ⟨⟨hi', rfl⟩, hr'⟩ := hp'
    rw [gridCorner_gridCorner_zero_left, zero_add] at hr hr'
    have := h.eq_or_add_eq_of_regionAt_eq hσ (by omega) le_rfl (by omega) le_rfl (hr.trans hr'.symm)
    exact Prod.ext (by omega) rfl
  rw [bigonDomain_def, Pi.add_apply, Pi.one_apply]
  by_cases hr : ∃ i < 2 * k + 1, ∃ j < l, H.regionAt (H.gridCorner σ c i j) = r
  · obtain ⟨i, hi, j, hj, rfl⟩ := hr
    rwa [gridDomain_eq_zero (c := H.gridCorner σ c 0 l), add_zero]
    intro i' hi' j' hj' e
    obtain rfl : j' = 0 := by omega
    rw [gridCorner_gridCorner_zero_left, zero_add] at e
    have := h.eq_or_add_eq_of_regionAt_eq hσ (by omega) le_rfl hi hj.le e
    omega
  · push Not at hr
    rwa [gridDomain_eq_zero hr, zero_add]

/-- The domain of a bigon has nonzero multiplicity on its regions. -/
theorem one_le_bigonDomain (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l) {i j : ℕ}
    (hi : i < 2 * k + 1) (hj : j ≤ l) :
    1 ≤ H.bigonDomain σ c k l (H.regionAt (H.gridCorner σ c i j)) := by
  have hrow {i : ℕ} (hi : i ≤ k) :
      1 ≤ H.bigonDomain σ c k l (H.regionAt (H.gridCorner σ c i l)) := by
    have h₁ := one_le_gridDomain (H := H) (σ := σ) (c := H.gridCorner σ c 0 l)
      (Nat.lt_succ_of_le hi) one_pos
    rw [gridCorner_gridCorner_zero_left, zero_add] at h₁
    exact le_add_of_nonneg_of_le (gridDomain_nonneg _) h₁
  rcases hj.lt_or_eq with hj | rfl
  · exact le_add_of_le_of_nonneg (one_le_gridDomain hi hj) (gridDomain_nonneg _)
  · rcases le_or_gt i k with hik | hik
    · exact hrow hik
    · rw [regionAt_gridCorner_eq hσ h.isSquareAt h.cornerCount_eq_two (i := 2 * k - i) (by omega)]
      exact hrow (by omega)

/-- A nonnegative domain of nonzero multiplicity on the regions of an embedded bigon is at least the
domain of the bigon. -/
theorem bigonDomain_le (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l) (hD0 : 0 ≤ D)
    (hD : ∀ i < 2 * k + 1, ∀ j ≤ l, 1 ≤ D (H.regionAt (H.gridCorner σ c i j))) :
    H.bigonDomain σ c k l ≤ D := fun r => by
  by_cases hr : ∃ i < 2 * k + 1, ∃ j ≤ l, H.regionAt (H.gridCorner σ c i j) = r
  · obtain ⟨i, hi, j, hj, rfl⟩ := hr
    exact (h.bigonDomain_le_one hσ _).trans (hD i hi j hj)
  · push Not at hr
    exact (bigonDomain_eq_zero hr).trans_le (hD0 r)

/-- The generators joined by a bigon differ exactly on the `α`-curve of its corner. -/
theorem point_ne_iff (h : H.IsEmptyBigon σ x y c k l) (i : Fin n) :
    H.point x i ≠ H.point y i ↔ i = H.alpha c.point := by
  obtain ⟨a, hxa, hya, hxy⟩ := h.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  refine ⟨fun hi => by_contra fun hia => hi (hxy i hia), ?_⟩
  rintro rfl e
  rw [hxa, hya] at e
  have := h.eq_of_point_eq 0 (Nat.zero_le _) 0 l.zero_le _ le_rfl 0 l.zero_le
    (by rwa [gridCorner_zero_zero])
  omega

/-- The generators joined by a bigon differ on exactly one `α`-curve. -/
theorem hammingDist_eq_one [DecidableEq Point] (h : H.IsEmptyBigon σ x y c k l) :
    hammingDist (H.point x) (H.point y) = 1 :=
  hammingDist_eq_one_iff_existsUnique.mpr
    ⟨H.alpha c.point, (h.point_ne_iff _).mpr rfl, fun i hi => (h.point_ne_iff i).mp hi⟩

/-- The last row of a bigon up to its fold is a grid of squares. -/
theorem isSquareGrid_row (h : H.IsEmptyBigon σ x y c k l) :
    H.IsSquareGrid σ (H.gridCorner σ c 0 l) k 1 :=
  isSquareGrid_iff.mpr fun i hi j hj => by
    obtain rfl : j = 0 := by omega
    rw [gridCorner_gridCorner_zero_left, zero_add]
    exact h.isSquareAt i hi

/-- The domain of a bigon from `x` to `y` is a domain from `x` to `y`. -/
theorem isDomainBetween (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l) :
    H.IsDomainBetween x y (H.bigonDomain σ c k l) := by
  classical
  obtain ⟨a, hxa, hya, hxy⟩ := h.exists_corners
  have hpos (i j : ℕ) := (H.isPositive_gridCorner σ c i j).mpr h.isPositive
  have hrow := h.isSquareGrid_row
  -- The end of a `β`-arc across the folded row is on this row again.
  have hend {i : ℕ} (hi : i ≤ k) : (H.gridCorner σ (H.gridCorner σ c 0 l) i 1).point =
      (H.gridCorner σ c (2 * k + 1 - i) l).point := by
    rw [hrow.isQuadGrid.gridCorner_succ_right hσ hi one_pos, gridCorner_gridCorner_zero_left,
      zero_add, gridCorner_eq_opposite_betaStep hσ h.isSquareAt h.cornerCount_eq_two (i := i)
        (j := 2 * k + 1 - i) (by omega), point_opposite]
  have hα : H.alphaArcBoundary (H.alphaBoundary (H.bigonDomain σ c k l)) =
      H.generatorChain y - H.generatorChain x := by
    rw [H.generatorChain_eq_sum_single, H.generatorChain_eq_sum_single, ← sum_sub_distrib,
      sum_eq_single a (fun i _ hi => by rw [hxy i hi, sub_self]) (by simp), hxa, hya,
      bigonDomain_eq_add_single, map_add, map_add, map_add, map_add,
      h.isSquareGrid.alphaArcBoundary_alphaBoundary_gridDomain hσ h.isPositive,
      hrow.alphaArcBoundary_alphaBoundary_gridDomain hσ (hpos 0 l),
      alphaArcBoundary_alphaBoundary_single_of_cornerCount_eq_two h.cornerCount_eq_two (hpos k l),
      hend k.zero_le, hend le_rfl, gridCorner_gridCorner_zero_left, zero_add,
      ← gridCorner_succ_left,
      Nat.sub_zero, show 2 * k + 1 - k = k + 1 by omega]
    abel
  refine isDomainBetween_iff.mpr ⟨hα, ?_⟩
  rw [eq_neg_of_add_eq_zero_right (H.boundary_boundary_eq_zero _), hα, neg_sub]

/-- The quadrants of the regions of a bigon are at the points of the closed grid. -/
private theorem exists_point_eq (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l)
    {i j : ℕ} (hi : i < 2 * k + 1) (hj : j ≤ l) {e : Corner Point}
    (he : H.regionAt e = H.regionAt (H.gridCorner σ c i j)) :
    ∃ i' ≤ 2 * k + 1, ∃ j' ≤ l, e.point = (H.gridCorner σ c i' j').point := by
  rcases h.of_regionAt_eq hσ hi hj he with rfl | ⟨rfl, rfl⟩ |
    ⟨i₁, hi₁, j₁, hj₁, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩
  · exact ⟨i, hi.le, j, hj, rfl⟩
  · exact ⟨_, by omega, _, le_rfl, rfl⟩
  all_goals exact ⟨i₁, hi₁, j₁, hj₁, by simp⟩

/-- The regions of a bigon have a single quadrant at each of its two corners. -/
private theorem eq_of_point_eq_corner (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l)
    {i j : ℕ} (hi : i < 2 * k + 1) (hj : j ≤ l) {e : Corner Point}
    (he : H.regionAt e = H.regionAt (H.gridCorner σ c i j)) :
    (e.point = c.point → e = c) ∧ (e.point = (H.gridCorner σ c (2 * k + 1) 0).point →
      e = (H.gridCorner σ c (2 * k + 1) 0).crossBeta) := by
  -- The places in the grid of the quadrants at the two corners.
  have h₀ {i₁ j₁ : ℕ} (hi₁ : i₁ ≤ 2 * k + 1) (hj₁ : j₁ ≤ l)
      (e' : (H.gridCorner σ c i₁ j₁).point = c.point) : i₁ = 0 ∧ j₁ = 0 :=
    h.eq_of_point_eq i₁ hi₁ j₁ hj₁ 0 (Nat.zero_le _) 0 l.zero_le (by rwa [gridCorner_zero_zero])
  have h₁ {i₁ j₁ : ℕ} (hi₁ : i₁ ≤ 2 * k + 1) (hj₁ : j₁ ≤ l)
      (e' : (H.gridCorner σ c i₁ j₁).point = (H.gridCorner σ c (2 * k + 1) 0).point) :
      i₁ = 2 * k + 1 ∧ j₁ = 0 :=
    h.eq_of_point_eq i₁ hi₁ j₁ hj₁ _ le_rfl 0 l.zero_le e'
  rcases h.of_regionAt_eq hσ hi hj he with rfl | ⟨-, rfl⟩ |
    ⟨i₁, hi₁, j₁, hj₁, ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, hp', rfl⟩⟩
  · refine ⟨fun e' => ?_, fun e' => ?_⟩
    · obtain ⟨rfl, rfl⟩ := h₀ hi.le hj e'
      exact H.gridCorner_zero_zero σ c
    · have := h₁ hi.le hj e'
      omega
  · refine ⟨fun e' => ?_, fun e' => ?_⟩
    · have := h₀ (i₁ := 2 * k - i) (by omega) le_rfl e'
      rw [this.1, this.2, gridCorner_zero_zero]
    · have := h₁ (i₁ := 2 * k - i) (by omega) le_rfl e'
      omega
  · refine ⟨fun e' => ?_, fun e' => ?_⟩
    · have := h₀ hi₁ hj₁ (by simpa using e')
      omega
    · obtain ⟨rfl, rfl⟩ := h₁ hi₁ hj₁ (by simpa using e')
      rfl
  · refine ⟨fun e' => ?_, fun e' => ?_⟩
    · have := h₀ hi₁ hj₁ (by simpa using e')
      omega
    · have := h₁ hi₁ hj₁ (by simpa using e')
      omega
  · refine ⟨fun e' => ?_, fun e' => ?_⟩
    · have := h₀ hi₁ hj₁ (by simpa using e')
      omega
    · have := h₁ hi₁ hj₁ (by simpa using e')
      omega

/-- The point measure of the domain of a bigon is `1 / 4` at its two corners. -/
theorem pointMeasure_corner (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l) :
    H.pointMeasure (H.bigonDomain σ c k l) c.point = 1 / 4 ∧
      H.pointMeasure (H.bigonDomain σ c k l) (H.gridCorner σ c (2 * k + 1) 0).point = 1 / 4 := by
  have key {d : Corner Point} {i : ℕ} (hi : i < 2 * k + 1)
      (hd : H.regionAt d = H.regionAt (H.gridCorner σ c i 0))
      (hne : ∀ e : Corner Point, e.point = d.point → e ≠ d →
        ∀ i < 2 * k + 1, ∀ j ≤ l, H.regionAt (H.gridCorner σ c i j) ≠ H.regionAt e) :
      H.pointMeasure (H.bigonDomain σ c k l) d.point = 1 / 4 := by
    have h₁ : H.bigonDomain σ c k l (H.regionAt d) = 1 :=
      le_antisymm (h.bigonDomain_le_one hσ _) (hd ▸ h.one_le_bigonDomain hσ hi l.zero_le)
    rw [pointMeasure_eq_sum_regionAt, h₁,
      bigonDomain_eq_zero (hne _ (point_crossAlpha d) (crossAlpha_ne d)),
      bigonDomain_eq_zero (hne _ (point_crossBeta d) (crossBeta_ne d)),
      bigonDomain_eq_zero (hne _ (point_opposite d) (opposite_ne d))]
    norm_num
  constructor
  · exact key (i := 0) (by omega) (by rw [gridCorner_zero_zero]) fun e he hne i hi j hj e' =>
      hne ((h.eq_of_point_eq_corner hσ hi hj e'.symm).1 he)
  · rw [← point_crossBeta]
    exact key (i := 2 * k) (by omega) (H.regionAt_crossBeta_gridCorner_succ σ c _ _)
      fun e he hne i hi j hj e' =>
        hne ((h.eq_of_point_eq_corner hσ hi hj e'.symm).2 (by simpa using he))

variable [Fintype Region] {χ : Region → ℤ}

/-- The domain of an empty embedded bigon has Euler measure `1 / 2` when its regions have Euler
characteristic one. -/
theorem eulerMeasure_bigonDomain (h : H.IsEmptyBigon σ x y c k l)
    (hχ : ∀ i < 2 * k + 1, ∀ j ≤ l, χ (H.regionAt (H.gridCorner σ c i j)) = 1) :
    H.eulerMeasure χ (H.bigonDomain σ c k l) = 1 / 2 := by
  rw [bigonDomain_eq_add_single, map_add, map_add,
    h.isSquareGrid.eulerMeasure_gridDomain fun i hi j hj => hχ i hi j hj.le,
    h.isSquareGrid_row.eulerMeasure_gridDomain fun i hi j hj => ?_, eulerMeasure_single,
    hχ k (by omega) l le_rfl, h.cornerCount_eq_two]
  · norm_num
  · obtain rfl : j = 0 := by omega
    rw [gridCorner_gridCorner_zero_left, zero_add]
    exact hχ i (by omega) l le_rfl

/-- **The domain of an empty embedded bigon from `x` to `y` is counted by the hat differential from
`x` to `y`** when the regions of the bigon have Euler characteristic one. The rest of the diagram
need not be nice. -/
theorem bigonDomain_mem_hatDomains (hσ : H.IsCrossingSign σ) (h : H.IsEmptyBigon σ x y c k l)
    (hχ : ∀ i < 2 * k + 1, ∀ j ≤ l, χ (H.regionAt (H.gridCorner σ c i j)) = 1) :
    H.bigonDomain σ c k l ∈ H.hatDomains χ x y := by
  -- The domain has Euler measure `1 / 2` (`eulerMeasure_bigonDomain`), and point measure `1 / 4`
  -- at its two corners (`pointMeasure_corner`), so its Maslov index is one.
  refine mem_hatDomains_iff.mpr ⟨h.isDomainBetween hσ, fun z =>
    bigonDomain_eq_zero fun i hi j hj e => h.basepoint_ne i hi j hj z e.symm,
    bigonDomain_nonneg, ?_⟩
  obtain ⟨a, hxa, hya, hxy⟩ := h.exists_corners
  have hout (i : Fin n) (hi : i ≠ a) :
      H.pointMeasure (H.bigonDomain σ c k l) (H.point x i) = 0 := by
    refine (H.pointMeasure_eq_zero_iff_regionAt bigonDomain_nonneg _).mpr fun e he =>
      bigonDomain_eq_zero fun i' hi' j' hj' e' => hi ?_
    obtain ⟨i₁, hi₁, j₁, hj₁, h₁⟩ := h.exists_point_eq hσ hi' hj' e'.symm
    obtain ⟨rfl, rfl⟩ := h.empty i₁ hi₁ j₁ hj₁ i (he.symm.trans h₁)
    rw [he, gridCorner_zero_zero, ← hxa] at h₁
    simpa using congrArg H.alpha h₁
  rw [maslovIndex_apply, h.eulerMeasure_bigonDomain hχ, generatorPointMeasure_apply,
    generatorPointMeasure_apply,
    sum_eq_single a (fun i _ hi => hout i hi) (by simp),
    sum_eq_single a (fun i _ hi => by rw [← hxy i hi, hout i hi]) (by simp), hxa, hya,
    (h.pointMeasure_corner hσ).1, (h.pointMeasure_corner hσ).2]
  norm_num

end IsEmptyBigon

/-! ### Sweeping out a bigon -/

variable (H σ D c) in
/-- A `N × l` grid of squares explored from the corner `c` of `D`, followed by a row with a bigon
after `k` squares. The domain `D` has convex corners, it has nonzero multiplicity on all these
regions, and the first row ends at a corner of `D` of the opposite sign. -/
private structure IsSweptRows (N k l : ℕ) : Prop where
  convex : HasConvexCorners H D
  sign : H.IsCrossingSign σ
  lt_width : k < N
  grid : H.IsSquareGrid σ c N l
  isSquareAt : ∀ i < k, H.IsSquareAt σ (H.gridCorner σ c i l)
  cornerCount_eq_two : H.cornerCount (H.regionAt (H.gridCorner σ c k l)) = 2
  eq_one : D (H.regionAt (H.gridCorner σ c k l)) = 1
  one_le : ∀ i < N, ∀ j ≤ l, 1 ≤ D (H.regionAt (H.gridCorner σ c i j))
  corner_zero : H.alphaArcBoundary (H.alphaBoundary D) c.point = -1
  corner_width : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c N 0).point = 1
  width : ∀ i < N, 0 < i → H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c i 0).point = 0
  height : ∀ j ≤ l, 0 < j → H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c 0 j).point = 0
  drop : D (H.regionAt (H.gridCorner σ c 0 l)) - D (H.regionAt (H.gridCorner σ c 0 l).crossBeta) = 1
  add_one : ∀ i ≤ N, D (H.regionAt (H.gridCorner σ c i l)) + 1 =
    D (H.regionAt (H.gridCorner σ c i 0)) + D (H.regionAt (H.gridCorner σ c 0 l))

namespace IsSweptRows

variable {N : ℕ}

/-- **The fold is in the middle of the rows.** The multiplicities along the last row agree with
those along the first one, and they are symmetric with respect to the fold. -/
private theorem width_eq (h : IsSweptRows H σ c D N k l) : N = 2 * k + 1 := by
  have hk := h.lt_width
  have h₁ := h.add_one k hk.le
  have h₂ := h.one_le k hk 0 l.zero_le
  have h₃ := h.one_le 0 (by omega) l le_rfl
  have h₄ := h.drop
  rw [h.eq_one] at h₁
  -- After `2 * k + 1` steps the row leaves the domain across the `β`-curve of `c`.
  have hout : D (H.regionAt (H.gridCorner σ c (2 * k + 1) l)) = 0 := by
    rw [gridCorner_eq_opposite_betaStep h.sign h.isSquareAt h.cornerCount_eq_two (i := 0)
      (by omega), h.sign.regionAt_opposite_betaStep]
    omega
  rcases Nat.lt_trichotomy N (2 * k + 1) with hN | hN | hN
  · -- The first row leaves the domain after `N` steps, but the last row does not.
    have h₅ : D (H.regionAt (H.gridCorner σ c N 0)) = 0 := by
      have hs := h.convex.sum_regionAt_eq_one (d := H.gridCorner σ c N 0)
        (by rw [h.corner_width]; exact one_ne_zero)
      have h₆ := h.one_le (N - 1) (by omega) 0 l.zero_le
      rw [← regionAt_crossBeta_gridCorner_succ, Nat.sub_add_cancel (by omega)] at h₆
      have := h.convex.nonneg_regionAt (H.gridCorner σ c N 0)
      have := h.convex.nonneg_regionAt (H.gridCorner σ c N 0).crossAlpha
      have := h.convex.nonneg_regionAt (H.gridCorner σ c N 0).opposite
      omega
    have h₇ := h.add_one N le_rfl
    have h₈ := h.one_le (2 * k - N) (by omega) l le_rfl
    rw [regionAt_gridCorner_eq h.sign h.isSquareAt h.cornerCount_eq_two (i := N) (by omega)] at h₈
    omega
  · exact hN
  · have := h.one_le _ hN l le_rfl
    omega

/-- `D` has no corner at the points of the closed grid other than the ends of its first row. -/
private theorem eq_zero (h : IsSweptRows H σ c D N k l) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ l)
    (hij : 0 < j ∨ 0 < i ∧ i < N) :
    H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c i j).point = 0 := by
  obtain _ | j := j
  · exact h.width i (by omega) (by omega)
  obtain _ | i := i
  · exact h.height _ hj j.succ_pos
  have h₁ := h.one_le i hi j (by omega)
  have h₂ := h.one_le i hi (j + 1) hj
  rw [← h.grid.isQuadGrid.regionAt_opposite_gridCorner_succ h.sign hi hj] at h₁
  rw [← regionAt_crossBeta_gridCorner_succ] at h₂
  rw [← point_opposite]
  exact h.convex.alphaArcBoundary_alphaBoundary_eq_zero (by simp) (opposite_ne_crossBeta _).symm h₁
    h₂

/-- **The swept bigon is embedded**: the points of the closed grid are distinct. -/
private theorem eq_of_point_eq (h : IsSweptRows H σ c D N k l) {i j i' j' : ℕ} (hi : i ≤ N)
    (hj : j ≤ l) (hi' : i' ≤ N) (hj' : j' ≤ l)
    (e : (H.gridCorner σ c i j).point = (H.gridCorner σ c i' j').point) : i = i' ∧ j = j' := by
  have h₀ := h.corner_zero
  have h₁ := h.corner_width
  refine h.grid.eq_of_point_eq h.sign (fun a ha b hb e => ?_) (fun a ha b hb _ hb₀ e => ?_)
    hi hj hi' hj' e
  · -- The closed grid does not return to the corner `c`.
    by_contra hab
    rcases Nat.lt_or_ge 0 b with hb₀ | hb₀
    · have := h.eq_zero ha hb (.inl hb₀)
      rw [e] at this
      omega
    · obtain rfl : b = 0 := by omega
      rcases ha.lt_or_eq with ha | rfl
      · have := h.eq_zero ha.le hb (.inr ⟨by omega, ha⟩)
        rw [e] at this
        omega
      · rw [e] at h₁
        omega
  · -- Move along the `α`-curves until the end of the first row.
    have := h.eq_zero (N.sub_le a) hb (.inl hb₀)
    rw [H.gridCorner_sub_eq_of_gridCorner_zero_eq σ c ha e] at this
    omega

/-- At every point of the closed grid some quadrant has nonzero multiplicity. -/
private theorem exists_one_le (h : IsSweptRows H σ c D N k l) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ l) :
    ∃ d : Corner Point, d.point = (H.gridCorner σ c i j).point ∧ 1 ≤ D (H.regionAt d) := by
  have hk := h.lt_width
  rcases hi.lt_or_eq with hi | rfl
  · exact ⟨_, rfl, h.one_le i hi j hj⟩
  · refine ⟨_, point_crossBeta _, ?_⟩
    have := h.one_le (i - 1) (by omega) j hj
    rwa [← regionAt_crossBeta_gridCorner_succ, Nat.sub_add_cancel (by omega)] at this

end IsSweptRows

variable (H σ D c) in
/-- The two sides of the domain `D` at its corner `c`: after `N` steps along the `α`-curve and `M`
steps along the `β`-curve there are corners of the opposite sign, and there are none before. All the
regions of `D` which have not two corners are squares. -/
private structure HasSides (N M : ℕ) : Prop where
  convex : HasConvexCorners H D
  sign : H.IsCrossingSign σ
  isSquareAt : ∀ d, 1 ≤ D (H.regionAt d) → H.cornerCount (H.regionAt d) ≠ 2 → H.IsSquareAt σ d
  width_pos : 0 < N
  height_pos : 0 < M
  eq_one : D (H.regionAt c) = 1
  corner_zero : H.alphaArcBoundary (H.alphaBoundary D) c.point = -1
  corner_width : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c N 0).point = 1
  corner_height : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c 0 M).point = 1
  width : ∀ i < N, D (H.regionAt (H.gridCorner σ c i 0)) -
      D (H.regionAt (H.gridCorner σ c i 0).crossAlpha) = 1 ∧
    1 ≤ D (H.regionAt (H.gridCorner σ c i 0)) ∧
    (0 < i → H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c i 0).point = 0)
  height : ∀ j < M, D (H.regionAt (H.gridCorner σ c 0 j)) -
      D (H.regionAt (H.gridCorner σ c 0 j).crossBeta) = 1 ∧
    1 ≤ D (H.regionAt (H.gridCorner σ c 0 j)) ∧
    (0 < j → H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c 0 j).point = 0)

/-- A convex corner of a domain has two sides. -/
private theorem exists_hasSides (hσ : H.IsCrossingSign σ) (hD : HasConvexCorners H D)
    (hsq : ∀ d, 1 ≤ D (H.regionAt d) → H.cornerCount (H.regionAt d) ≠ 2 → H.IsSquareAt σ d)
    (hc : c.IsPositive) (hc₁ : 1 ≤ D (H.regionAt c))
    (hc₀ : H.alphaArcBoundary (H.alphaBoundary D) c.point ≠ 0) : ∃ N M, HasSides H σ c D N M := by
  obtain ⟨N, M, hN, hM, hN₁, hM₁, hN₂, hM₂⟩ := hD.exists_sides hσ hc hc₁ hc₀
  simp only [← H.gridCorner_zero_right σ, ← gridCorner_zero_left] at hN₁ hM₁ hN₂ hM₂
  exact ⟨N, M, hD, hσ, hsq, hN, hM, hD.regionAt_eq_one hc₀ hc₁,
    hD.alphaArcBoundary_alphaBoundary_eq_neg_one hc hc₀ hc₁, hN₁, hM₁, hN₂, hM₂⟩

namespace HasSides

variable {N M : ℕ}

/-- As long as the previous rows have no bigon, the multiplicities along a row differ from those
along the first row by a constant. -/
private theorem add_one (h : HasSides H σ c D N M) (hl : l < M)
    (hno : ∀ j < l, ∀ i < N, H.cornerCount (H.regionAt (H.gridCorner σ c i j)) ≠ 2)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ l) : D (H.regionAt (H.gridCorner σ c i j)) + 1 =
      D (H.regionAt (H.gridCorner σ c i 0)) + D (H.regionAt (H.gridCorner σ c 0 j)) :=
  h.convex.regionAt_gridCorner_add_one h.sign (l := l + 1)
    (fun i hi j hj h' => h.isSquareAt _ h' (hno j (by omega) i hi)) h.eq_one
    (fun i hi => (h.width i hi).2.1) (fun j hj => (h.height j (by omega)).2.1) hi
    (Nat.lt_succ_of_le hj)

/-- As long as the previous rows have no bigon, a row has nonzero multiplicity. -/
private theorem one_le (h : HasSides H σ c D N M) (hl : l < M)
    (hno : ∀ j < l, ∀ i < N, H.cornerCount (H.regionAt (H.gridCorner σ c i j)) ≠ 2)
    (i : ℕ) (hi : i < N) (j : ℕ) (hj : j ≤ l) : 1 ≤ D (H.regionAt (H.gridCorner σ c i j)) := by
  have := h.add_one hl hno hi.le hj
  have := (h.width i hi).2.1
  have := (h.height j (hj.trans_lt hl)).2.1
  omega

/-- If the domain has a single corner of the opposite sign, then some row meets a bigon: otherwise
there would be a rectangle, with two corners of this sign. -/
private theorem exists_cornerCount_eq_two (h : HasSides H σ c D N M)
    (huniq : ∀ p q, H.alphaArcBoundary (H.alphaBoundary D) p = 1 →
      H.alphaArcBoundary (H.alphaBoundary D) q = 1 → p = q) :
    ∃ j, j < M ∧ ∃ i, i < N ∧ H.cornerCount (H.regionAt (H.gridCorner σ c i j)) = 2 := by
  by_contra! hno
  have hN := h.width_pos
  have hM := h.height_pos
  have hl : M - 1 < M := by omega
  have h₁ := h.one_le hl fun j hj => hno j (by omega)
  have hgrid : H.IsSquareGrid σ c N M := isSquareGrid_iff.mpr fun i hi j hj =>
    h.isSquareAt _ (h₁ i hi j (by omega)) (hno j hj i hi)
  have e := (eq_or_eq_opposite_of_point_eq (huniq _ _ h.corner_width h.corner_height)
    (by simp)).resolve_right
      (hgrid.gridCorner_ne_opposite h.sign le_rfl M.zero_le N.zero_le le_rfl)
  have h₂ := h₁ (N - 1) (by omega) 0 (Nat.zero_le _)
  have h₃ := h₁ 0 hN (M - 1) le_rfl
  rw [← regionAt_crossBeta_gridCorner_succ, Nat.sub_add_cancel hN] at h₂
  rw [← hgrid.isQuadGrid.regionAt_crossAlpha_gridCorner_succ h.sign N.zero_le hl,
    Nat.sub_add_cancel hM, ← e] at h₃
  have h₄ := h.convex.alphaArcBoundary_alphaBoundary_eq_zero (by simp) (crossAlpha_ne_crossBeta _)
    h₂ h₃
  have h₅ := h.corner_width
  rw [point_crossBeta] at h₄
  omega

/-- If the domain has a single corner of the opposite sign and its bigons have multiplicity one,
then rows of squares can be swept out until a row meets a bigon. -/
private theorem exists_isSweptRows (h : HasSides H σ c D N M)
    (h2 : ∀ r, H.cornerCount r = 2 → D r ≤ 1)
    (huniq : ∀ p q, H.alphaArcBoundary (H.alphaBoundary D) p = 1 →
      H.alphaArcBoundary (H.alphaBoundary D) q = 1 → p = q) :
    ∃ k l, IsSweptRows H σ c D N k l := by
  classical
  have hex := h.exists_cornerCount_eq_two huniq
  obtain ⟨hl, hex'⟩ := Nat.find_spec hex
  have hno (j : ℕ) (hj : j < Nat.find hex) (i : ℕ) (hi : i < N) :
      H.cornerCount (H.regionAt (H.gridCorner σ c i j)) ≠ 2 := fun h =>
    Nat.find_min hex hj ⟨by omega, i, hi, h⟩
  obtain ⟨hk, hk₂⟩ := Nat.find_spec hex'
  have h₁ := h.one_le hl hno
  exact ⟨Nat.find hex', Nat.find hex, {
    convex := h.convex
    sign := h.sign
    lt_width := hk
    grid := isSquareGrid_iff.mpr fun i hi j hj =>
      h.isSquareAt _ (h₁ i hi j hj.le) (hno j hj i hi)
    isSquareAt := fun i hi => h.isSquareAt _ (h₁ i (by omega) _ le_rfl) fun h =>
      Nat.find_min hex' hi ⟨by omega, h⟩
    cornerCount_eq_two := hk₂
    eq_one := le_antisymm (h2 _ hk₂) (h₁ _ hk _ le_rfl)
    one_le := h₁
    corner_zero := h.corner_zero
    corner_width := h.corner_width
    width := fun i hi => (h.width i hi).2.2
    height := fun j hj => (h.height j (by omega)).2.2
    drop := (h.height _ hl).1
    add_one := fun i hi => h.add_one hl hno hi le_rfl }⟩

end HasSides

/-! ### The domains moving one point in a nice diagram -/

variable [Fintype Region] {χ : Region → ℤ}

/-- **The counted domains moving one point are empty embedded bigons** (Sarkar and Wang;
Ozsváth, Stipsicz and Szabó). In a nice diagram in which the regions without basepoints have
connected boundary, let `D` be a domain counted by the hat differential from `x` to `y`, which
differ on one `α`-curve. Then `D` is the domain of an empty embedded bigon from `x` to `y`. -/
theorem IsNice.exists_isEmptyBigon [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 1) :
    ∃ c k l, H.IsEmptyBigon σ x y c k l ∧ H.bigonDomain σ c k l = D := by
  obtain ⟨hDd, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨a, ha, hxy⟩ := hammingDist_eq_one_iff_existsUnique.mp hm
  replace hxy (i : Fin n) (hi : i ≠ a) : H.point x i = H.point y i := not_not.mp (mt (hxy i) hi)
  have hne : x ≠ y := fun e => ha (by rw [e])
  have hz' {d : Corner Point} (hd : 1 ≤ D (H.regionAt d)) (z : Basepoint) :
      H.basepoint z ≠ H.regionAt d := fun e => by
    rw [← e, hz] at hd
    omega
  -- The domain contains a bigon, so it attains the index estimate.
  obtain ⟨r, hr, hDr⟩ := hN.exists_cornerCount_eq_two hσ hD hm
  have hle := hN.maslovIndex_le_eulerMeasure_add_half_hammingDist_of_cornerCount_eq_two hD0 hz hne
    hμ.le hr (by omega)
  have h2 (r : Region) (hr : H.cornerCount r = 2) : D r ≤ 1 :=
    (single_le_sum (fun r _ => hD0 r) (mem_filter.mpr ⟨mem_univ r, hr⟩)).trans
      (hN.sum_cornerCount_eq_two_le_one_of_ne hDd hD0 hz hne hμ.le)
  have huniq (p : Point) (hp : H.alphaArcBoundary (H.alphaBoundary D) p = 1) :
      p = H.point y a := by
    obtain ⟨h₁, h₂⟩ := hDd.alphaArcBoundary_alphaBoundary_eq_one_iff.mp hp
    rw [← h₁, not_not.mp (mt (hxy _) h₂)]
  -- Sweep out the bigon from the corner at the point of `x`.
  obtain ⟨c, hca, hc, hc₁⟩ := hDd.exists_isPositive_one_le hD0 ha
  obtain ⟨N, M, hNM⟩ := exists_hasSides hσ.isCrossingSign (hDd.hasConvexCorners hD0 hle)
    (fun d hd h => hN.isSquareAt hσ (hz' hd) h) hc hc₁
    (by rw [hca, hDd.alphaArcBoundary_alphaBoundary_point_left ha]; omega)
  obtain ⟨k, l, hS⟩ :=
    hNM.exists_isSweptRows h2 fun p q hp hq => (huniq p hp).trans (huniq q hq).symm
  obtain rfl := hS.width_eq
  have hB : H.IsEmptyBigon σ x y c k l := {
    isPositive := hc
    isSquareGrid := hS.grid
    isSquareAt := hS.isSquareAt
    cornerCount_eq_two := hS.cornerCount_eq_two
    basepoint_ne := fun i hi j hj => hz' (hS.one_le i hi j hj)
    eq_of_point_eq := fun i hi j hj i' hi' j' hj' => hS.eq_of_point_eq hi hj hi' hj'
    exists_corners := ⟨a, hca.symm, (huniq _ hS.corner_width).symm, hxy⟩
    empty := fun i hi j hj t e => by
      obtain ⟨d, hd, hd₁⟩ := hS.exists_one_le hi hj
      by_cases hta : t = a
      · exact hS.eq_of_point_eq hi hj (Nat.zero_le _) l.zero_le
          (by rw [← e, hta, ← hca, gridCorner_zero_zero])
      · have := (H.pointMeasure_eq_zero_iff_regionAt hD0 _).mp
          (hDd.pointMeasure_point_eq_zero_of_maslovIndex_le χ hD0 hle (hxy t hta)) d
          (hd.trans e.symm)
        omega }
  exact ⟨c, k, l, hB, ((hN.weaklyAdmissibleAt y).eq_of_mem_hatDomains_of_le hD
    (hB.bigonDomain_mem_hatDomains hσ.isCrossingSign fun i hi j hj =>
      (isNice_iff.mp hN _ (hB.basepoint_ne i hi j hj)).1)
    (hB.bigonDomain_le hσ.isCrossingSign hD0 hS.one_le)).symm⟩

/-- **The hat differential counts empty embedded bigons.** In a nice diagram in which the regions
without basepoints have connected boundary, the domains counted by the hat differential between two
generators which differ on one `α`-curve are exactly the domains of the empty embedded bigons from
the first to the second. No admissibility is assumed. -/
theorem IsNice.mem_hatDomains_iff_exists_isEmptyBigon [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hm : hammingDist (H.point x) (H.point y) = 1) :
    D ∈ H.hatDomains χ x y ↔ ∃ c k l, H.IsEmptyBigon σ x y c k l ∧ H.bigonDomain σ c k l = D :=
  ⟨fun hD => hN.exists_isEmptyBigon hσ hD hm, fun ⟨_, _, _, hB, hD⟩ =>
    hD ▸ hB.bigonDomain_mem_hatDomains hσ.isCrossingSign fun i hi j hj =>
      (isNice_iff.mp hN _ (hB.basepoint_ne i hi j hj)).1⟩

/-- **The domains counted in a nice diagram** (Sarkar and Wang; Ozsváth, Stipsicz and Szabó). In a
nice diagram in which the regions without basepoints have connected boundary, the domains counted by
the hat differential from `x` to `y` are exactly the domains of the empty embedded bigons and of the
empty embedded rectangles from `x` to `y`. No admissibility is assumed. -/
theorem IsNice.mem_hatDomains_iff (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ) :
    D ∈ H.hatDomains χ x y ↔
      (∃ c k l, H.IsEmptyBigon σ x y c k l ∧ H.bigonDomain σ c k l = D) ∨
        ∃ c k l, H.IsEmptyRectangle σ x y c k l ∧ H.gridDomain σ c k l = D := by
  classical
  refine ⟨fun hD => ?_, ?_⟩
  · obtain ⟨hDd, hz, hD0, hμ⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hD
    have hle := hN.hammingDist_le_two_of_maslovIndex_le_one hDd hD0 hz hμ.le
    have hne : hammingDist (H.point x) (H.point y) ≠ 0 := fun h0 => by
      obtain rfl := H.point_injective (hammingDist_eq_zero.mp h0)
      simp [hN.hatDomains_self hσ] at hD
    obtain hm | hm : hammingDist (H.point x) (H.point y) = 1 ∨
        hammingDist (H.point x) (H.point y) = 2 := by omega
    · exact .inl (hN.exists_isEmptyBigon hσ hD hm)
    · exact .inr (hN.exists_isEmptyRectangle hσ hD hm)
  · rintro (⟨c, k, l, hB, rfl⟩ | ⟨c, k, l, hR, rfl⟩)
    · exact (hN.mem_hatDomains_iff_exists_isEmptyBigon hσ hB.hammingDist_eq_one).mpr
        ⟨c, k, l, hB, rfl⟩
    · exact (hN.mem_hatDomains_iff_exists_isEmptyRectangle hσ hR.hammingDist_eq_two).mpr
        ⟨c, k, l, hR, rfl⟩

/-- In a nice diagram in which the regions without basepoints have connected boundary, the domains
counted by the hat differential have multiplicities zero and one. -/
theorem IsNice.le_one_of_mem_hatDomains (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hD : D ∈ H.hatDomains χ x y) : D ≤ 1 := by
  rcases (hN.mem_hatDomains_iff hσ).mp hD with ⟨c, k, l, hB, rfl⟩ | ⟨c, k, l, hR, rfl⟩
  · exact hB.bigonDomain_le_one hσ.isCrossingSign
  · exact hR.gridDomain_le_one hσ.isCrossingSign

/-- The counted domains of a nice diagram attain the index estimate. -/
private theorem IsNice.maslovIndex_le_of_mem_hatDomains [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y) :
    H.maslovIndex χ x y D ≤ H.eulerMeasure χ D + hammingDist (H.point x) (H.point y) / 2 := by
  obtain ⟨hDd, hz, hD0, hμ⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hD
  rcases (hN.mem_hatDomains_iff hσ).mp hD with ⟨c, k, l, hB, rfl⟩ | ⟨c, k, l, hR, rfl⟩
  · refine hN.maslovIndex_le_eulerMeasure_add_half_hammingDist_of_cornerCount_eq_two hD0 hz
      (fun e => ?_) hμ.le hB.cornerCount_eq_two ?_
    · have := hB.hammingDist_eq_one
      simp [e] at this
    · have := hB.one_le_bigonDomain hσ.isCrossingSign (i := k) (by omega) le_rfl
      omega
  · exact hN.maslovIndex_le_eulerMeasure_add_half_hammingDist_of_hammingDist_eq_two hD0 hz
      hR.hammingDist_eq_two hμ.le

/-- The domains counted in a nice diagram have convex corners. -/
theorem IsNice.hasConvexCorners_of_mem_hatDomains (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y) : HasConvexCorners H D := by
  classical
  obtain ⟨hDd, -, hD0, -⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hD
  exact hDd.hasConvexCorners hD0 (hN.maslovIndex_le_of_mem_hatDomains hσ hD)

/-- The domains counted in a nice diagram vanish near the points which they do not move. -/
theorem IsNice.regionAt_eq_zero_of_mem_hatDomains (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y) {i : Fin n}
    (hi : H.point x i = H.point y i) (hc : c.point = H.point x i) : D (H.regionAt c) = 0 := by
  classical
  obtain ⟨hDd, -, hD0, -⟩ := HeegaardRegionSystem.mem_hatDomains_iff.mp hD
  exact (H.pointMeasure_eq_zero_iff_regionAt hD0 _).mp
    (hDd.pointMeasure_point_eq_zero_of_maslovIndex_le χ hD0
      (hN.maslovIndex_le_of_mem_hatDomains hσ hD) hi) c hc

end HeegaardRegionSystem

end TauCeti
