/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Corner
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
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

The counted domains moving one point, which are the empty embedded bigons, are not treated here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.gridCorner`: the corners of the grid explored from a corner.
* `TauCeti.HeegaardRegionSystem.IsSquareGrid`: the grid consists of squares.
* `TauCeti.HeegaardRegionSystem.gridDomain`: the sum of the regions of the grid.
* `TauCeti.HeegaardRegionSystem.IsEmptyRectangle`: the empty embedded rectangles from `x` to `y`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsEmptyRectangle.gridDomain_mem_hatDomains`: an empty embedded
  rectangle in a nice diagram is counted by the hat differential.
* `TauCeti.HeegaardRegionSystem.IsNice.exists_isEmptyRectangle`: a counted domain moving two points
  is an empty embedded rectangle.
* `TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_iff_exists_isEmptyRectangle`: the resulting
  description of the counted domains moving two points.
* `TauCeti.HeegaardRegionSystem.IsNice.le_one_of_mem_hatDomains` and
  `TauCeti.HeegaardRegionSystem.IsNice.finite_hatDomains_of_hammingDist_eq_two`: these domains have
  multiplicities zero and one, and there are finitely many.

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

section ConvexCorners

/-! ### Convex corners of a nonnegative domain -/

variable {H σ} {c : Corner Point} {D : Region → ℤ}

/-- The multiplicity of `D` drops across the `α`-curve by the same amount before and after an
`α`-step, up to the corner of `D` at the end of the step. -/
private theorem sub_crossAlpha_alphaStep {d : Corner Point} (hd : d.IsPositive) :
    D (H.regionAt (H.alphaStep d)) - D (H.regionAt (H.alphaStep d).crossAlpha) =
      D (H.regionAt d) - D (H.regionAt d.crossAlpha) -
        H.alphaArcBoundary (H.alphaBoundary D) (H.alphaStep d).point := by
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner D (H.alphaStep d),
    ite_eq_left ((H.isPositive_alphaStep d).mpr hd), regionAt_crossBeta_alphaStep,
    ← crossBeta_crossAlpha, ← alphaStep_crossAlpha, regionAt_crossBeta_alphaStep]
  ring

/-- The multiplicity of `D` drops across the `β`-curve by the same amount before and after a
`β`-step, up to the corner of `D` at the end of the step. -/
private theorem sub_crossBeta_betaStep (hσ : H.IsCrossingSign σ) {d : Corner Point}
    (hd : d.IsPositive) :
    D (H.regionAt (H.betaStep σ d)) - D (H.regionAt (H.betaStep σ d).crossBeta) =
      D (H.regionAt d) - D (H.regionAt d.crossBeta) -
        H.alphaArcBoundary (H.alphaBoundary D) (H.betaStep σ d).point := by
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner D (H.betaStep σ d),
    ite_eq_left ((H.isPositive_betaStep σ d).mpr hd), hσ.regionAt_crossAlpha_betaStep,
    ← crossAlpha_crossBeta, ← betaStep_crossBeta, hσ.regionAt_crossAlpha_betaStep]
  ring

variable (H D) in
/-- `D` is nonnegative, and the points where the boundary of its `α`-part has a corner are convex
corners of `D`: a single quadrant there has multiplicity one, and the three others zero. -/
private structure HasConvexCorners : Prop where
  nonneg : 0 ≤ D
  pointMeasure_eq (p : Point) (hp : H.alphaArcBoundary (H.alphaBoundary D) p ≠ 0) :
    H.pointMeasure D p = 4⁻¹

namespace HasConvexCorners

/-- Two different quadrants of nonzero multiplicity at a point exclude a corner there. -/
private theorem eq_zero (hD : HasConvexCorners H D) {d e : Corner Point} (hde : e.point = d.point)
    (hne : e ≠ d) (hd : 1 ≤ D (H.regionAt d)) (he : 1 ≤ D (H.regionAt e)) :
    H.alphaArcBoundary (H.alphaBoundary D) d.point = 0 := by
  by_contra h
  have h₁ := hD.pointMeasure_eq _ h
  rw [pointMeasure_eq_sum_regionAt, div_eq_iff (by norm_num),
    inv_mul_cancel₀ (by norm_num)] at h₁
  norm_cast at h₁
  have h₂ := hD.nonneg (H.regionAt d.crossAlpha)
  have h₃ := hD.nonneg (H.regionAt d.crossBeta)
  have h₄ := hD.nonneg (H.regionAt d.opposite)
  simp only [Pi.zero_apply] at h₂ h₃ h₄
  rcases eq_or_eq_of_point_eq hde with rfl | rfl | rfl | rfl
  · exact hne rfl
  all_goals omega

/-- At a corner, a positive quadrant of nonzero multiplicity has multiplicity one, and the boundary
of the `α`-part has coefficient `-1`. -/
private theorem eq_one (hD : HasConvexCorners H D) {d : Corner Point} (hd : d.IsPositive)
    (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0) (h₁ : 1 ≤ D (H.regionAt d)) :
    D (H.regionAt d) = 1 ∧ D (H.regionAt d.crossAlpha) = 0 ∧ D (H.regionAt d.crossBeta) = 0 ∧
      H.alphaArcBoundary (H.alphaBoundary D) d.point = -1 := by
  have h₀ := hD.pointMeasure_eq _ h
  rw [pointMeasure_eq_sum_regionAt, div_eq_iff (by norm_num),
    inv_mul_cancel₀ (by norm_num)] at h₀
  norm_cast at h₀
  have h₂ := hD.nonneg (H.regionAt d.crossAlpha)
  have h₃ := hD.nonneg (H.regionAt d.crossBeta)
  have h₄ := hD.nonneg (H.regionAt d.opposite)
  simp only [Pi.zero_apply] at h₂ h₃ h₄
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner D d, ite_eq_left hd]
  omega

/-- **A side of a rectangle.** Let `T` be a step along one of the curves and `t` the crossing of
that curve. From a convex corner of `D` the steps follow the boundary of `D` up to the next
corner, which has coefficient `1`. -/
private theorem exists_side [Finite Point] (hD : HasConvexCorners H D)
    (T : Equiv.Perm (Corner Point)) (t : Corner Point → Corner Point)
    (hT : ∀ d, (T d).IsPositive ↔ d.IsPositive)
    (hstep : ∀ d : Corner Point, d.IsPositive →
      D (H.regionAt (T d)) - D (H.regionAt (t (T d))) = D (H.regionAt d) - D (H.regionAt (t d)) -
        H.alphaArcBoundary (H.alphaBoundary D) (T d).point)
    (ht : ∀ d : Corner Point, d.IsPositive → 1 ≤ D (H.regionAt d) →
      H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0 → D (H.regionAt (t d)) = 0)
    (hc : c.IsPositive) (hc₁ : 1 ≤ D (H.regionAt c))
    (hc₀ : H.alphaArcBoundary (H.alphaBoundary D) c.point ≠ 0) :
    ∃ m, 0 < m ∧ H.alphaArcBoundary (H.alphaBoundary D) ((T ^ m) c).point = 1 ∧
      ∀ i < m, 1 ≤ D (H.regionAt ((T ^ i) c)) ∧
        (0 < i → H.alphaArcBoundary (H.alphaBoundary D) ((T ^ i) c).point = 0) := by
  classical
  have := Fintype.ofFinite Point
  have hpos (i : ℕ) : ((T ^ i) c).IsPositive := by
    induction i with
    | zero => exact hc
    | succ i ih => rwa [pow_succ', Equiv.Perm.mul_apply, hT]
  have hex : ∃ m, 0 < m ∧ H.alphaArcBoundary (H.alphaBoundary D) ((T ^ m) c).point ≠ 0 :=
    ⟨orderOf T, orderOf_pos T, by rwa [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  obtain ⟨hm, hm₀⟩ := Nat.find_spec hex
  have hlt (i : ℕ) (hi : i < Nat.find hex) (hi₀ : 0 < i) :
      H.alphaArcBoundary (H.alphaBoundary D) ((T ^ i) c).point = 0 := by
    by_contra h
    exact Nat.find_min hex hi ⟨hi₀, h⟩
  -- The multiplicity drops by one across the curve along the side.
  have hdrop (i : ℕ) (hi : i < Nat.find hex) :
      D (H.regionAt ((T ^ i) c)) - D (H.regionAt (t ((T ^ i) c))) = 1 := by
    induction i with
    | zero => simpa [ht c hc hc₁ hc₀] using (hD.eq_one hc hc₀ hc₁).1
    | succ i ih =>
      have h := hlt _ hi i.succ_pos
      rw [pow_succ', Equiv.Perm.mul_apply] at h ⊢
      rw [hstep _ (hpos i), ih (by omega), h, sub_zero]
  refine ⟨Nat.find hex, hm, ?_, fun i hi => ⟨?_, hlt i hi⟩⟩
  · obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_lt hm
    rw [zero_add] at hm'
    have h := hstep _ (hpos m)
    rw [hdrop m (by omega), ← Equiv.Perm.mul_apply, ← pow_succ', ← hm'] at h
    have h₀ := hD.nonneg (H.regionAt (t ((T ^ Nat.find hex) c)))
    simp only [Pi.zero_apply] at h₀
    rcases lt_or_ge 0 (D (H.regionAt ((T ^ Nat.find hex) c))) with h₁ | h₁
    · -- A positive quadrant would make the drop two.
      have h₂ := hD.eq_one (hpos _) hm₀ h₁
      have := ht _ (hpos _) h₁ hm₀
      omega
    · have h₂ := H.abs_alphaArcBoundary_alphaBoundary_le_four_mul_pointMeasure hD.nonneg
        ((T ^ Nat.find hex) c).point
      rw [hD.pointMeasure_eq _ hm₀, mul_inv_cancel₀ (by norm_num)] at h₂
      have h₂ := (abs_le.mp h₂).2
      norm_cast at h₂
      omega
  · have h₀ := hD.nonneg (H.regionAt (t ((T ^ i) c)))
    have := hdrop i hi
    simp only [Pi.zero_apply] at h₀
    omega

end HasConvexCorners

end ConvexCorners

/-! ### Grids of corners -/

/-- The corner reached from `c` by `j` steps along the `β`-curve followed by `i` steps along the
`α`-curve. -/
def gridCorner (c : Corner Point) (i j : ℕ) : Corner Point :=
  (H.alphaStep ^ i) ((H.betaStep σ ^ j) c)

variable (c : Corner Point)

@[simp]
theorem gridCorner_zero_zero : H.gridCorner σ c 0 0 = c := (rfl)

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

@[simp]
theorem isPositive_gridCorner (i j : ℕ) :
    (H.gridCorner σ c i j).IsPositive ↔ c.IsPositive := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [gridCorner_zero_succ, isPositive_betaStep, ih]
  | succ i ih => rw [gridCorner_succ_left, isPositive_alphaStep, ih]

@[simp]
theorem alpha_point_gridCorner (i j : ℕ) :
    H.alpha (H.gridCorner σ c i j).point = H.alpha (H.gridCorner σ c 0 j).point := by
  induction i with
  | zero => rfl
  | succ i ih => rw [gridCorner_succ_left, alpha_point_alphaStep, ih]

theorem beta_point_gridCorner_zero (j : ℕ) :
    H.beta (H.gridCorner σ c 0 j).point = H.beta c.point := by
  induction j with
  | zero => rfl
  | succ j ih => rw [gridCorner_zero_succ, beta_point_betaStep, ih]

/-- The quadrant across the `β`-curve is in the region before the last `α`-step. -/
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

/-- Telescoping over a grid. -/
private theorem sum_range_sum_range_telescope (φ : ℕ → ℕ → ℤ) (k l : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range l, (φ i j - φ (i + 1) j - φ i (j + 1) + φ (i + 1) (j + 1)) =
      φ 0 0 - φ k 0 - φ 0 l + φ k l := by
  have h (i : ℕ) : ∑ j ∈ range l, (φ i j - φ (i + 1) j - φ i (j + 1) + φ (i + 1) (j + 1)) =
      (φ i 0 - φ i l) - (φ (i + 1) 0 - φ (i + 1) l) := by
    rw [← sum_range_sub', ← sum_range_sub', ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [sum_range_sub' fun i => φ i 0 - φ i l]
  ring

variable [Fintype Point]

variable (H σ) in
/-- The `k × l` grid of regions explored from the corner `c` consists of squares. -/
def IsSquareGrid (c : Corner Point) (k l : ℕ) : Prop :=
  ∀ i < k, ∀ j < l, H.IsSquareAt σ (H.gridCorner σ c i j)

theorem isSquareGrid_iff :
    H.IsSquareGrid σ c k l ↔ ∀ i < k, ∀ j < l, H.IsSquareAt σ (H.gridCorner σ c i j) :=
  Iff.rfl

namespace IsSquareGrid

/-- In a grid of squares the order of the steps does not matter. -/
theorem gridCorner_succ_right (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j < l) :
    H.gridCorner σ c i (j + 1) = H.betaStep σ (H.gridCorner σ c i j) := by
  induction i with
  | zero => exact H.gridCorner_zero_succ σ c j
  | succ i ih =>
    rw [gridCorner_succ_left, ih (by omega), gridCorner_succ_left,
      (h i (by omega) j hj).betaStep_alphaStep hσ]

/-- The points of a column of a grid of squares lie on one `β`-curve. -/
theorem beta_point_gridCorner (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ l) :
    H.beta (H.gridCorner σ c i j).point = H.beta (H.gridCorner σ c i 0).point := by
  induction j with
  | zero => rfl
  | succ j ih => rw [h.gridCorner_succ_right hσ hi hj, beta_point_betaStep, ih (by omega)]

/-- The case of `TauCeti.HeegaardRegionSystem.IsSquareGrid.gridCorner_ne_opposite` where the two
corners are in the same column or in adjacent ones. -/
private theorem gridCorner_ne_opposite_of_le_one (hσ : H.IsCrossingSign σ)
    (h : H.IsSquareGrid σ c k l) {i j a j' : ℕ} (hi : i + a ≤ k) (ha : a ≤ 1) (hj : j ≤ l)
    (hj' : j' ≤ l) : H.gridCorner σ c i j ≠ (H.gridCorner σ c (i + a) j').opposite := by
  have hs {i j : ℕ} (hi : i ≤ k) (hj : j < l) := h.gridCorner_succ_right hσ hi hj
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

/-- **A grid of squares has no rotational symmetry.** No corner of the grid is opposite another:
otherwise the half turn exchanging the two would preserve the part of the grid between them, and
a point, an arc or a square in the middle would be mapped to itself. -/
theorem gridCorner_ne_opposite (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l)
    {i j i' j' : ℕ} (hi : i ≤ k) (hj : j ≤ l) (hi' : i' ≤ k) (hj' : j' ≤ l) :
    H.gridCorner σ c i j ≠ (H.gridCorner σ c i' j').opposite := by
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

/-- The quadrant across the `α`-curve is in the region before the last `β`-step. -/
theorem regionAt_crossAlpha_gridCorner_succ (hσ : H.IsCrossingSign σ)
    (h : H.IsSquareGrid σ c k l) {i j : ℕ} (hi : i ≤ k) (hj : j < l) :
    H.regionAt (H.gridCorner σ c i (j + 1)).crossAlpha = H.regionAt (H.gridCorner σ c i j) := by
  rw [h.gridCorner_succ_right hσ hi hj, hσ.regionAt_crossAlpha_betaStep]

/-- The opposite quadrant is in the region before the last step along each curve. -/
theorem regionAt_opposite_gridCorner_succ (hσ : H.IsCrossingSign σ)
    (h : H.IsSquareGrid σ c k l) {i j : ℕ} (hi : i < k) (hj : j < l) :
    H.regionAt (H.gridCorner σ c (i + 1) (j + 1)).opposite = H.regionAt (H.gridCorner σ c i j) := by
  rw [gridCorner_succ_left, ← crossBeta_crossAlpha, ← alphaStep_crossAlpha,
    regionAt_crossBeta_alphaStep, h.regionAt_crossAlpha_gridCorner_succ hσ hi.le hj]

end IsSquareGrid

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

/-- **The rectangle from its sides.** Suppose that `D` has nonzero multiplicity on the squares
along the two sides from `c`, and multiplicity one at `c`. Then the multiplicities of `D` on the
grid spanned by the two sides are determined by those along the sides. In particular they are
nonzero, so the grid consists of squares. -/
private theorem sweep (hσ : H.IsCrossingSign σ) (hD : HasConvexCorners H D)
    (hsq : ∀ d, 1 ≤ D (H.regionAt d) → H.IsSquareAt σ d) (hc : c.IsPositive)
    (hc₁ : D (H.regionAt c) = 1)
    (hk : ∀ i < k, 1 ≤ D (H.regionAt (H.gridCorner σ c i 0)))
    (hl : ∀ j < l, 1 ≤ D (H.regionAt (H.gridCorner σ c 0 j))) :
    ∀ j < l, ∀ i < k, D (H.regionAt (H.gridCorner σ c i j)) + 1 =
      D (H.regionAt (H.gridCorner σ c i 0)) + D (H.regionAt (H.gridCorner σ c 0 j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro hj i
  induction i with
  | zero => intro _; rw [gridCorner_zero_zero, hc₁, add_comm]
  | succ i ihi =>
    intro hi
    obtain _ | j := j
    · rw [gridCorner_zero_zero, hc₁]
    have hpos (j' : ℕ) (hj' : j' < j + 1) (i' : ℕ) (hi' : i' < k) :
        1 ≤ D (H.regionAt (H.gridCorner σ c i' j')) := by
      have := ihj j' hj' (by omega) i' hi'
      have := hk i' hi'
      have := hl j' (by omega)
      omega
    have hgrid : H.IsSquareGrid σ c k (j + 1) := fun i' hi' j' hj' => hsq _ (hpos j' hj' i' hi')
    -- The other three quadrants at the new point belong to squares already reached.
    have e₁ := H.regionAt_crossBeta_gridCorner_succ σ c i (j + 1)
    have e₂ := hgrid.regionAt_crossAlpha_gridCorner_succ hσ (i := i + 1) hi.le j.lt_succ_self
    have e₃ := hgrid.regionAt_opposite_gridCorner_succ hσ (i := i) (by omega) j.lt_succ_self
    have h₀ := ihi (by omega)
    have h₁ := hpos j (by omega) (i + 1) hi
    have hz : H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c (i + 1) (j + 1)).point =
        0 := by
      rw [← point_crossAlpha]
      refine hD.eq_zero (d := (H.gridCorner σ c (i + 1) (j + 1)).crossAlpha)
        (e := (H.gridCorner σ c (i + 1) (j + 1)).crossBeta) (by simp)
        (crossAlpha_ne_crossBeta _).symm (by rwa [e₂]) ?_
      have := hk i (by omega)
      have := hl (j + 1) hj
      rw [e₁]
      omega
    rw [H.alphaArcBoundary_alphaBoundary_eq_corner D,
      ite_eq_left ((H.isPositive_gridCorner σ c _ _).mpr hc), e₁, e₂, e₃] at hz
    have := ihj j j.lt_succ_self (by omega) i (by omega)
    have := ihj j j.lt_succ_self (by omega) (i + 1) hi
    omega

/-- From a convex corner of a domain made of squares a rectangle can be swept out. -/
private theorem exists_isSwept (hσ : H.IsCrossingSign σ) (hD : HasConvexCorners H D)
    (hsq : ∀ d, 1 ≤ D (H.regionAt d) → H.IsSquareAt σ d) (hc : c.IsPositive)
    (hc₁ : 1 ≤ D (H.regionAt c)) (hc₀ : H.alphaArcBoundary (H.alphaBoundary D) c.point ≠ 0) :
    ∃ k l, IsSwept H σ c k l D := by
  obtain ⟨k, hk, hk₁, hk₂⟩ := hD.exists_side H.alphaStep crossAlpha H.isPositive_alphaStep
    (fun _ hd => sub_crossAlpha_alphaStep hd)
    (fun _ hd h₁ h => (hD.eq_one hd h h₁).2.1) hc hc₁ hc₀
  obtain ⟨l, hl, hl₁, hl₂⟩ := hD.exists_side (H.betaStep σ) crossBeta (H.isPositive_betaStep σ)
    (fun _ hd => sub_crossBeta_betaStep hσ hd)
    (fun _ hd h₁ h => (hD.eq_one hd h h₁).2.2.1) hc hc₁ hc₀
  obtain ⟨hc₂, -, -, hc₃⟩ := hD.eq_one hc hc₀ hc₁
  have hone : ∀ i < k, ∀ j < l, 1 ≤ D (H.regionAt (H.gridCorner σ c i j)) := by
    intro i hi j hj
    have h₁ : 1 ≤ D (H.regionAt (H.gridCorner σ c i 0)) := (hk₂ i hi).1
    have h₂ : 1 ≤ D (H.regionAt (H.gridCorner σ c 0 j)) := (hl₂ j hj).1
    have := sweep hσ hD hsq hc hc₂ (fun i hi => (hk₂ i hi).1) (fun j hj => (hl₂ j hj).1) j hj i hi
    omega
  exact ⟨k, l, hD, hσ, hc, hk, hl, fun i hi j hj => hsq _ (hone i hi j hj), hone, hc₃, hk₁, hl₁⟩

namespace IsSwept

/-- At every point of the closed grid some quadrant has nonzero multiplicity. -/
private theorem exists_one_le (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    ∃ d : Corner Point, d.point = (H.gridCorner σ c i j).point ∧ 1 ≤ D (H.regionAt d) := by
  have hk := h.width_pos
  have hl := h.height_pos
  rcases hi.eq_or_lt with rfl | hi <;> rcases hj.eq_or_lt with rfl | hj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    exact ⟨_, point_opposite _, by
      rw [h.grid.regionAt_opposite_gridCorner_succ h.sign i.lt_succ_self j.lt_succ_self]
      exact h.one_le _ i.lt_succ_self _ j.lt_succ_self⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨_, point_crossBeta _, by
      rw [regionAt_crossBeta_gridCorner_succ]
      exact h.one_le _ i.lt_succ_self _ hj⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    exact ⟨_, point_crossAlpha _, by
      rw [h.grid.regionAt_crossAlpha_gridCorner_succ h.sign hi.le j.lt_succ_self]
      exact h.one_le _ hi _ j.lt_succ_self⟩
  · exact ⟨_, rfl, h.one_le _ hi _ hj⟩

/-- `D` has no corner at the points of the closed grid other than its four corners: two quadrants
there have nonzero multiplicity. -/
private theorem eq_zero (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (hij : 0 < i ∧ i < k ∨ 0 < j ∧ j < l) :
    H.alphaArcBoundary (H.alphaBoundary D) (H.gridCorner σ c i j).point = 0 := by
  have hk := h.width_pos
  have hl := h.height_pos
  set d := H.gridCorner σ c i j with hd
  have hβ (hi₀ : 0 < i) (hj₁ : j < l) : 1 ≤ D (H.regionAt d.crossBeta) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
    rw [hd, regionAt_crossBeta_gridCorner_succ]
    exact h.one_le _ hi _ hj₁
  have hα (hj₀ : 0 < j) (hi₁ : i < k) : 1 ≤ D (H.regionAt d.crossAlpha) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    rw [hd, h.grid.regionAt_crossAlpha_gridCorner_succ h.sign hi hj]
    exact h.one_le _ hi₁ _ hj
  have ho (hi₀ : 0 < i) (hj₀ : 0 < j) : 1 ≤ D (H.regionAt d.opposite) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    rw [hd, h.grid.regionAt_opposite_gridCorner_succ h.sign hi hj]
    exact h.one_le _ hi _ hj
  rcases hij with ⟨hi₀, hi₁⟩ | ⟨hj₀, hj₁⟩
  · rcases hj.eq_or_lt with rfl | hj₁
    · rw [← point_crossAlpha]
      exact h.convex.eq_zero (by simp) (opposite_ne_crossAlpha d) (hα hl hi₁) (ho hi₀ hl)
    · exact h.convex.eq_zero (point_crossBeta d) (crossBeta_ne d) (h.one_le _ hi₁ _ hj₁)
        (hβ hi₀ hj₁)
  · rcases hi.eq_or_lt with rfl | hi₁
    · rw [← point_crossBeta]
      exact h.convex.eq_zero (by simp) (opposite_ne_crossBeta d) (hβ hk hj₁) (ho hk hj₀)
    · exact h.convex.eq_zero (point_crossAlpha d) (crossAlpha_ne d) (h.one_le _ hi₁ _ hj₁)
        (hα hj₀ hi₁)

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
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    have h₃ := h.convex.eq_zero (d := c) (e := c.opposite) (point_opposite c) (opposite_ne c)
      (h.one_le 0 hi₀ 0 hj₀) (by
        rw [← e, h.grid.regionAt_opposite_gridCorner_succ h.sign i.lt_succ_self j.lt_succ_self]
        exact h.one_le _ i.lt_succ_self _ j.lt_succ_self)
    omega

/-- The two sides of the grid from `c` do not meet again. -/
private theorem gridCorner_zero_ne (h : IsSwept H σ c k l D) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (hi₀ : 0 < i) (hj₀ : 0 < j) : H.gridCorner σ c 0 j ≠ H.gridCorner σ c i 0 := by
  intro e
  have h₁ := h.corner_width
  -- Move along the `α`-curves until the end of the side.
  have e' : H.gridCorner σ c (k - i) j = H.gridCorner σ c k 0 := by
    rw [← Nat.sub_add_cancel hi, gridCorner_add_left, ← e, ← gridCorner_add_left, add_zero,
      Nat.sub_add_cancel hi]
  have hij : ¬(0 < k - i ∧ k - i < k ∨ 0 < j ∧ j < l) := fun hij => by
    have := h.eq_zero (Nat.sub_le k i) hj hij
    rw [e', h₁] at this
    omega
  obtain rfl : i = k := by omega
  obtain rfl : j = l := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  have h₂ := h.convex.eq_zero (d := (H.gridCorner σ c (i + 1) 0).crossBeta)
    (e := (H.gridCorner σ c (i + 1) 0).crossAlpha) (by simp) (crossAlpha_ne_crossBeta _)
    (by rw [regionAt_crossBeta_gridCorner_succ]; exact h.one_le _ i.lt_succ_self _ hj₀)
    (by
      rw [← e, h.grid.regionAt_crossAlpha_gridCorner_succ h.sign (Nat.zero_le _) j.lt_succ_self]
      exact h.one_le _ hi₀ _ j.lt_succ_self)
  rw [point_crossBeta, h₁] at h₂
  omega

/-- The corners of the closed grid are distinct. -/
private theorem eq_of_gridCorner_eq (h : IsSwept H σ c k l D) {i j i' j' : ℕ} (hi : i ≤ k)
    (hj : j ≤ l) (hi' : i' ≤ k) (hj' : j' ≤ l)
    (e : H.gridCorner σ c i j = H.gridCorner σ c i' j') : i = i' ∧ j = j' := by
  wlog hii : i ≤ i' generalizing i j i' j'
  · exact (this hi' hj' hi hj e.symm (by omega)).imp Eq.symm Eq.symm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hii
  -- Move back along the `α`-curves to the first column.
  have e₁ : H.gridCorner σ c 0 j = H.gridCorner σ c a j' := by
    rw [gridCorner_add_left, ← add_zero i, gridCorner_add_left, add_zero] at e
    exact (H.alphaStep ^ i).injective e
  -- Move back along the `β`-curves to the first row.
  have back (t : ℕ) {b b' : ℕ} (hb : b + t ≤ l) (hb' : b' + t ≤ l)
      (e : H.gridCorner σ c 0 (b + t) = H.gridCorner σ c a (b' + t)) :
      H.gridCorner σ c 0 b = H.gridCorner σ c a b' := by
    induction t with
    | zero => exact e
    | succ t ih =>
      refine ih (by omega) (by omega) ((H.betaStep σ).injective ?_)
      rwa [← h.grid.gridCorner_succ_right h.sign (Nat.zero_le _) (by omega),
        ← h.grid.gridCorner_succ_right h.sign (by omega) (by omega)]
  rcases le_total j j' with hjj | hjj
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hjj
    have := h.eq_zero_of_gridCorner_eq (by omega) (by omega)
      (back j (b := 0) (b' := b) (by omega) hj' (by simpa using e₁)).symm
    omega
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hjj
    have e₂ := back j' (b := b) (b' := 0) hj (by omega) (by simpa using e₁)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have := h.eq_zero_of_gridCorner_eq (by omega) (by omega) e₂.symm
      omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · have := h.eq_zero_of_gridCorner_eq (i := 0) (by omega) (by omega) e₂
        omega
      · exact absurd e₂ (h.gridCorner_zero_ne (by omega) (by omega) ha hb)

/-- **The swept rectangle is embedded**: the points of the closed grid are distinct. -/
private theorem eq_of_point_eq (h : IsSwept H σ c k l D) {i j i' j' : ℕ} (hi : i ≤ k)
    (hj : j ≤ l) (hi' : i' ≤ k) (hj' : j' ≤ l)
    (e : (H.gridCorner σ c i j).point = (H.gridCorner σ c i' j').point) : i = i' ∧ j = j' := by
  rcases eq_or_eq_opposite_of_point_eq e (by simp) with e | e
  · exact h.eq_of_gridCorner_eq hi hj hi' hj' e
  · exact absurd e (h.grid.gridCorner_ne_opposite h.sign hi hj hi' hj')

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

/-- **The corners of a grid of squares.** The boundary of the `α`-part of the boundary of the domain
of a grid is supported at the corners of the grid. -/
theorem IsSquareGrid.alphaArcBoundary_alphaBoundary_gridDomain [DecidableEq Point]
    (hσ : H.IsCrossingSign σ) (h : H.IsSquareGrid σ c k l) (hc : c.IsPositive) :
    H.alphaArcBoundary (H.alphaBoundary (H.gridDomain σ c k l)) =
      Pi.single (H.gridCorner σ c k 0).point 1 + Pi.single (H.gridCorner σ c 0 l).point 1 -
        (Pi.single c.point 1 + Pi.single (H.gridCorner σ c k l).point 1) := by
  ext p
  let q : Corner Point := ⟨p, true, true⟩
  have hq : q.IsPositive := q.isPositive_iff.mpr rfl
  have hsq (d : Corner Point) (hd : d.IsPositive) (hs : H.IsSquareAt σ d) :
      H.alphaArcBoundary (H.alphaBoundary (Pi.single (H.regionAt d) 1)) p =
        -((if d.point = p then 1 else 0) - (if (H.alphaStep d).point = p then 1 else 0) -
          (if (H.betaStep σ d).point = p then 1 else 0) +
            if (H.betaStep σ (H.alphaStep d)).point = p then 1 else 0) := by
    have h₁ := sum_quadrants_single hσ hs (fun e => if e.IsPositive then 1 else -1) p
    rw [sum_ite_point_eq _ q] at h₁
    simp only [isPositive_crossAlpha, isPositive_crossBeta, isPositive_opposite,
      isPositive_alphaStep, isPositive_betaStep, hd, hq, not_true, ite_true, ite_false] at h₁
    rw [H.alphaArcBoundary_alphaBoundary_eq_corner _ q, ite_eq_left hq]
    split_ifs at h₁ ⊢ <;> linarith
  have ht := sum_range_sum_range_telescope
    (fun i j => if (H.gridCorner σ c i j).point = p then 1 else 0) k l
  rw [gridDomain_def, map_sum, map_sum, Finset.sum_apply]
  simp only [map_sum, Finset.sum_apply]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => (hsq _
    ((H.isPositive_gridCorner σ c i j).mpr hc) (h i (mem_range.mp hi) j (mem_range.mp hj))).trans
      (by rw [← h.gridCorner_succ_right hσ (mem_range.mp hi).le (mem_range.mp hj),
        ← gridCorner_succ_left,
        ← h.gridCorner_succ_right hσ (mem_range.mp hi) (mem_range.mp hj)])]
  simp only [sum_neg_distrib]
  rw [ht]
  simp only [Pi.single_apply, Pi.add_apply, Pi.sub_apply, gridCorner_zero_zero, eq_comm (a := p)]
  ring

/-- The point measure of the domain of a grid of squares counts the places of the point among the
corners of the squares. -/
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
  rw [H.pointMeasure_eq_sum_regionAt _ q, h₁, ← h.gridCorner_succ_right hσ hi.le hj,
    ← gridCorner_succ_left, ← h.gridCorner_succ_right hσ hi hj]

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
  · rw [← gridCorner_succ_left, ← h.isSquareGrid.gridCorner_succ_right hσ hi' hj'] at e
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

/-- The generators joined by a rectangle differ on exactly two `α`-curves. -/
theorem hammingDist_eq_two [DecidableEq Point] (h : H.IsEmptyRectangle σ x y c k l) :
    hammingDist (H.point x) (H.point y) = 2 := by
  obtain ⟨a, b, hab, hxa, hxb, hya, hyb, hxy⟩ := h.exists_corners
  have hk := h.width_pos
  have ha : H.point x a ≠ H.point y a := fun e => by
    rw [hxa, hya] at e
    have := h.eq_of_point_eq 0 k.zero_le 0 l.zero_le k le_rfl 0 l.zero_le e
    omega
  have hb : H.point x b ≠ H.point y b := fun e => by
    rw [hxb, hyb] at e
    have := h.eq_of_point_eq k le_rfl l le_rfl 0 k.zero_le l le_rfl e
    omega
  rw [hammingDist, show ({i | H.point x i ≠ H.point y i} : Finset (Fin n)) = {a, b} by
    ext i
    simp only [mem_filter_univ, mem_insert, mem_singleton]
    refine ⟨fun hi => ?_, by rintro (rfl | rfl) <;> assumption⟩
    by_contra! hi'
    exact hi (hxy i hi'.1 hi'.2), card_pair hab]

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

/-- **An empty embedded rectangle is counted by the hat differential**: its domain has Euler measure
zero, and point measure `1 / 4` at its four corners. -/
theorem gridDomain_mem_hatDomains (hσ : H.IsCrossingSign σ) (hN : H.IsNice χ)
    (h : H.IsEmptyRectangle σ x y c k l) : H.gridDomain σ c k l ∈ H.hatDomains χ x y := by
  classical
  refine mem_hatDomains_iff.mpr ⟨h.isDomainBetween hσ, fun z =>
    gridDomain_eq_zero fun i hi j hj e => h.basepoint_ne i hi j hj z e.symm, gridDomain_nonneg, ?_⟩
  obtain ⟨a, b, hab, hxa, hxb, hya, hyb, hxy⟩ := h.exists_corners
  have he : H.eulerMeasure χ (H.gridDomain σ c k l) = 0 := by
    rw [gridDomain_def, map_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [map_sum]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hi hj
    rw [eulerMeasure_single, (isNice_iff.mp hN _ (h.basepoint_ne i hi j hj)).1,
      (isSquareAt_iff.mp (h.isSquareGrid i hi j hj)).1]
    norm_num
  have hout (i : Fin n) (hi : i ≠ a ∧ i ≠ b) :
      H.pointMeasure (H.gridDomain σ c k l) (H.point x i) = 0 := by
    refine h.pointMeasure_eq_zero hσ fun i' hi' j' hj' e => ?_
    rcases h.empty i' hi' j' hj' i e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hi.1 (by simpa using congrArg H.alpha (e.symm.trans hxa.symm))
    · exact hi.2 (by simpa using congrArg H.alpha (e.symm.trans hxb.symm))
  rw [maslovIndex_apply, he, generatorPointMeasure_apply, generatorPointMeasure_apply,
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

omit [Fintype Point] [DecidableEq Region] in
/-- Where the boundary of the `α`-part of a domain from `x` to `y` has coefficient `1`, there is a
point of `y` which is not used by `x`. -/
private theorem exists_point_right (hD : H.IsDomainBetween x y D) {p : Point}
    (h : H.alphaArcBoundary (H.alphaBoundary D) p = 1) :
    H.point y (H.alpha p) = p ∧ H.point x (H.alpha p) ≠ H.point y (H.alpha p) := by
  classical
  rw [(isDomainBetween_iff.mp hD).1, Pi.sub_apply, H.generatorChain_apply,
    H.generatorChain_apply] at h
  split_ifs at h with h₁ h₂
  · omega
  · exact ⟨h₁, fun e => h₂ (e.trans h₁)⟩
  · omega
  · omega

omit [Fintype Point] [DecidableEq Region] in
/-- Generators which agree away from two `α`-curves exchange the `β`-curves of their points on
these, once they do so on one of them. -/
private theorem fst_eq_of_forall_ne {a b : Fin n} (hab : a ≠ b)
    (hxy : ∀ i, i ≠ a → i ≠ b → H.point x i = H.point y i) (h : y.1 b = x.1 a) :
    x.1 b = y.1 a := by
  obtain ⟨j, hj⟩ := x.1.surjective (y.1 a)
  by_cases hja : j = a
  · exact absurd (y.1.injective (h.trans (hja ▸ hj))) hab.symm
  · by_cases hjb : j = b
    · exact hjb ▸ hj
    · have hβ := congrArg H.beta (hxy j hja hjb)
      simp only [HeegaardIntersectionSystem.point_apply, HeegaardIntersectionSystem.beta_coe] at hβ
      exact absurd (y.1.injective (hβ.symm.trans hj)) hja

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
  obtain ⟨hya, hay⟩ := exists_point_right hD h.corner_width
  rw [alpha_point_gridCorner, gridCorner_zero_zero, hαa] at hya hay
  obtain ⟨hyb, hby⟩ := exists_point_right hD h.corner_height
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
  have hβb : x.1 b = y.1 a := fst_eq_of_forall_ne hab hxy (by
    rw [← hβ, ← hβ, hyb, hxa, beta_point_gridCorner_zero])
  have hαq : H.alpha (H.gridCorner σ c k l).point = b := H.alpha_point_gridCorner σ c k l
  obtain ⟨x', hx'⟩ := H.exists_point_eq_update x (q := (H.gridCorner σ c k l).point) (by
    rw [hαq, hβb, h.grid.beta_point_gridCorner h.sign le_rfl le_rfl, ← hya, hβ])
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
      · rw [hta, hxa] at e
        exact .inl (h.eq_of_point_eq hi hj k.zero_le l.zero_le e.symm)
      · obtain ⟨d, hd, hd₁⟩ := h.exists_one_le hi hj
        have := (H.pointMeasure_eq_zero_iff_regionAt h.convex.nonneg _).mp
          (hfix t (hxy t hta htb)) d (hd.trans e.symm)
        omega

variable [Fintype Region]

/-- In a nice diagram, the regions of a counted domain moving two points are squares. -/
private theorem IsNice.isSquareAt_of_mem_hatDomains [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 2) {d : Corner Point}
    (hd : 1 ≤ D (H.regionAt d)) : H.IsSquareAt σ d := by
  obtain ⟨hD, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨hσ, hc⟩ := isConnectedCrossingSign_iff.mp hσ
  have hr (z : Basepoint) : H.basepoint z ≠ H.regionAt d := fun e => by
    rw [← e, hz] at hd
    omega
  have he := (hN.eulerMeasure_eq_zero_iff hD0 hz).mp
    (hN.eulerMeasure_eq_zero_of_hammingDist_eq_two hD hD0 hz hm hμ.le) (H.regionAt d)
  refine hσ.isSquareAt ((isNice_iff.mp hN _ hr).2.resolve_left fun h2 => ?_)
    fun s t hs ht => hc s t (hs ▸ hr) (hs.trans ht.symm)
  have := he h2
  omega

/-- In a nice diagram, a counted domain moving two points has convex corners. -/
private theorem IsNice.hasConvexCorners_of_mem_hatDomains [DecidableEq Point] (hN : H.IsNice χ)
    (hD : D ∈ H.hatDomains χ x y) (hm : hammingDist (H.point x) (H.point y) = 2) :
    HasConvexCorners H D := by
  obtain ⟨hD, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have hle := hN.maslovIndex_le_eulerMeasure_add_half_hammingDist_of_hammingDist_eq_two hD0 hz hm
    hμ.le
  refine ⟨hD0, fun p hp => ?_⟩
  have hx := hD.pointMeasure_point_left_eq_inv_four_of_maslovIndex_le χ hD0 hle (i := H.alpha p)
  have hy := hD.pointMeasure_point_right_eq_inv_four_of_maslovIndex_le χ hD0 hle (i := H.alpha p)
  rw [(isDomainBetween_iff.mp hD).1, Pi.sub_apply, H.generatorChain_apply,
    H.generatorChain_apply] at hp
  split_ifs at hp with h₁ h₂ h₂
  · exact absurd (sub_self _) hp
  · rw [← h₁]
    exact hy fun e => h₂ (e.trans h₁)
  · rw [← h₂]
    exact hx fun e => h₁ (e.symm.trans h₂)
  · exact absurd (sub_self _) hp

/-- **The counted domains moving two points are empty embedded rectangles**
(Sarkar and Wang; Ozsváth, Stipsicz and Szabó). In a nice diagram in which the regions without
basepoints have connected boundary, let `D` be a domain counted by the hat differential from `x` to
`y`, which differ on two `α`-curves. Then `D` is the domain of an empty embedded rectangle from `x`
to `y`. -/
theorem IsNice.exists_isEmptyRectangle [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 2) :
    ∃ c k l, H.IsEmptyRectangle σ x y c k l ∧ H.gridDomain σ c k l = D := by
  have hD' := hD
  obtain ⟨hDd, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have hconv := hN.hasConvexCorners_of_mem_hatDomains hD hm
  have hsq (d : Corner Point) := hN.isSquareAt_of_mem_hatDomains hσ hD hm (d := d)
  obtain ⟨a, ha⟩ : ∃ a, H.point x a ≠ H.point y a := by
    by_contra! h
    rw [funext h, hammingDist_self] at hm
    omega
  -- The domain covers a positive quadrant at a point of `x` which is not used by `y`.
  have hx := hDd.alphaArcBoundary_alphaBoundary_point_left ha
  obtain ⟨c, hca, hc, hc₁⟩ : ∃ c : Corner Point, c.point = H.point x a ∧ c.IsPositive ∧
      1 ≤ D (H.regionAt c) := by
    let q : Corner Point := ⟨H.point x a, true, true⟩
    have hq : q.IsPositive := q.isPositive_iff.mpr rfl
    have h := H.alphaArcBoundary_alphaBoundary_eq_corner D q
    rw [show q.point = H.point x a from rfl, hx, ite_eq_left hq] at h
    have h₁ := hD0 (H.regionAt q.crossAlpha)
    have h₂ := hD0 (H.regionAt q.crossBeta)
    simp only [Pi.zero_apply] at h₁ h₂
    rcases lt_or_ge 0 (D (H.regionAt q)) with h₃ | h₃
    · exact ⟨q, rfl, hq, h₃⟩
    · exact ⟨q.opposite, point_opposite q, q.isPositive_opposite.mpr hq, by omega⟩
  obtain ⟨k, l, hS⟩ := exists_isSwept (isConnectedCrossingSign_iff.mp hσ).1 hconv hsq hc hc₁
    (by rw [hca, hx]; omega)
  -- The swept rectangle is a counted domain to `y` below `D`, so it starts at `x` and is `D`.
  obtain ⟨x', hR⟩ := hS.exists_isEmptyRectangle hDd hz hm
    (fun i hi => hDd.pointMeasure_point_eq_zero_of_maslovIndex_le χ hD0
      (hN.maslovIndex_le_eulerMeasure_add_half_hammingDist_of_hammingDist_eq_two hD0 hz hm hμ.le)
      hi) hca.symm
  have hmem := hR.gridDomain_mem_hatDomains hS.sign hN
  have hle := hR.gridDomain_le hS.sign hD0 hS.one_le
  obtain rfl := hN.left_eq_of_mem_hatDomains_of_le hD hmem hle
  exact ⟨c, k, l, hR, (hN.eq_of_mem_hatDomains_of_le hD hmem hle).symm⟩

/-- **The hat differential counts empty embedded rectangles.** In a nice diagram in which the
regions without basepoints have connected boundary, the domains counted by the hat differential
between two generators which differ on two `α`-curves are exactly the domains of the empty embedded
rectangles from the first to the second. No admissibility is assumed. -/
theorem IsNice.mem_hatDomains_iff_exists_isEmptyRectangle [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hm : hammingDist (H.point x) (H.point y) = 2) :
    D ∈ H.hatDomains χ x y ↔ ∃ c k l, H.IsEmptyRectangle σ x y c k l ∧ H.gridDomain σ c k l = D :=
  ⟨fun hD => hN.exists_isEmptyRectangle hσ hD hm, fun ⟨_, _, _, hR, hD⟩ =>
    hD ▸ hR.gridDomain_mem_hatDomains (isConnectedCrossingSign_iff.mp hσ).1 hN⟩

/-- In a nice diagram in which the regions without basepoints have connected boundary, a counted
domain moving two points has multiplicities zero and one. -/
theorem IsNice.le_one_of_mem_hatDomains [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 2) : D ≤ 1 := by
  obtain ⟨c, k, l, hR, rfl⟩ := hN.exists_isEmptyRectangle hσ hD hm
  exact hR.gridDomain_le_one (isConnectedCrossingSign_iff.mp hσ).1

/-- In a nice diagram in which the regions without basepoints have connected boundary, finitely many
domains are counted between two generators which differ on two `α`-curves, with no admissibility
hypothesis. -/
theorem IsNice.finite_hatDomains_of_hammingDist_eq_two [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hm : hammingDist (H.point x) (H.point y) = 2) :
    (H.hatDomains χ x y).Finite :=
  (Set.finite_Icc (0 : Region → ℤ) 1).subset fun _ hD =>
    ⟨(mem_hatDomains_iff.mp hD).2.2.1, hN.le_one_of_mem_hatDomains hσ hD hm⟩

end HeegaardRegionSystem

end TauCeti
