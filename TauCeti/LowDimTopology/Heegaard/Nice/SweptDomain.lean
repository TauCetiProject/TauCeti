/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Nice.QuadGrid
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LowDimTopology.Heegaard.Bigon
import TauCeti.LowDimTopology.Heegaard.EmptyBigon
import TauCeti.InformationTheory.Hamming
import Mathlib.Tactic.Linarith

/-!
# Sweeping out the counted domains of a nice Heegaard diagram

In a nice Heegaard diagram the domains counted by the hat differential are the empty embedded bigons
and rectangles (`TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_iff`). This file describes both
by the grids of squares and bigons of `TauCeti.LowDimTopology.Heegaard.Nice.QuadGrid`, explored from
any of their corners. The domain of a rectangle is covered once by such a grid, and that of a bigon
twice, by a grid with a half turn (`TauCeti.HeegaardRegionSystem.IsSweptDomain`).

A rectangle from `x` to `y` has two corners at points of `x`, whose quadrants are positive
(`TauCeti.HeegaardRegionSystem.Corner.IsPositive`), and two corners at points of `y`, whose
quadrants are not. Explored from a corner of the second kind, it is a domain which arrives at the
generator of this corner. So `TauCeti.HeegaardRegionSystem.cornerDomains` collects the domains
counted between `x` and `y` in the direction determined by the sign of a quadrant at a point of `x`.
Every statement about the grids from the points of `x` then also describes the grids from the points
of `y`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.cornerDomains`: the domains counted between two generators, in the
  direction determined by the sign of a quadrant.
* `TauCeti.HeegaardRegionSystem.IsSweptDomain`: a grid explored from `c` sweeps out a counted
  domain.

## Main results

* `TauCeti.HeegaardRegionSystem.IsNice.eq_of_mem_cornerDomains`: a counted domain covers at most one
  quadrant at a point of one of its two generators.
* `TauCeti.HeegaardRegionSystem.IsNice.exists_isSweptDomain`: a counted domain is swept out from
  each of its corners.
* `TauCeti.HeegaardRegionSystem.IsSweptDomain.opposite`,
  `TauCeti.HeegaardRegionSystem.IsSweptDomain.crossBeta`: the grids from the other corners.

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
  {k l : ℕ} [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {x y : H.Generator} {D : Region → ℤ}

/-! ### The corners of a counted domain -/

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

variable (H) in
/-- The domains counted by the hat differential between the generators `x` and `y`, in the
direction for which the quadrant `c` can be their corner at a point of `x`: from `x` to `y` if `c`
is positive, and from `y` to `x` otherwise. -/
def cornerDomains (χ : Region → ℤ) (c : Corner Point) (x y : H.Generator) : Set (Region → ℤ) :=
  if c.IsPositive then H.hatDomains χ x y else H.hatDomains χ y x

/-- For a positive quadrant the domains are counted from `x` to `y`. -/
theorem cornerDomains_of_isPositive (hc : c.IsPositive) :
    H.cornerDomains χ c x y = H.hatDomains χ x y :=
  ite_eq_left hc

/-- For a quadrant which is not positive the domains are counted from `y` to `x`. -/
theorem cornerDomains_of_not_isPositive (hc : ¬c.IsPositive) :
    H.cornerDomains χ c x y = H.hatDomains χ y x :=
  ite_eq_right hc

/-- The direction only depends on the sign of the quadrant. -/
theorem cornerDomains_congr {d : Corner Point} (h : d.IsPositive ↔ c.IsPositive) :
    H.cornerDomains χ d x y = H.cornerDomains χ c x y := by
  by_cases hc : c.IsPositive <;> simp [cornerDomains, h, hc]

/-- Crossing one of the curves reverses the direction. -/
theorem cornerDomains_comm {d : Corner Point} (h : d.IsPositive ↔ ¬c.IsPositive) :
    H.cornerDomains χ d y x = H.cornerDomains χ c x y := by
  by_cases hc : c.IsPositive <;> simp [cornerDomains, h, hc]

/-- The domains are counted in one of the two directions. -/
theorem mem_hatDomains_or_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) :
    D ∈ H.hatDomains χ x y ∨ D ∈ H.hatDomains χ y x := by
  by_cases hc : c.IsPositive
  · rw [cornerDomains_of_isPositive hc] at hD
    exact .inl hD
  · rw [cornerDomains_of_not_isPositive hc] at hD
    exact .inr hD

/-- A counted domain is nonnegative. -/
theorem nonneg_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) : 0 ≤ D := by
  rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h <;>
    exact (mem_hatDomains_iff.mp h).2.2.1

/-- A counted domain avoids the basepoints. -/
theorem basepoint_eq_zero_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) (z : Basepoint) :
    D (H.basepoint z) = 0 := by
  rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h <;>
    exact (mem_hatDomains_iff.mp h).2.1 z

/-- The corners of a counted domain, with the sign of its direction. -/
theorem alphaArcBoundary_alphaBoundary_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) :
    H.alphaArcBoundary (H.alphaBoundary D) =
      (if c.IsPositive then 1 else -1 : ℤ) • (H.generatorChain y - H.generatorChain x) := by
  split_ifs with hc
  · rw [cornerDomains_of_isPositive hc] at hD
    rw [(isDomainBetween_iff.mp (mem_hatDomains_iff.mp hD).1).1, one_smul]
  · rw [cornerDomains_of_not_isPositive hc] at hD
    rw [(isDomainBetween_iff.mp (mem_hatDomains_iff.mp hD).1).1, neg_one_zsmul, neg_sub]

namespace IsNice

variable (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)

include hN hσ

/-- A counted domain of a nice diagram has multiplicities at most one. -/
theorem le_one_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) (r : Region) : D r ≤ 1 := by
  rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h <;>
    exact hN.le_one_of_mem_hatDomains hσ h r

/-- A counted domain of a nice diagram has convex corners. -/
theorem hasConvexCorners_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) :
    HasConvexCorners H D := by
  rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h <;>
    exact hN.hasConvexCorners_of_mem_hatDomains hσ h

/-- A counted domain of a nice diagram vanishes near the points which it does not move. -/
theorem regionAt_eq_zero_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) {i : Fin n}
    (hi : H.point x i = H.point y i) {d : Corner Point} (hd : d.point = H.point x i) :
    D (H.regionAt d) = 0 := by
  rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h
  · exact hN.regionAt_eq_zero_of_mem_hatDomains hσ h hi hd
  · exact hN.regionAt_eq_zero_of_mem_hatDomains hσ h hi.symm (hd.trans hi)

/-- At a point of one of the two generators a counted domain covers at most one quadrant. -/
theorem eq_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) {d e : Corner Point} {i : Fin n}
    (hd : d.point = H.point x i ∨ d.point = H.point y i) (he : e.point = d.point)
    (hd₁ : 1 ≤ D (H.regionAt d)) (he₁ : 1 ≤ D (H.regionAt e)) : e = d := by
  classical
  have hxy : H.point x i ≠ H.point y i := fun hi => by
    have := hN.regionAt_eq_zero_of_mem_cornerDomains hσ hD hi (hd.elim id (·.trans hi.symm))
    omega
  by_contra hne
  have h₀ := (hN.hasConvexCorners_of_mem_cornerDomains hσ hD).alphaArcBoundary_alphaBoundary_eq_zero
    he hne hd₁ he₁
  rw [alphaArcBoundary_alphaBoundary_of_mem_cornerDomains hD, Pi.smul_apply, Pi.sub_apply,
    H.generatorChain_apply, H.generatorChain_apply] at h₀
  have hα (z : H.Generator) : H.alpha (H.point z i) = i := by simp
  rcases hd with hd | hd <;> simp only [hd, hα, ite_true, hxy, hxy.symm, ite_false] at h₀ <;>
    split_ifs at h₀ <;> norm_num at h₀

/-- At a point of one of the two generators, a counted domain vanishes on the other quadrants than
the one which it covers. -/
theorem regionAt_eq_zero_of_ne (hD : D ∈ H.cornerDomains χ c x y) {d e : Corner Point} {i : Fin n}
    (hd : d.point = H.point x i ∨ d.point = H.point y i) (hd₁ : 1 ≤ D (H.regionAt d))
    (he : e.point = d.point) (hne : e ≠ d) : D (H.regionAt e) = 0 := by
  by_contra h
  exact hne (hN.eq_of_mem_cornerDomains hσ hD hd he hd₁
    (Int.add_one_le_of_lt ((nonneg_of_mem_cornerDomains hD _).lt_of_ne' h)))

end IsNice

/-! ### Sweeping out a counted domain from one of its corners -/

variable (H σ χ) in
/-- The domain `D` counted between the generators `x` and `y` is swept out by the `k × l` grid
explored from its corner `c` at a point of `x`. Either `D` is a rectangle and the grid covers it
once, or `D` is a bigon and the grid, which then has a half turn, covers it twice. -/
structure IsSweptDomain (x y : H.Generator) (D : Region → ℤ) (c : Corner Point) (k l : ℕ) :
    Prop where
  /-- The domain is counted. -/
  mem : D ∈ H.cornerDomains χ c x y
  /-- The grid has positive width. -/
  width_pos : 0 < k
  /-- The grid has positive height. -/
  height_pos : 0 < l
  /-- The generator `x` uses the corner `(0, 0)`. -/
  point_start : H.point x (H.alpha c.point) = c.point
  /-- The generator `x` uses the corner `(k, l)`. -/
  point_far : H.point x (H.alpha (H.gridCorner σ c k l).point) = (H.gridCorner σ c k l).point
  /-- The generator `y` uses the corner `(k, 0)`. -/
  point_right : H.point y (H.alpha c.point) = (H.gridCorner σ c k 0).point
  /-- The generator `y` uses the corner `(0, l)`. -/
  point_top : H.point y (H.alpha (H.gridCorner σ c k l).point) = (H.gridCorner σ c 0 l).point
  /-- The generators differ exactly on the `α`-curves of the grid. -/
  point_ne_iff (i : Fin n) : H.point x i ≠ H.point y i ↔
    i = H.alpha c.point ∨ i = H.alpha (H.gridCorner σ c k l).point
  /-- The grid covers a rectangle once and a bigon twice. -/
  quadDomain_eq : H.alpha c.point ≠ H.alpha (H.gridCorner σ c k l).point ∧
      H.quadDomain σ c k l = D ∨
    H.gridCorner σ c k l = c.opposite ∧ H.quadDomain σ c k l = (2 : ℤ) • D

namespace IsSweptDomain

variable (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)

/-- A swept domain covers the cells of its grid. -/
theorem one_le (h : H.IsSweptDomain σ χ x y D c k l) {i j : ℕ} (hi : i < k) (hj : j < l) :
    1 ≤ D (H.regionAt (H.gridCorner σ c i j)) := by
  have h₁ := one_le_quadDomain (H := H) (σ := σ) (c := c) hi hj
  rcases h.quadDomain_eq with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> rw [h₂] at h₁
  · exact h₁
  · rw [Pi.smul_apply, smul_eq_mul] at h₁
    omega

/-- A swept domain only covers the cells of its grid. -/
theorem exists_regionAt_eq (h : H.IsSweptDomain σ χ x y D c k l) {r : Region} (hr : D r ≠ 0) :
    ∃ i < k, ∃ j < l, H.regionAt (H.gridCorner σ c i j) = r := by
  refine exists_regionAt_eq_of_quadDomain_ne_zero ?_
  rcases h.quadDomain_eq with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> rw [h₂]
  · exact hr
  · simpa using hr

include hN hσ

/-- The grid of a swept domain consists of squares and bigons. -/
theorem isQuadGrid (h : H.IsSweptDomain σ χ x y D c k l) : H.IsQuadGrid σ c k l :=
  isQuadGrid_iff.mpr fun i hi j hj => hN.isQuadAt hσ fun z e => by
    have := h.one_le hi hj
    rw [← e, basepoint_eq_zero_of_mem_cornerDomains h.mem] at this
    omega

/-- The grid explored from the corner at the other point of `x`. -/
theorem opposite (h : H.IsSweptDomain σ χ x y D c k l) :
    H.IsSweptDomain σ χ x y D (H.gridCorner σ c k l).opposite k l := by
  have e {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) :=
    (h.isQuadGrid hN hσ).gridCorner_opposite hσ.isCrossingSign hi hj
  have e₀ : H.gridCorner σ (H.gridCorner σ c k l).opposite k l = c.opposite := by
    rw [e le_rfl le_rfl, Nat.sub_self, Nat.sub_self, gridCorner_zero_zero]
  refine ⟨?_, h.width_pos, h.height_pos, ?_, ?_, ?_, ?_, fun i => ?_, ?_⟩
  · rw [cornerDomains_congr (c := c) (by simp)]
    exact h.mem
  · simpa using h.point_far
  · simpa [e₀] using h.point_start
  · rw [e le_rfl (Nat.zero_le _)]
    simpa using h.point_top
  · rw [e₀, e (Nat.zero_le _) le_rfl]
    simpa using h.point_right
  · rw [e₀, h.point_ne_iff, or_comm]
    simp
  · rw [e₀, (h.isQuadGrid hN hσ).quadDomain_opposite hσ.isCrossingSign]
    refine h.quadDomain_eq.imp (And.imp_left fun h => by simpa using h.symm)
      (And.imp_left fun h => by simp [h])

/-- A swept domain vanishes across the `β`-side of its grid. -/
theorem regionAt_crossBeta_eq_zero (h : H.IsSweptDomain σ χ x y D c k l) {j : ℕ} (hj : j < l) :
    D (H.regionAt (H.gridCorner σ c 0 j).crossBeta) = 0 := by
  have h₀ := nonneg_of_mem_cornerDomains h.mem
  have hconv := hN.hasConvexCorners_of_mem_cornerDomains hσ h.mem
  have h₁ {j : ℕ} (hj : j < l) := h.one_le h.width_pos hj
  induction j with
  | zero =>
    have := h₁ hj
    rw [gridCorner_zero_zero] at this ⊢
    exact hN.regionAt_eq_zero_of_ne hσ h.mem (.inl h.point_start.symm) this (point_crossBeta c)
      (crossBeta_ne c)
  | succ j ih =>
    -- There is no corner at the end of the step, since two quadrants are covered there.
    have h₂ := hconv.alphaArcBoundary_alphaBoundary_eq_zero (point_crossAlpha _)
      (crossAlpha_ne (H.gridCorner σ c 0 (j + 1))) (h₁ hj) (by
        rw [gridCorner_zero_succ, hσ.isCrossingSign.regionAt_crossAlpha_betaStep]
        exact h₁ (by omega))
    have h₃ := hσ.isCrossingSign.sub_crossBeta_betaStep D (H.gridCorner σ c 0 j)
    rw [← gridCorner_zero_succ, h₂, ih (by omega), mul_zero] at h₃
    have h₄ := hN.le_one_of_mem_cornerDomains hσ h.mem (H.regionAt (H.gridCorner σ c 0 (j + 1)))
    have h₅ := h₁ (show j < l by omega)
    have h₆ : 0 ≤ D (H.regionAt (H.gridCorner σ c 0 (j + 1)).crossBeta) := h₀ _
    omega

/-- The grid explored from the corner at the point of `y` on the `α`-curve of the first corner. -/
theorem crossBeta (h : H.IsSweptDomain σ χ x y D c k l) :
    H.IsSweptDomain σ χ y x D (H.gridCorner σ c k 0).crossBeta k l := by
  have hg := h.isQuadGrid hN hσ
  have e {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) := hg.gridCorner_crossBeta hσ.isCrossingSign hi hj
  have e₀ : H.gridCorner σ (H.gridCorner σ c k 0).crossBeta k l =
      (H.gridCorner σ c 0 l).crossBeta := by rw [e le_rfl le_rfl, Nat.sub_self]
  have hα₀ : H.alpha (H.gridCorner σ c k 0).point = H.alpha c.point := by
    rw [alpha_point_gridCorner, gridCorner_zero_zero]
  have hα : H.alpha (H.gridCorner σ c 0 l).point = H.alpha (H.gridCorner σ c k l).point :=
    (H.alpha_point_gridCorner σ c k l).symm
  refine ⟨?_, h.width_pos, h.height_pos, ?_, ?_, ?_, ?_, fun i => ?_, ?_⟩
  · rw [cornerDomains_comm (c := c) (by simp)]
    exact h.mem
  · rw [point_crossBeta, hα₀, h.point_right]
  · rw [e₀, point_crossBeta, hα, h.point_top]
  · rw [point_crossBeta, hα₀, e le_rfl (Nat.zero_le _), Nat.sub_self, gridCorner_zero_zero,
      point_crossBeta, h.point_start]
  · rw [e₀, point_crossBeta, hα, e (Nat.zero_le _) le_rfl, point_crossBeta, h.point_far,
      Nat.sub_zero]
  · rw [e₀, point_crossBeta, point_crossBeta, hα₀, hα, ← h.point_ne_iff, ne_comm]
  · rw [e₀, hg.quadDomain_crossBeta hσ.isCrossingSign, point_crossBeta, point_crossBeta, hα₀, hα]
    refine h.quadDomain_eq.imp id (And.imp_left fun h' => ?_)
    have h₁ := hg.gridCorner_opposite hσ.isCrossingSign (Nat.zero_le k) le_rfl
    rw [h', opposite_opposite, Nat.sub_zero, Nat.sub_self] at h₁
    rw [h₁, crossBeta_opposite, ← crossAlpha_crossBeta, crossBeta_crossBeta]

end IsSweptDomain

/-- An empty rectangle is swept out by its own grid. -/
private theorem IsEmptyRectangle.isSweptDomain (hR : H.IsEmptyRectangle σ x y c k l)
    (hD : H.gridDomain σ c k l ∈ H.hatDomains χ x y) :
    H.IsSweptDomain σ χ x y (H.gridDomain σ c k l) c k l := by
  obtain ⟨a, b, hab, hxa, hxb, hya, hyb, hxy⟩ := hR.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  obtain rfl : H.alpha (H.gridCorner σ c k l).point = b := by rw [← hxb]; simp
  have hk := hR.width_pos
  refine ⟨by rwa [cornerDomains_of_isPositive hR.isPositive], hk, hR.height_pos, hxa, hxb, hya, hyb,
    fun i => ⟨fun h => ?_, ?_⟩, .inl ⟨hab, ?_⟩⟩
  · contrapose! h
    exact hxy i h.1 h.2
  · rintro (rfl | rfl) e
    · rw [hxa, hya] at e
      have := hR.eq_of_point_eq 0 k.zero_le 0 l.zero_le k le_rfl 0 l.zero_le
        (by rwa [gridCorner_zero_zero])
      omega
    · rw [hxb, hyb] at e
      have := hR.eq_of_point_eq k le_rfl l le_rfl 0 k.zero_le l le_rfl e
      omega
  · rw [quadDomain_def, gridDomain_def]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have := isSquareGrid_iff.mp hR.isSquareGrid i (mem_range.mp hi) j (mem_range.mp hj)
    simp [quadCell_def, (isSquareAt_iff.mp this).1]

namespace IsEmptyBigon

omit [Fintype Region] in
/-- The rows of the grid covering a bigon twice, after the folded row. -/
private theorem gridCorner_eq_opposite (hσ : H.IsCrossingSign σ) (hB : H.IsEmptyBigon σ x y c k l)
    {i m : ℕ} (hi : i ≤ 2 * k + 1) (hm : m ≤ l) :
    H.gridCorner σ c i (l + 1 + m) = (H.gridCorner σ c (2 * k + 1 - i) (l - m)).opposite := by
  have hg : H.IsQuadGrid σ c (2 * k + 1) l := hB.isSquareGrid.isQuadGrid
  have e (i : ℕ) : H.gridCorner σ c i l = (H.alphaStep ^ i) (H.gridCorner σ c 0 l) := by
    rw [← gridCorner_add_left, add_zero]
  have h₀ : H.gridCorner σ c 0 (l + 1) = (H.gridCorner σ c (2 * k + 1) l).opposite := by
    rw [e (2 * k + 1), hσ.alphaStep_pow_eq_opposite_betaStep (k := k) (i := 0)
      (fun i hi => e i ▸ hB.isSquareAt i hi) (e k ▸ hB.cornerCount_eq_two) (by omega),
      opposite_opposite, gridCorner_zero_succ, pow_zero, Equiv.Perm.one_apply]
  have h₁ : (H.betaStep σ ^ m) (H.gridCorner σ c (2 * k + 1) (l - m)) =
      H.gridCorner σ c (2 * k + 1) l := by
    have := hg.gridCorner_gridCorner hσ 0 (i₀ := 2 * k + 1) (j₀ := l - m) (j := m) le_rfl (by omega)
    rwa [gridCorner_zero_left, zero_add, Nat.add_sub_cancel' hm] at this
  have h₂ : (H.alphaStep ^ i) (H.gridCorner σ c (2 * k + 1 - i) (l - m)) =
      H.gridCorner σ c (2 * k + 1) (l - m) := by
    rw [← gridCorner_add_left, Nat.add_sub_cancel' hi]
  rw [← add_zero i, gridCorner_add_left, add_comm, ← gridCorner_gridCorner_zero_left, h₀,
    gridCorner_zero_left, ← h₁, betaStep_pow_opposite_betaStep_pow, ← h₂,
    alphaStep_pow_opposite_alphaStep_pow, add_zero]

omit [Fintype Region] in
/-- The grid covering a bigon twice consists of squares and bigons. -/
private theorem isQuadGrid (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hB : H.IsEmptyBigon σ x y c k l) : H.IsQuadGrid σ c (2 * k + 1) (2 * l + 1) := by
  refine isQuadGrid_iff.mpr fun i hi j hj => hN.isQuadAt hσ ?_
  rcases le_or_gt j l with hj' | hj'
  · exact hB.basepoint_ne i hi j hj'
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj'
    have hg : H.IsQuadGrid σ c (2 * k + 1) l := hB.isSquareGrid.isQuadGrid
    rw [show l + m + 1 = l + 1 + m by omega,
      hB.gridCorner_eq_opposite hσ.isCrossingSign hi.le (by omega),
      show 2 * k + 1 - i = 2 * k - i + 1 by omega, show l - m = l - m - 1 + 1 by omega,
      hg.regionAt_opposite_gridCorner_succ hσ.isCrossingSign (by omega) (by omega)]
    exact hB.basepoint_ne _ (by omega) _ (by omega)

/-- A sum with a symmetry fixing the middle term. -/
private theorem sum_range_eq_two_nsmul_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ)
    (hf : ∀ i ≤ m, f (2 * m - i) = f i) :
    ∑ i ∈ range (2 * m + 1), f i = 2 • ∑ i ∈ range m, f i + f m := by
  rw [sum_range_two_mul_add_one_eq_sum_add_add, smul_sum]
  exact congrArg (· + f m) (sum_congr rfl fun i hi => by
    rw [hf i (mem_range.mp hi).le, two_nsmul])

omit [Fintype Region] in
/-- The grid with a half turn covers the bigon twice. -/
private theorem quadDomain_eq (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hB : H.IsEmptyBigon σ x y c k l) :
    H.quadDomain σ c (2 * k + 1) (2 * l + 1) = (2 : ℤ) • H.bigonDomain σ c k l := by
  have hg := hB.isQuadGrid hN hσ
  have hc : H.gridCorner σ c (2 * k + 1) (2 * l + 1) = c.opposite := by
    rw [show 2 * l + 1 = l + 1 + l by omega,
      hB.gridCorner_eq_opposite hσ.isCrossingSign le_rfl le_rfl]
    simp
  have hcell {i j : ℕ} (hi : i ≤ 2 * k) (hj : j ≤ 2 * l) :
      H.quadCell (H.gridCorner σ c (2 * k - i) (2 * l - j)) =
        H.quadCell (H.gridCorner σ c i j) := by
    have := quadCell_congr (hg.regionAt_gridCorner_opposite hσ.isCrossingSign (i := i) (j := j)
      (by omega) (by omega))
    rw [hc, opposite_opposite] at this
    exact this.symm
  have hsq {d : Corner Point} (hd : H.IsSquareAt σ d) :
      H.quadCell d = Pi.single (H.regionAt d) 1 := by
    simp [quadCell_def, (isSquareAt_iff.mp hd).1]
  rw [quadDomain_def, sum_comm, sum_range_eq_two_nsmul_add _ l fun j hj => ?_,
    sum_range_eq_two_nsmul_add _ k fun i hi => ?_, bigonDomain_def, gridDomain_def, gridDomain_def,
    sum_range_succ (n := k), sum_comm (s := range (2 * k + 1))]
  · have h₁ : ∑ j ∈ range l, ∑ i ∈ range (2 * k + 1), H.quadCell (H.gridCorner σ c i j) =
        ∑ j ∈ range l, ∑ i ∈ range (2 * k + 1),
          Pi.single (H.regionAt (H.gridCorner σ c i j)) 1 :=
      sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
        hsq (isSquareGrid_iff.mp hB.isSquareGrid i (mem_range.mp hi) j (mem_range.mp hj))
    have h₂ : ∑ i ∈ range k, H.quadCell (H.gridCorner σ c i l) =
        ∑ i ∈ range k, Pi.single (H.regionAt (H.gridCorner σ c i l)) 1 :=
      sum_congr rfl fun i hi => hsq (hB.isSquareAt i (mem_range.mp hi))
    have h₃ : H.quadCell (H.gridCorner σ c k l) =
        (2 : ℤ) • Pi.single (H.regionAt (H.gridCorner σ c k l)) 1 := by
      rw [quadCell_def, ite_eq_left hB.cornerCount_eq_two, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [sum_range_one, gridCorner_gridCorner_zero_left, zero_add]
    rw [h₁, h₂, h₃]
    simp only [two_smul]
    abel
  · rw [← hcell (by omega) (by omega)]
    congr 2 <;> omega
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← hcell (i := i) (by omega) (by omega)]
    congr 2

/-- An empty bigon is swept out by a grid with a half turn. -/
private theorem isSweptDomain (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hB : H.IsEmptyBigon σ x y c k l) (hD : H.bigonDomain σ c k l ∈ H.hatDomains χ x y) :
    H.IsSweptDomain σ χ x y (H.bigonDomain σ c k l) c (2 * k + 1) (2 * l + 1) := by
  obtain ⟨a, hxa, hya, hxy⟩ := hB.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  have hc : H.gridCorner σ c (2 * k + 1) (2 * l + 1) = c.opposite := by
    rw [show 2 * l + 1 = l + 1 + l by omega,
      hB.gridCorner_eq_opposite hσ.isCrossingSign le_rfl le_rfl]
    simp
  have hc' : H.gridCorner σ c 0 (2 * l + 1) = (H.gridCorner σ c (2 * k + 1) 0).opposite := by
    rw [show 2 * l + 1 = l + 1 + l by omega,
      hB.gridCorner_eq_opposite hσ.isCrossingSign (Nat.zero_le _) le_rfl]
    simp
  refine ⟨by rwa [cornerDomains_of_isPositive hB.isPositive], by omega, by omega, hxa, ?_, hya, ?_,
    fun i => ⟨fun h => ?_, ?_⟩, .inr ⟨hc, hB.quadDomain_eq hN hσ⟩⟩
  · rwa [hc, point_opposite]
  · rwa [hc, hc', point_opposite, point_opposite]
  · contrapose! h
    exact hxy i h.1
  · rw [hc, point_opposite, or_self]
    rintro rfl e
    rw [hxa, hya] at e
    have := hB.eq_of_point_eq 0 (Nat.zero_le _) 0 l.zero_le _ le_rfl 0 l.zero_le
      (by rwa [gridCorner_zero_zero])
    omega

end IsEmptyBigon

/-- **Every counted domain is swept out from each of its corners**: if `D` covers the quadrant `c`
at a point of `x`, then a grid explored from `c` sweeps out `D`. -/
theorem IsNice.exists_isSweptDomain (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hD : D ∈ H.cornerDomains χ c x y) (hc : H.point x (H.alpha c.point) = c.point)
    (hc₁ : 1 ≤ D (H.regionAt c)) : ∃ k l, H.IsSweptDomain σ χ x y D c k l := by
  have base {x y : H.Generator} (hD : D ∈ H.hatDomains χ x y) :
      ∃ c k l, H.IsSweptDomain σ χ x y D c k l := by
    rcases (hN.mem_hatDomains_iff hσ).mp hD with ⟨c, k, l, hB, rfl⟩ | ⟨c, k, l, hR, rfl⟩
    · exact ⟨c, _, _, hB.isSweptDomain hN hσ hD⟩
    · exact ⟨c, _, _, hR.isSweptDomain hD⟩
  obtain ⟨d, k, l, h⟩ : ∃ d k l, H.IsSweptDomain σ χ x y D d k l := by
    rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h
    · exact base h
    · obtain ⟨d, k, l, h⟩ := base h
      exact ⟨_, k, l, h.crossBeta hN hσ⟩
  have hi : H.point x (H.alpha c.point) ≠ H.point y (H.alpha c.point) := fun e => by
    have := hN.regionAt_eq_zero_of_mem_cornerDomains hσ hD e hc.symm
    omega
  refine ⟨k, l, ?_⟩
  have hd₁ {d : Corner Point} (h : H.IsSweptDomain σ χ x y D d k l) : 1 ≤ D (H.regionAt d) := by
    simpa using h.one_le h.width_pos h.height_pos
  rcases (h.point_ne_iff _).mp hi with e | e
  · rw [hN.eq_of_mem_cornerDomains hσ hD (.inl h.point_start.symm)
      (by rw [← hc, e, h.point_start]) (hd₁ h) hc₁]
    exact h
  · have h' := h.opposite hN hσ
    rw [hN.eq_of_mem_cornerDomains hσ hD (.inl h'.point_start.symm)
      (by rw [point_opposite, ← hc, e, h.point_far]) (hd₁ h') hc₁]
    exact h'

end HeegaardRegionSystem

end TauCeti
