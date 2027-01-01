/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Nice.QuadGrid
public import TauCeti.LowDimTopology.Heegaard.EmptyBigon
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Sweeping out the counted domains of a nice Heegaard diagram

In a nice Heegaard diagram whose regions without basepoints have connected boundary
(`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`), the domains counted by the hat
differential are the empty embedded bigons and rectangles
(`TauCeti.HeegaardRegionSystem.IsNice.mem_hatDomains_iff`). This file describes both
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
* `TauCeti.HeegaardRegionSystem.IsEmptyRectangle.isSweptDomain`,
  `TauCeti.HeegaardRegionSystem.IsEmptyBigon.isSweptDomain`: rectangles and bigons are swept out.
* `TauCeti.HeegaardRegionSystem.IsNice.exists_isSweptDomain`: a counted domain is swept out from
  each of its corners.
* `TauCeti.HeegaardRegionSystem.IsSweptDomain.eq_of_le`: two counted domains swept out from the same
  corner, one by a part of the grid of the other, are equal.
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

variable (H) in
/-- The domains counted by the hat differential between the generators `x` and `y`, in the
direction for which the quadrant `c` can be their corner at a point of `x`: from `x` to `y` if `c`
is positive, and from `y` to `x` otherwise. -/
def cornerDomains (χ : Region → ℤ) (c : Corner Point) (x y : H.Generator) : Set (Region → ℤ) :=
  if c.IsPositive then H.hatDomains χ x y else H.hatDomains χ y x

theorem cornerDomains_def :
    H.cornerDomains χ c x y = if c.IsPositive then H.hatDomains χ x y else H.hatDomains χ y x :=
  (rfl)

/-- A domain is counted in the direction of the quadrant `c`. -/
theorem mem_cornerDomains_iff : D ∈ H.cornerDomains χ c x y ↔
    c.IsPositive ∧ D ∈ H.hatDomains χ x y ∨ ¬c.IsPositive ∧ D ∈ H.hatDomains χ y x := by
  by_cases hc : c.IsPositive <;> simp [cornerDomains_def, hc]

/-- For a positive quadrant the domains are counted from `x` to `y`. -/
@[simp]
theorem cornerDomains_of_isPositive (hc : c.IsPositive) :
    H.cornerDomains χ c x y = H.hatDomains χ x y :=
  ite_eq_left hc

/-- For a quadrant which is not positive the domains are counted from `y` to `x`. -/
@[simp]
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

/-- The quadrant of a counted domain at a point of its first generator has the sign for which the
domain is counted. -/
theorem isPositive_iff_of_mem_cornerDomains (hD : D ∈ H.cornerDomains χ c x y) {d : Corner Point}
    (hd : H.point x (H.alpha d.point) = d.point) (hd₁ : 1 ≤ D (H.regionAt d)) :
    d.IsPositive ↔ c.IsPositive := by
  have hi : H.point x (H.alpha d.point) ≠ H.point y (H.alpha d.point) := fun e => by
    have := hN.regionAt_eq_zero_of_mem_cornerDomains hσ hD e hd.symm
    omega
  have hD0 := nonneg_of_mem_cornerDomains hD
  have huniq {e : Corner Point} (he : e.point = d.point) (he₁ : 1 ≤ D (H.regionAt e)) : e = d :=
    hN.eq_of_mem_cornerDomains hσ hD (.inl hd.symm) he hd₁ he₁
  by_cases hc : c.IsPositive
  · rw [cornerDomains_of_isPositive hc] at hD
    obtain ⟨e, he, he', he₁⟩ :=
      (HeegaardRegionSystem.mem_hatDomains_iff.mp hD).1.exists_isPositive_one_le hD0 hi
    rw [← huniq (he.trans hd) he₁]
    exact iff_of_true he' hc
  · rw [cornerDomains_of_not_isPositive hc] at hD
    obtain ⟨e, he, he', he₁⟩ :=
      (HeegaardRegionSystem.mem_hatDomains_iff.mp hD).1.exists_not_isPositive_one_le hD0 hi.symm
    rw [← huniq (he.trans hd) he₁]
    exact iff_of_false he' hc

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

/-- A swept domain does not move the points of `x` off the `α`-curves of the first and last
corners of its grid. For a bigon these are the same curve. -/
theorem point_eq_of_ne (h : H.IsSweptDomain σ χ x y D c k l) {i : Fin n}
    (h₁ : i ≠ H.alpha c.point) (h₂ : i ≠ H.alpha (H.gridCorner σ c k l).point) :
    H.point x i = H.point y i :=
  not_not.mp (mt (h.point_ne_iff i).mp (not_or.mpr ⟨h₁, h₂⟩))

/-- The grid explored from the opposite of the last corner of the grid, the corner `(k, l)`, which
is at a point of `x` too. For a bigon this is the opposite of the first corner. -/
theorem opposite (h : H.IsSweptDomain σ χ x y D c k l) (hσ : H.IsCrossingSign σ)
    (hg : H.IsQuadGrid σ c k l) :
    H.IsSweptDomain σ χ x y D (H.gridCorner σ c k l).opposite k l := by
  have e {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) := hg.gridCorner_opposite hσ hi hj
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
  · rw [e₀, hg.quadDomain_opposite hσ]
    refine h.quadDomain_eq.imp (And.imp_left fun h => by simpa using h.symm)
      (And.imp_left fun h => by simp [h])

/-- The grid explored from the corner at the point of `y` on the `α`-curve of the first corner. -/
theorem crossBeta (h : H.IsSweptDomain σ χ x y D c k l) (hσ : H.IsCrossingSign σ)
    (hg : H.IsQuadGrid σ c k l) :
    H.IsSweptDomain σ χ y x D (H.gridCorner σ c k 0).crossBeta k l := by
  have e {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) := hg.gridCorner_crossBeta hσ hi hj
  have e₀ : H.gridCorner σ (H.gridCorner σ c k 0).crossBeta k l =
      (H.gridCorner σ c 0 l).crossBeta := by rw [e le_rfl le_rfl, Nat.sub_self]
  have hα₀ : H.alpha (H.gridCorner σ c k 0).point = H.alpha c.point :=
    H.alpha_point_gridCorner_zero σ c k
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
  · rw [e₀, hg.quadDomain_crossBeta hσ, point_crossBeta, point_crossBeta, hα₀, hα]
    refine h.quadDomain_eq.imp id (And.imp_left fun h' => ?_)
    rw [hg.gridCorner_eq_opposite hσ h' (Nat.zero_le k) le_rfl, Nat.sub_zero, Nat.sub_self,
      crossBeta_opposite, ← crossAlpha_crossBeta, crossBeta_crossBeta]

include hN hσ

/-- The grid of a swept domain consists of squares and bigons. -/
theorem isQuadGrid (h : H.IsSweptDomain σ χ x y D c k l) : H.IsQuadGrid σ c k l :=
  isQuadGrid_iff.mpr fun i hi j hj => hN.isQuadAt hσ fun z e => by
    have := h.one_le hi hj
    rw [← e, basepoint_eq_zero_of_mem_cornerDomains h.mem] at this
    omega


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

/-- A swept domain covers the first corner of its grid, and no other quadrant there. -/
theorem regionAt_start (h : H.IsSweptDomain σ χ x y D c k l) :
    D (H.regionAt c) = 1 ∧
      ∀ d : Corner Point, d.point = c.point → d ≠ c → D (H.regionAt d) = 0 := by
  have h₁ : 1 ≤ D (H.regionAt c) := by simpa using h.one_le h.width_pos h.height_pos
  exact ⟨le_antisymm (hN.le_one_of_mem_cornerDomains hσ h.mem _) h₁, fun d hd hne =>
    hN.regionAt_eq_zero_of_ne hσ h.mem (.inl h.point_start.symm) h₁ hd hne⟩

/-- A swept domain near a point inside the `β`-side of its grid from the first corner: it covers
the two quadrants on one side of the `β`-curve. -/
theorem regionAt_side (h : H.IsSweptDomain σ χ x y D c k l) {j : ℕ} (hj₀ : 0 < j) (hj : j < l) :
    D (H.regionAt (H.gridCorner σ c 0 j)) = 1 ∧
      D (H.regionAt (H.gridCorner σ c 0 j).crossAlpha) = 1 ∧
        D (H.regionAt (H.gridCorner σ c 0 j).opposite) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj₀
  rw [zero_add] at *
  have h₁ {j : ℕ} (hj : j < l) : D (H.regionAt (H.gridCorner σ c 0 j)) = 1 :=
    le_antisymm (hN.le_one_of_mem_cornerDomains hσ h.mem _) (h.one_le h.width_pos hj)
  refine ⟨h₁ hj, ?_, ?_⟩
  · rw [gridCorner_zero_succ, hσ.isCrossingSign.regionAt_crossAlpha_betaStep, h₁ (by omega)]
  · rw [gridCorner_zero_succ, hσ.isCrossingSign.regionAt_opposite_betaStep,
      h.regionAt_crossBeta_eq_zero hN hσ (by omega)]

/-- Two domains counted from `x` which are swept out from the same corner, one by a part of the grid
of the other, are equal. -/
theorem eq_of_le {E₁ E₂ : Region → ℤ} {y₁ y₂ : H.Generator} {k₁ k₂ l₁ l₂ : ℕ}
    (h₁ : H.IsSweptDomain σ χ x y₁ E₁ c k₁ l₁) (h₂ : H.IsSweptDomain σ χ x y₂ E₂ c k₂ l₂)
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) : E₁ = E₂ := by
  have hle : E₁ ≤ E₂ := fun r => by
    by_cases hr : E₁ r = 0
    · exact hr.trans_le (nonneg_of_mem_cornerDomains h₂.mem r)
    · obtain ⟨i, hi, j, hj, rfl⟩ := h₁.exists_regionAt_eq hr
      exact (hN.le_one_of_mem_cornerDomains hσ h₁.mem _).trans
        (h₂.one_le (hi.trans_le hk) (hj.trans_le hl))
  have m₁ := h₁.mem
  have m₂ := h₂.mem
  by_cases hc : c.IsPositive
  · simp only [cornerDomains_of_isPositive hc] at m₁ m₂
    obtain rfl := hN.right_eq_of_mem_hatDomains_of_le m₂ m₁ hle
    exact ((hN.weaklyAdmissibleAt _).eq_of_mem_hatDomains_of_le m₂ m₁ hle).symm
  · simp only [cornerDomains_of_not_isPositive hc] at m₁ m₂
    obtain rfl := hN.left_eq_of_mem_hatDomains_of_le m₂ m₁ hle
    exact ((hN.weaklyAdmissibleAt _).eq_of_mem_hatDomains_of_le m₂ m₁ hle).symm

end IsSweptDomain

/-- An empty rectangle is swept out by its own grid. -/
theorem IsEmptyRectangle.isSweptDomain (hR : H.IsEmptyRectangle σ x y c k l)
    (hD : H.gridDomain σ c k l ∈ H.hatDomains χ x y) :
    H.IsSweptDomain σ χ x y (H.gridDomain σ c k l) c k l := by
  obtain ⟨a, b, hab, hxa, hxb, hya, hyb, -⟩ := hR.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  obtain rfl : H.alpha (H.gridCorner σ c k l).point = b := by rw [← hxb]; simp
  exact ⟨by rwa [cornerDomains_of_isPositive hR.isPositive], hR.width_pos, hR.height_pos, hxa, hxb,
    hya, hyb, hR.point_ne_iff, .inl ⟨hab, hR.isSquareGrid.quadDomain_eq_gridDomain⟩⟩

namespace IsEmptyBigon

omit [Fintype Region] in
/-- The rows of the grid covering a bigon twice, after the folded row. -/
private theorem gridCorner_eq_opposite (hσ : H.IsCrossingSign σ) (hB : H.IsEmptyBigon σ x y c k l)
    {i m : ℕ} (hi : i ≤ 2 * k + 1) (hm : m ≤ l) :
    H.gridCorner σ c i (l + 1 + m) = (H.gridCorner σ c (2 * k + 1 - i) (l - m)).opposite := by
  have hg : H.IsQuadGrid σ c (2 * k + 1) l := hB.isSquareGrid.isQuadGrid
  have h₀ : H.gridCorner σ c 0 (l + 1) = (H.gridCorner σ c (2 * k + 1) l).opposite := by
    rw [gridCorner_eq_opposite_betaStep hσ hB.isSquareAt hB.cornerCount_eq_two (i := 0)
      (j := 2 * k + 1) (by omega), opposite_opposite, gridCorner_zero_succ]
  rw [add_comm (l + 1) m, ← gridCorner_gridCorner_zero_left, h₀, hg.gridCorner_opposite hσ hi hm]

omit [Fintype Region] in
/-- The top row of the grid covering a bigon twice is the first row, turned by a half turn. -/
private theorem gridCorner_two_mul_add_one (hσ : H.IsCrossingSign σ)
    (hB : H.IsEmptyBigon σ x y c k l) {i : ℕ} (hi : i ≤ 2 * k + 1) :
    H.gridCorner σ c i (2 * l + 1) = (H.gridCorner σ c (2 * k + 1 - i) 0).opposite := by
  rw [show 2 * l + 1 = l + 1 + l by omega, hB.gridCorner_eq_opposite hσ hi le_rfl, Nat.sub_self]

omit [Fintype Region] in
/-- **The half turn of the grid covering a bigon twice**: its last corner is opposite its first
one. -/
theorem gridCorner_two_mul_add_one_two_mul_add_one (hσ : H.IsCrossingSign σ)
    (hB : H.IsEmptyBigon σ x y c k l) :
    H.gridCorner σ c (2 * k + 1) (2 * l + 1) = c.opposite := by
  simpa using hB.gridCorner_two_mul_add_one hσ le_rfl

omit [Fintype Region] in
/-- The grid covering a bigon twice consists of squares and bigons. -/
theorem isQuadGrid (hσ : H.IsCrossingSign σ) (hB : H.IsEmptyBigon σ x y c k l) :
    H.IsQuadGrid σ c (2 * k + 1) (2 * l + 1) := by
  have hg : H.IsQuadGrid σ c (2 * k + 1) l := hB.isSquareGrid.isQuadGrid
  -- The middle row consists of squares, the bigon, and the same squares after the half turn.
  have hmid : H.IsQuadGrid σ (H.gridCorner σ c 0 l) (2 * k + 1) 1 := by
    refine isQuadGrid_iff.mpr fun i hi j hj => ?_
    obtain rfl : j = 0 := by omega
    rw [gridCorner_gridCorner_zero_left, zero_add]
    rcases lt_trichotomy i k with hik | rfl | hik
    · exact isQuadAt_iff.mpr (.inr (hB.isSquareAt i hik))
    · exact isQuadAt_iff.mpr (.inl hB.cornerCount_eq_two)
    · rw [gridCorner_eq_opposite_betaStep hσ hB.isSquareAt hB.cornerCount_eq_two
        (i := 2 * k - i + 1) (by omega), gridCorner_succ_left]
      exact (isQuadAt_iff.mpr (.inr (hB.isSquareAt _ (by omega)))).opposite_betaStep_alphaStep hσ
  have htop : H.IsQuadGrid σ (H.gridCorner σ c 0 (l + 1)) (2 * k + 1) l := by
    have h := hB.gridCorner_eq_opposite hσ (Nat.zero_le _) (Nat.zero_le l)
    rw [add_zero, Nat.sub_zero, Nat.sub_zero] at h
    rw [h]
    exact hg.opposite hσ
  rw [show 2 * l + 1 = l + 1 + l by omega]
  exact (hg.add_right hmid).add_right htop

omit [Fintype Region] in
/-- The grid with a half turn covers the bigon twice. -/
theorem quadDomain_eq (hσ : H.IsCrossingSign σ) (hB : H.IsEmptyBigon σ x y c k l) :
    H.quadDomain σ c (2 * k + 1) (2 * l + 1) = (2 : ℤ) • H.bigonDomain σ c k l := by
  have hcell {i j : ℕ} (hi : i < 2 * k + 1) (hj : j < 2 * l + 1) :=
    (hB.isQuadGrid hσ).quadCell_gridCorner_sub hσ
      (hB.gridCorner_two_mul_add_one_two_mul_add_one hσ) hi hj
  -- The rows after the middle one are those before it, turned by the half turn.
  have hrows : ∑ j ∈ range (2 * l + 1), ∑ i ∈ range (2 * k + 1),
      H.quadCell (H.gridCorner σ c i j) =
        2 • ∑ j ∈ range l, ∑ i ∈ range (2 * k + 1), H.quadCell (H.gridCorner σ c i j) +
          ∑ i ∈ range (2 * k + 1), H.quadCell (H.gridCorner σ c i l) := by
    refine sum_range_two_mul_add_one_eq_two_nsmul_add _ l fun j hj => ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← hcell (i := i) (by omega) (by omega)]
    congr 2
  -- The middle row is folded at the bigon.
  have hmid : ∑ i ∈ range (2 * k + 1), H.quadCell (H.gridCorner σ c i l) =
      2 • ∑ i ∈ range k, H.quadCell (H.gridCorner σ c i l) + H.quadCell (H.gridCorner σ c k l) := by
    refine sum_range_two_mul_add_one_eq_two_nsmul_add _ k fun i hi => ?_
    rw [← hcell (by omega) (by omega)]
    congr 2 <;> omega
  -- The squares of the grid, and of the folded row.
  have hsq : ∑ j ∈ range l, ∑ i ∈ range (2 * k + 1), H.quadCell (H.gridCorner σ c i j) =
      H.gridDomain σ c (2 * k + 1) l := by
    rw [sum_comm, ← quadDomain_def, hB.isSquareGrid.quadDomain_eq_gridDomain]
  have hrow : ∑ i ∈ range k, H.quadCell (H.gridCorner σ c i l) =
      H.gridDomain σ (H.gridCorner σ c 0 l) k 1 := by
    rw [← hB.isSquareGrid_row.quadDomain_eq_gridDomain, quadDomain_def]
    simp only [sum_range_one, gridCorner_gridCorner_zero_left, zero_add]
  have hfold : H.quadCell (H.gridCorner σ c k l) =
      (2 : ℤ) • Pi.single (H.regionAt (H.gridCorner σ c k l)) 1 := by
    rw [quadCell_of_cornerCount_eq_two hB.cornerCount_eq_two, ← Pi.single_smul, smul_eq_mul,
      mul_one]
  rw [quadDomain_def, sum_comm, hrows, hmid, hsq, hrow, hfold, bigonDomain_eq_add_single]
  simp only [two_smul]
  abel

/-- An empty bigon is swept out by a grid with a half turn. -/
theorem isSweptDomain (hσ : H.IsCrossingSign σ) (hB : H.IsEmptyBigon σ x y c k l)
    (hD : H.bigonDomain σ c k l ∈ H.hatDomains χ x y) :
    H.IsSweptDomain σ χ x y (H.bigonDomain σ c k l) c (2 * k + 1) (2 * l + 1) := by
  obtain ⟨a, hxa, hya, -⟩ := hB.exists_corners
  obtain rfl : H.alpha c.point = a := by rw [← hxa]; simp
  have hc := hB.gridCorner_two_mul_add_one_two_mul_add_one hσ
  have hc' := hB.gridCorner_two_mul_add_one hσ (Nat.zero_le _)
  rw [Nat.sub_zero] at hc'
  refine ⟨by rwa [cornerDomains_of_isPositive hB.isPositive], by omega, by omega, hxa, ?_, hya, ?_,
    fun i => ?_, .inr ⟨hc, hB.quadDomain_eq hσ⟩⟩
  · rwa [hc, point_opposite]
  · rwa [hc, hc', point_opposite, point_opposite]
  · rw [hc, point_opposite, or_self]
    exact hB.point_ne_iff i

end IsEmptyBigon

/-- **Every counted domain is swept out from each of its corners**: if `D` covers the quadrant `c`
at a point of `x`, then a grid explored from `c` sweeps out `D`. -/
theorem IsNice.exists_isSweptDomain (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hD : D ∈ H.cornerDomains χ c x y) (hc : H.point x (H.alpha c.point) = c.point)
    (hc₁ : 1 ≤ D (H.regionAt c)) : ∃ k l, H.IsSweptDomain σ χ x y D c k l := by
  have base {x y : H.Generator} (hD : D ∈ H.hatDomains χ x y) :
      ∃ c k l, H.IsSweptDomain σ χ x y D c k l := by
    rcases (hN.mem_hatDomains_iff hσ).mp hD with ⟨c, k, l, hB, rfl⟩ | ⟨c, k, l, hR, rfl⟩
    · exact ⟨c, _, _, hB.isSweptDomain hσ.isCrossingSign hD⟩
    · exact ⟨c, _, _, hR.isSweptDomain hD⟩
  obtain ⟨d, k, l, h⟩ : ∃ d k l, H.IsSweptDomain σ χ x y D d k l := by
    rcases mem_hatDomains_or_of_mem_cornerDomains hD with h | h
    · exact base h
    · obtain ⟨d, k, l, h⟩ := base h
      exact ⟨_, k, l, h.crossBeta hσ.isCrossingSign (h.isQuadGrid hN hσ)⟩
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
  · have h' := h.opposite hσ.isCrossingSign (h.isQuadGrid hN hσ)
    rw [hN.eq_of_mem_cornerDomains hσ hD (.inl h'.point_start.symm)
      (by rw [point_opposite, ← hc, e, h.point_far]) (hd₁ h') hc₁]
    exact h'

end HeegaardRegionSystem

end TauCeti
