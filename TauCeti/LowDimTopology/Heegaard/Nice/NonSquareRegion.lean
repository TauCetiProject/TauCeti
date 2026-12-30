/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Rectangle
import TauCeti.InformationTheory.Hamming
import TauCeti.LowDimTopology.Heegaard.Swap.Basic
import Mathlib.Tactic.Linarith

/-!
# Counted domains of a nice Heegaard diagram which are not made of squares only

In a nice Heegaard diagram every region without basepoints is a bigon or a square. This file proves
two statements on the domains counted by the hat differential, that is, the nonnegative domains of
Maslov index one avoiding the basepoints:

* a counted domain between two generators which differ on one `α`-curve covers a bigon
  (`TauCeti.HeegaardRegionSystem.IsNice.exists_cornerCount_eq_two`);
* there is no counted domain from a generator to itself
  (`TauCeti.HeegaardRegionSystem.IsNice.hatDomains_self`).

The index and the point measures leave one other possibility in each case: a domain made of squares
only, with a convex corner at one of the two moved points and a corner of angle `3π / 2` at the
other, or bounded by a whole curve through a point of the generator. Both possibilities are
excluded by the same argument, which is not a count of multiplicities.

**The argument.** Let the domain `D` cover a quadrant `c` at the point in question and not the one
across the `β`-curve. Explore the grid of squares `F(i, j)` from `c`, by `j` steps along the
`β`-curves and `i` steps along the `α`-curves (`TauCeti.HeegaardRegionSystem.gridCorner`), over the
rows whose first square is in `D`. The `α`-curve through `c` is closed, and it comes back to `c`
from the quadrant across the `β`-curve, which is outside `D`. So there is a first column where the
grid leaves `D`, across a `β`-arc. Followed along its `β`-curve, this side of `D` can only end at
`c`, and it runs there against the first column. So a corner of the grid is opposite to a corner of
the first column, which is impossible in a grid of squares
(`TauCeti.HeegaardRegionSystem.IsSquareGrid.gridCorner_ne_opposite`).

As in `TauCeti.LowDimTopology.Heegaard.Rectangle`, the boundary of every region without basepoints
is assumed to be connected (`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`), so that a
region with four corners is a square. No admissibility is assumed. The first statement is the start
of the description of the counted domains moving one point as empty embedded bigons
(`TauCeti.LowDimTopology.Heegaard.EmptyBigon`).

## Main results

* `TauCeti.HeegaardRegionSystem.IsNice.exists_cornerCount_eq_two`: a counted domain moving one point
  covers a bigon.
* `TauCeti.HeegaardRegionSystem.IsNice.hatDomains_self`: no domain is counted from a generator to
  itself.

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
  {D : Region → ℤ} {x y : H.Generator}

/-- **Leaving a domain across the `β`-curves.** Among the quadrants of the sign of `c` at the points
of the generator `x`, let `c` be the only one which `D` covers and the only one from which an
`α`-step enters `D` backwards, and let `D` have no corner of the sign of `c` elsewhere. If an
`α`-step leaves `D`, then the quadrant opposite to its end is reached from `c` along the `β`-curve,
without leaving `D` before. -/
private theorem exists_opposite_eq_betaStep_pow [Finite Point] (hσ : H.IsCrossingSign σ)
    (hD0 : 0 ≤ D)
    (hx : ∀ d : Corner Point, (∃ i, H.point x i = d.point) → (d.IsPositive ↔ c.IsPositive) →
      1 ≤ D (H.regionAt d) → d = c)
    (hx' : ∀ d : Corner Point, (∃ i, H.point x i = d.point) → (d.IsPositive ↔ c.IsPositive) →
      D (H.regionAt d) < D (H.regionAt d.crossBeta) → d.opposite = c)
    (hc : ∀ p, (∀ i, H.point x i ≠ p) →
      0 ≤ (if c.IsPositive then 1 else -1) * H.alphaArcBoundary (H.alphaBoundary D) p)
    {d : Corner Point} (hd : d.IsPositive ↔ c.IsPositive)
    (hlt : D (H.regionAt d) < D (H.regionAt d.crossBeta)) :
    ∃ m, d.opposite = (H.betaStep σ ^ m) c ∧
      ∀ j < m, 1 ≤ D (H.regionAt ((H.betaStep σ ^ j) c)) := by
  -- Walk along the `β`-curve from `d` to the point of `x` on this curve.
  obtain ⟨m, hm⟩ := H.exists_point_betaStep_pow_eq σ d (p := H.betaPoint x (H.beta d.point))
    (H.beta_betaPoint x _)
  replace hm : ∃ i, H.point x i = ((H.betaStep σ ^ m) d).point :=
    ⟨_, (H.point_alpha_eq_iff_betaPoint_beta_eq x _).mpr (by rw [hm, H.beta_betaPoint])⟩
  have hpos {e : Corner Point} : 0 ≤ D (H.regionAt e) := hD0 _
  induction m generalizing d with
  | zero => exact ⟨0, by simpa using hx' d (by simpa using hm) hd hlt, by simp⟩
  | succ m ih =>
    rw [pow_succ, Equiv.Perm.mul_apply] at hm
    have ho : 1 ≤ D (H.regionAt (H.betaStep σ d).opposite) := by
      have := hpos (e := d)
      rw [hσ.regionAt_opposite_betaStep]
      omega
    by_cases hu : ∃ i, H.point x i = (H.betaStep σ d).point
    · have hu := hx (H.betaStep σ d).opposite (by simpa only [point_opposite] using hu)
        (by simpa using hd) ho
      refine ⟨1, by rw [pow_one, ← hu, betaStep_opposite_betaStep], fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rwa [pow_zero, Equiv.Perm.one_apply, ← hu]
    · have hs := hσ.sub_crossBeta_betaStep D d
      have hc' := hc _ (not_exists.mp hu)
      simp only [hd] at hs
      obtain ⟨t, ht, ht'⟩ := ih (d := H.betaStep σ d) (by simpa using hd) (by omega) hm
      refine ⟨t + 1, by rw [pow_succ', Equiv.Perm.mul_apply, ← ht, betaStep_opposite_betaStep],
        fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ht' j hj
      · rwa [← ht]

variable [Fintype Point] [DecidableEq Region]

/-- **A domain bounded by one `β`-curve is not made of squares only.** Let `D` cover the quadrant
`c` and not the one across the `β`-curve, and let its other quadrants at the points of the generator
`x` and its other corners be as in `exists_opposite_eq_betaStep_pow`. The grid of squares explored
from `c` can only be left across the `β`-curve of `c`, after a half turn, which is impossible in a
grid of squares. But the steps along the `α`-curve return to `c` from outside the domain. -/
private theorem exists_not_isSquareAt (hσ : H.IsCrossingSign σ) (hD0 : 0 ≤ D)
    (hc₁ : 1 ≤ D (H.regionAt c)) (hc₀ : D (H.regionAt c.crossBeta) = 0)
    (hx : ∀ d : Corner Point, (∃ i, H.point x i = d.point) → (d.IsPositive ↔ c.IsPositive) →
      1 ≤ D (H.regionAt d) → d = c)
    (hx' : ∀ d : Corner Point, (∃ i, H.point x i = d.point) → (d.IsPositive ↔ c.IsPositive) →
      D (H.regionAt d) < D (H.regionAt d.crossBeta) → d.opposite = c)
    (hc : ∀ p, (∀ i, H.point x i ≠ p) →
      0 ≤ (if c.IsPositive then 1 else -1) * H.alphaArcBoundary (H.alphaBoundary D) p) :
    ∃ d, 1 ≤ D (H.regionAt d) ∧ ¬H.IsSquareAt σ d := by
  classical
  by_contra! hsq
  -- The first column has nonzero multiplicity before the row `M`, and `M` steps are enough to reach
  -- all the quadrants which can be reached along it without leaving the domain before.
  obtain ⟨M, hM₀, hM₁, hM⟩ : ∃ M, 0 < M ∧ (∀ j < M, 1 ≤ D (H.regionAt (H.gridCorner σ c 0 j))) ∧
      ∀ m, (∀ j < m, 1 ≤ D (H.regionAt (H.gridCorner σ c 0 j))) →
        ∃ m' ≤ M, H.gridCorner σ c 0 m' = H.gridCorner σ c 0 m := by
    by_cases hM : ∃ m, D (H.regionAt (H.gridCorner σ c 0 m)) = 0
    · refine ⟨Nat.find hM, (Nat.find_pos hM).mpr (by rw [gridCorner_zero_zero]; omega),
        fun j hj => (hD0 _).lt_of_ne' (Nat.find_min hM hj), fun m hm => ⟨m, ?_, rfl⟩⟩
      by_contra! h
      have := hm _ h
      rw [Nat.find_spec hM] at this
      omega
    · push Not at hM
      refine ⟨orderOf (H.betaStep σ), orderOf_pos _, fun j _ => (hD0 _).lt_of_ne' (hM j),
        fun m _ => ⟨m % orderOf (H.betaStep σ), (Nat.mod_lt _ (orderOf_pos _)).le, ?_⟩⟩
      rw [gridCorner_zero_left, gridCorner_zero_left, pow_mod_orderOf]
  -- Let `N` be the first column in which one of these rows leaves the domain. It exists since the
  -- quadrant before `c` along the `α`-curve is outside the domain.
  have hN : ∃ i, ∃ j < M, D (H.regionAt (H.gridCorner σ c i j)) = 0 := by
    refine ⟨orderOf H.alphaStep - 1, 0, hM₀, ?_⟩
    rw [← regionAt_crossBeta_gridCorner_succ, Nat.sub_add_cancel (orderOf_pos _),
      gridCorner_zero_right, pow_orderOf_eq_one, Equiv.Perm.one_apply, hc₀]
  have hN₁ (i : ℕ) (hi : i < Nat.find hN) (j : ℕ) (hj : j < M) :
      1 ≤ D (H.regionAt (H.gridCorner σ c i j)) :=
    (hD0 _).lt_of_ne' fun h => Nat.find_min hN hi ⟨j, hj, h⟩
  have hgrid : H.IsSquareGrid σ c (Nat.find hN) M :=
    isSquareGrid_iff.mpr fun i hi j hj => hsq _ (hN₁ i hi j hj)
  obtain ⟨j, hj, hj₀⟩ := Nat.find_spec hN
  obtain ⟨N, hN'⟩ : ∃ N, Nat.find hN = N + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := hM₁ j hj
    rw [h] at hj₀
    omega
  -- It leaves the domain across the `β`-curve of `c`, at a point of the first column.
  obtain ⟨m, hm, hm₁⟩ := exists_opposite_eq_betaStep_pow hσ hD0 hx hx' hc
    (d := H.gridCorner σ c (Nat.find hN) j) (H.isPositive_gridCorner σ c _ _) (by
      have := hN₁ N (by omega) j hj
      rw [hj₀, hN', regionAt_crossBeta_gridCorner_succ]
      omega)
  simp only [← gridCorner_zero_left] at hm hm₁
  obtain ⟨m', hm', e⟩ := hM m hm₁
  exact hgrid.gridCorner_ne_opposite hσ (Nat.zero_le _) hm' le_rfl hj.le (e.trans hm.symm)

omit [Fintype Point] [DecidableEq Region] in
/-- Four times the point measure of a domain is an integer of the parity of the corner there. -/
private theorem exists_four_mul_pointMeasure_eq (D : Region → ℤ) (p : Point) :
    ∃ m : ℤ, 4 * H.pointMeasure D p =
      ((H.alphaArcBoundary (H.alphaBoundary D) p + 2 * m : ℤ) : ℚ) := by
  have h₁ := H.pointMeasure_eq_sum_regionAt D ⟨p, true, true⟩
  have h₂ := H.alphaArcBoundary_alphaBoundary_eq_corner D ⟨p, true, true⟩
  rw [ite_eq_left ((isPositive_iff _).mpr rfl)] at h₂
  refine ⟨D (H.regionAt ⟨p, true, true⟩) + D (H.regionAt (opposite ⟨p, true, true⟩)), ?_⟩
  rw [h₁, h₂, mul_div_cancel₀ _ four_ne_zero]
  push_cast
  ring

variable [Fintype Region] {χ : Region → ℤ}

/-- A domain of index at most one and nonnegative Euler measure which moves only the point on the
curve `a` vanishes at the other points, and one of its two corners is convex. -/
private theorem pointMeasure_of_maslovIndex_le (hD : H.IsDomainBetween x y D) (hD0 : 0 ≤ D)
    (he : 0 ≤ H.eulerMeasure χ D) (hμ : H.maslovIndex χ x y D ≤ 1) {a : Fin n}
    (ha : H.point x a ≠ H.point y a) (hxy : ∀ i, i ≠ a → H.point x i = H.point y i) :
    (∀ i, i ≠ a → H.pointMeasure D (H.point x i) = 0) ∧
      (H.pointMeasure D (H.point x a) = 4⁻¹ ∨ H.pointMeasure D (H.point y a) = 4⁻¹) := by
  classical
  have hsum (g : H.Generator) : H.generatorPointMeasure g D = H.pointMeasure D (H.point g a) +
      ∑ i ∈ univ.erase a, H.pointMeasure D (H.point g i) := by
    rw [generatorPointMeasure_apply]
    exact (add_sum_erase _ _ (mem_univ a)).symm
  have hrest : ∑ i ∈ univ.erase a, H.pointMeasure D (H.point y i) =
      ∑ i ∈ univ.erase a, H.pointMeasure D (H.point x i) :=
    sum_congr rfl fun i hi => by rw [hxy i (ne_of_mem_erase hi)]
  rw [maslovIndex_apply, hsum x, hsum y, hrest] at hμ
  have hxa := hD.inv_four_le_pointMeasure_point_left hD0 ha
  have hya := hD.inv_four_le_pointMeasure_point_right hD0 ha
  have hzero (i : Fin n) (hi : i ≠ a) : H.pointMeasure D (H.point x i) = 0 := by
    -- The four quadrants there have even total multiplicity, which is less than two.
    have hle : H.pointMeasure D (H.point x i) ≤
        ∑ i ∈ univ.erase a, H.pointMeasure D (H.point x i) :=
      single_le_sum (fun i _ => H.pointMeasure_nonneg hD0 _) (mem_erase.mpr ⟨hi, mem_univ i⟩)
    have h₀ := H.pointMeasure_nonneg hD0 (H.point x i)
    obtain ⟨m, hm⟩ := H.exists_four_mul_pointMeasure_eq D (H.point x i)
    have hc : H.alphaArcBoundary (H.alphaBoundary D) (H.point x i) = 0 := by
      rw [(isDomainBetween_iff.mp hD).1, Pi.sub_apply, H.generatorChain_point, hxy i hi,
        H.generatorChain_point, sub_self]
    rw [hc, zero_add] at hm
    have h₁ : ((2 * m : ℤ) : ℚ) < 2 := by linarith
    have h₂ : (0 : ℚ) ≤ ((2 * m : ℤ) : ℚ) := by linarith
    norm_cast at h₁ h₂
    obtain rfl : m = 0 := by omega
    simpa using hm
  refine ⟨hzero, ?_⟩
  rw [sum_eq_zero fun i hi => hzero i (ne_of_mem_erase hi)] at hμ
  obtain ⟨m, hm⟩ := H.exists_four_mul_pointMeasure_eq D (H.point x a)
  obtain ⟨m', hm'⟩ := H.exists_four_mul_pointMeasure_eq D (H.point y a)
  rw [hD.alphaArcBoundary_alphaBoundary_point_left ha] at hm
  rw [hD.alphaArcBoundary_alphaBoundary_point_right ha] at hm'
  have h₁ : ((-1 + 2 * m + (1 + 2 * m') : ℤ) : ℚ) ≤ 4 := by
    rw [Int.cast_add, ← hm, ← hm']
    linarith
  have h₂ : (1 : ℚ) ≤ ((-1 + 2 * m : ℤ) : ℚ) := by linarith
  have h₃ : (1 : ℚ) ≤ ((1 + 2 * m' : ℤ) : ℚ) := by linarith
  norm_cast at h₁ h₂ h₃
  obtain rfl | rfl : m = 1 ∨ m' = 0 := by omega
  · left
    rw [show (-1 + 2 * 1 : ℤ) = 1 from rfl, Int.cast_one] at hm
    linarith
  · right
    rw [mul_zero, add_zero, Int.cast_one] at hm'
    linarith

omit [Fintype Region] in
/-- Let `D` cover the quadrant `c` at a point of the generator `x`, with point measure `1 / 4` there
and zero at the other points of `x`, and let `D` have no corner of the sign of `c` elsewhere. Then
`D` is not made of squares only. -/
private theorem exists_not_isSquareAt_of_pointMeasure_eq (hσ : H.IsCrossingSign σ) (hD0 : 0 ≤ D)
    {a : Fin n} (hca : c.point = H.point x a) (hc₁ : 1 ≤ D (H.regionAt c))
    (hpm : H.pointMeasure D (H.point x a) = 4⁻¹)
    (hzero : ∀ i, i ≠ a → H.pointMeasure D (H.point x i) = 0)
    (hc : ∀ p, (∀ i, H.point x i ≠ p) →
      0 ≤ (if c.IsPositive then 1 else -1) * H.alphaArcBoundary (H.alphaBoundary D) p) :
    ∃ d, 1 ≤ D (H.regionAt d) ∧ ¬H.IsSquareAt σ d := by
  -- All the multiplicity at the points of `x` is at the quadrant `c`.
  have hx {d : Corner Point} (hd : ∃ i, H.point x i = d.point) (hd₁ : 1 ≤ D (H.regionAt d)) :
      d = c := by
    obtain ⟨i, hi⟩ := hd
    by_cases hia : i = a
    · subst hia
      exact H.eq_of_pointMeasure_eq hD0 (by rwa [hca]) (hi.symm.trans hca.symm) hc₁ hd₁
    · have := (H.pointMeasure_eq_zero_iff_regionAt hD0 _).mp (hzero i hia) d hi.symm
      omega
  refine exists_not_isSquareAt (x := x) hσ hD0 hc₁ (le_antisymm ?_ (hD0 _))
    (fun d hd _ hd₁ => hx hd hd₁) (fun d hd hdc hlt => ?_) hc
  · by_contra h
    exact crossBeta_ne c (hx ⟨a, by rw [point_crossBeta, hca]⟩ (by omega))
  · have h₀ : 0 ≤ D (H.regionAt d) := hD0 _
    have := hx (d := d.crossBeta) (by simpa using hd) (by omega)
    simp [← this] at hdc

/-- **A counted domain moving one point contains a bigon**: in a nice diagram in which the regions
without basepoints have connected boundary, a domain counted by the hat differential between two
generators which differ on one `α`-curve covers a region with two corners. -/
theorem IsNice.exists_cornerCount_eq_two [DecidableEq Point] (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hD : D ∈ H.hatDomains χ x y)
    (hm : hammingDist (H.point x) (H.point y) = 1) : ∃ r, H.cornerCount r = 2 ∧ 1 ≤ D r := by
  classical
  obtain ⟨hDd, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨a, ha, hxy⟩ := hammingDist_eq_one_iff_existsUnique.mp hm
  replace hxy (i : Fin n) (hi : i ≠ a) : H.point x i = H.point y i := not_not.mp (mt (hxy i) hi)
  obtain ⟨hzero, hcorner⟩ := pointMeasure_of_maslovIndex_le hDd hD0 (hN.eulerMeasure_nonneg hD0 hz)
    hμ.le ha hxy
  -- It is enough to find a region of the domain which is not a square.
  suffices ∃ d, 1 ≤ D (H.regionAt d) ∧ ¬H.IsSquareAt σ d by
    obtain ⟨d, hd, hd'⟩ := this
    refine ⟨_, not_not.mp fun h2 => hd' (hN.isSquareAt hσ (fun z e => ?_) h2), hd⟩
    rw [← e, hz] at hd
    omega
  have hcoef (p : Point) : H.alphaArcBoundary (H.alphaBoundary D) p =
      H.generatorChain y p - H.generatorChain x p := by
    rw [(isDomainBetween_iff.mp hDd).1, Pi.sub_apply]
  have hchain (g : H.Generator) (p : Point) (hp : ∀ i, H.point g i ≠ p) :
      H.generatorChain g p = 0 := by
    rw [H.generatorChain_apply, ite_eq_right (hp _)]
  rcases hcorner with hpm | hpm
  · obtain ⟨c, hc, hpos, hc₁⟩ := hDd.exists_isPositive_one_le hD0 ha
    refine exists_not_isSquareAt_of_pointMeasure_eq hσ.isCrossingSign hD0 hc hc₁ hpm hzero
      fun p hp => ?_
    rw [ite_eq_left hpos, hcoef, hchain x p hp]
    rcases H.generatorChain_eq_zero_or_eq_one y p with h | h <;> omega
  · obtain ⟨c, hc, hpos, hc₁⟩ := hDd.exists_not_isPositive_one_le hD0 ha
    refine exists_not_isSquareAt_of_pointMeasure_eq hσ.isCrossingSign hD0 hc hc₁ hpm
      (fun i hi => hxy i hi ▸ hzero i hi) fun p hp => ?_
    rw [ite_eq_right hpos, hcoef, hchain y p hp]
    rcases H.generatorChain_eq_zero_or_eq_one x p with h | h <;> omega

/-- A nonnegative domain from `x` to itself of Euler measure zero avoiding the basepoints, which has
point measure `1 / 2` at one point of `x` and vanishes at the others, is not bounded by the
`β`-curve through this point. -/
private theorem IsNice.regionAt_le_of_isDomainBetween_self (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) (hDd : H.IsDomainBetween x x D)
    (hz : ∀ z, D (H.basepoint z) = 0) (hD0 : 0 ≤ D) (he : H.eulerMeasure χ D = 0)
    (hpm : H.pointMeasure D c.point = 1 / 2)
    (hzero : ∀ i, H.point x i ≠ c.point → H.pointMeasure D (H.point x i) = 0) :
    D (H.regionAt c) ≤ D (H.regionAt c.crossBeta) := by
  by_contra! hlt
  have hcoef (p : Point) : H.alphaArcBoundary (H.alphaBoundary D) p = 0 := by
    rw [(isDomainBetween_iff.mp hDd).1, Pi.sub_apply, sub_self]
  -- Of the four quadrants at the point, the domain covers `c` and the one across the `α`-curve.
  have h₁ := H.pointMeasure_eq_sum_regionAt D c
  rw [hpm, eq_div_iff (by norm_num)] at h₁
  norm_num at h₁
  norm_cast at h₁
  have h₂ := H.alphaArcBoundary_alphaBoundary_eq_corner D c
  rw [hcoef, zero_eq_mul, or_iff_right (by split_ifs <;> decide)] at h₂
  have h₃ : 0 ≤ D (H.regionAt c.crossBeta) := hD0 _
  have h₄ : 0 ≤ D (H.regionAt c.opposite) := hD0 _
  have hx {d : Corner Point} (hd : ∃ i, H.point x i = d.point) (hdc : d.IsPositive ↔ c.IsPositive) :
      d = c ∨ d.opposite = c ∨ ∀ e : Corner Point, e.point = d.point → D (H.regionAt e) = 0 := by
    obtain ⟨i, hi⟩ := hd
    by_cases hp : d.point = c.point
    · rcases eq_or_eq_opposite_of_point_eq hp hdc with h | h
      · exact .inl h
      · exact .inr (.inl (by rw [h, opposite_opposite]))
    · refine .inr (.inr ?_)
      rw [← hi]
      exact (H.pointMeasure_eq_zero_iff_regionAt hD0 _).mp (hzero i (hi ▸ hp))
  obtain ⟨d, hd, hd'⟩ := exists_not_isSquareAt (x := x) (c := c) hσ.isCrossingSign hD0 (by omega)
    (by omega) (fun d hd hdc hd₁ => by
      rcases hx hd hdc with h | h | h
      · exact h
      · rw [← opposite_opposite d, h] at hd₁
        omega
      · have := h d rfl
        omega) (fun d hd hdc hd₁ => by
      rcases hx hd hdc with rfl | h | h
      · omega
      · exact h
      · have := h d rfl
        have := h _ (point_crossBeta d)
        omega) fun p _ => by rw [hcoef, mul_zero]
  refine hd' (hN.isSquareAt hσ (fun z e => ?_) fun h2 => ?_)
  · rw [← e, hz] at hd
    omega
  · have := (hN.eulerMeasure_eq_zero_iff hD0 hz).mp he _ h2
    omega

/-- A domain counted from `x` to itself in a nice diagram has Euler measure zero, and all its point
measure along `x` is at one point, where it is `1 / 2`. -/
private theorem IsNice.exists_pointMeasure_eq_of_mem_hatDomains_self (hN : H.IsNice χ)
    (hD : D ∈ H.hatDomains χ x x) : H.eulerMeasure χ D = 0 ∧
      ∃ i, H.pointMeasure D (H.point x i) = 1 / 2 ∧
        ∀ i', i' ≠ i → H.pointMeasure D (H.point x i') = 0 := by
  classical
  obtain ⟨hDd, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have he := hN.eulerMeasure_nonneg hD0 hz
  have h₀ (i : Fin n) := H.pointMeasure_nonneg hD0 (H.point x i)
  rw [maslovIndex_apply] at hμ
  by_cases h0 : ∀ i, H.pointMeasure D (H.point x i) = 0
  · -- A domain vanishing at the points of `x` is zero.
    have hx : H.generatorPointMeasure x D = 0 := by
      rw [generatorPointMeasure_apply, sum_eq_zero fun i _ => h0 i]
    have he₀ : H.eulerMeasure χ D = 0 := by
      cases isEmpty_or_nonempty Point
      · exact (hN.eulerMeasure_eq_zero_iff hD0 hz).mpr fun r hr => by
          simp [cornerCount_eq_card] at hr
      · rw [hDd.eq_zero_of_generatorPointMeasure_eq_zero hD0 hx, map_zero]
    norm_num [hx, he₀] at hμ
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  -- The point measures along `x` are multiples of `1 / 2`, since `D` has no corners.
  have hpm : 1 / 2 ≤ H.pointMeasure D (H.point x i) := by
    obtain ⟨m, hm⟩ := H.exists_four_mul_pointMeasure_eq D (H.point x i)
    rw [(isDomainBetween_iff.mp hDd).1, Pi.sub_apply, sub_self, zero_add] at hm
    have h₁ : (0 : ℚ) < ((2 * m : ℤ) : ℚ) := by
      rw [← hm]
      exact mul_pos four_pos ((h₀ i).lt_of_ne' hi)
    have h₂ : (2 : ℚ) ≤ ((2 * m : ℤ) : ℚ) := by
      norm_cast at h₁ ⊢
      omega
    linarith
  have hsum := add_sum_erase univ (fun i => H.pointMeasure D (H.point x i)) (mem_univ i)
  rw [← generatorPointMeasure_apply] at hsum
  have hrest (i' : Fin n) (hi' : i' ≠ i) : H.pointMeasure D (H.point x i') ≤
      ∑ i ∈ univ.erase i, H.pointMeasure D (H.point x i) :=
    single_le_sum (fun i _ => h₀ i) (mem_erase.mpr ⟨hi', mem_univ i'⟩)
  have hrest₀ : 0 ≤ ∑ i ∈ univ.erase i, H.pointMeasure D (H.point x i) :=
    sum_nonneg fun i _ => h₀ i
  exact ⟨by linarith, i, by linarith, fun i' hi' =>
    le_antisymm (by linarith [hrest i' hi']) (h₀ i')⟩

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- If the four quadrants at a point have the same multiplicity, then the point measure there is not
`1 / 2`. The equalities are given by comparing the quadrants across the two curves. -/
private theorem pointMeasure_ne_half {p : Point}
    (hα : ∀ c : Corner Point, c.point = p →
      D (H.swap.regionAt c) ≤ D (H.swap.regionAt c.crossBeta))
    (hβ : ∀ c : Corner Point, c.point = p → D (H.regionAt c) ≤ D (H.regionAt c.crossBeta)) :
    H.pointMeasure D p ≠ 1 / 2 := fun hpm => by
  have hcross (a l : Bool) : (Corner.mk p a l).crossBeta = ⟨p, !a, l⟩ := by ext <;> simp
  have a₁ := hα ⟨p, true, true⟩ rfl
  have a₂ := hα ⟨p, false, true⟩ rfl
  have a₃ := hα ⟨p, true, false⟩ rfl
  have a₄ := hα ⟨p, false, false⟩ rfl
  have b₁ := hβ ⟨p, true, true⟩ rfl
  have b₂ := hβ ⟨p, false, true⟩ rfl
  have b₃ := hβ ⟨p, true, false⟩ rfl
  have b₄ := hβ ⟨p, false, false⟩ rfl
  simp only [hcross, Bool.not_true, Bool.not_false, regionAt_mk_true_true, regionAt_mk_true_false,
    regionAt_mk_false_true, regionAt_mk_false_false, swap_alphaLeft, swap_alphaRight,
    swap_alphaNext] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  rw [pointMeasure_apply, div_eq_div_iff (by norm_num) (by norm_num)] at hpm
  norm_cast at hpm
  rcases isCrossingCompatible_iff.mp (H.crossingCompatible p) with
    ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
  · rw [h₁, h₂, h₃, h₄] at hpm
    simp only [h₁, h₂, h₃, h₄] at b₁ b₂ b₃ b₄
    omega

/-- **No domain is counted from a generator to itself** in a nice diagram in which the regions
without basepoints have connected boundary. No admissibility is assumed. -/
theorem IsNice.hatDomains_self (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (x : H.Generator) : H.hatDomains χ x x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hDd, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨he, i, hpm, hzero⟩ := hN.exists_pointMeasure_eq_of_mem_hatDomains_self hD
  -- None of the two curves through this point of `x` bounds the domain. For the `α`-curve this is
  -- the statement for the `β`-curve in the diagram with the two families of curves exchanged.
  refine pointMeasure_ne_half (fun c hc => ?_) (fun c hc => ?_) hpm
  · refine (H.isNice_swap.mpr hN).regionAt_le_of_isDomainBetween_self hσ.swap
      (x := H.swapGeneratorEquiv x) (H.isDomainBetween_swap.mpr hDd) (by simpa using hz) hD0
      (by rwa [eulerMeasure_swap]) (by rwa [pointMeasure_swap, hc]) fun j hj => ?_
    have hp : H.swap.point (H.swapGeneratorEquiv x) j = H.point x (x.1.symm j) := by
      simp only [HeegaardIntersectionSystem.point_apply, coe_swapGeneratorEquiv_snd_apply]
    rw [hp, hc] at hj
    rw [pointMeasure_swap, hp]
    exact hzero _ fun h => hj (by rw [h])
  · exact hN.regionAt_le_of_isDomainBetween_self hσ hDd hz hD0 he (hc ▸ hpm)
      fun i' hi' => hzero i' fun h => hi' (by rw [h, hc])

end HeegaardRegionSystem

end TauCeti
