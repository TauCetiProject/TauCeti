/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Corner

/-!
# Convex corners of a nonnegative domain

A nonnegative domain `D` of a Heegaard diagram *has convex corners*
(`TauCeti.HeegaardRegionSystem.HasConvexCorners`) when at every point where the boundary of its
`α`-part has a corner, a single quadrant has multiplicity one and the three others zero. This is the
case for the nonnegative domains in the equality case of the index estimate
(`TauCeti.HeegaardRegionSystem.IsDomainBetween.hasConvexCorners`), so for the domains counted by the
hat differential of a nice diagram whose regions without basepoints have connected boundary
(`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`).

**The sides at a corner.** From a positive convex corner `c` of `D` the `α`-steps follow the
boundary of `D`: across the `α`-curve the multiplicity of `D` drops by one, up to the next corner of
`D`, where the boundary of the `α`-part has coefficient `1`. The same holds for the `β`-steps
(`TauCeti.HeegaardRegionSystem.HasConvexCorners.exists_sides`). The rectangles and the bigons
counted in a nice diagram are swept out from these two sides
(`TauCeti.LowDimTopology.Heegaard.Rectangle`, `TauCeti.LowDimTopology.Heegaard.EmptyBigon`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.HasConvexCorners`: the nonnegative domains with convex corners.

## Main results

* `TauCeti.HeegaardRegionSystem.IsDomainBetween.hasConvexCorners`: a nonnegative domain in the
  equality case of the index estimate has convex corners.
* `TauCeti.HeegaardRegionSystem.HasConvexCorners.exists_sides`: the two sides at a convex corner.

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

open Corner

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {σ : Point → Bool} {c : Corner Point}
  {D : Region → ℤ}

variable (H D) in
/-- `D` is nonnegative, and the points where the boundary of its `α`-part has a corner are convex
corners of `D`: a single quadrant there has multiplicity one, and the three others zero. -/
structure HasConvexCorners : Prop where
  /-- The domain is nonnegative. -/
  nonneg : 0 ≤ D
  /-- The corners of the domain have the least possible point measure. -/
  pointMeasure_eq_inv_four (p : Point) (hp : H.alphaArcBoundary (H.alphaBoundary D) p ≠ 0) :
    H.pointMeasure D p = 4⁻¹

/-- A nonnegative domain in the equality case of the index estimate has convex corners. -/
theorem IsDomainBetween.hasConvexCorners [Fintype Point] [DecidableEq Point] [DecidableEq Region]
    [Fintype Region] {χ : Region → ℤ} {x y : H.Generator} (hD : H.IsDomainBetween x y D)
    (hD0 : 0 ≤ D) (hle : H.maslovIndex χ x y D ≤
      H.eulerMeasure χ D + hammingDist (H.point x) (H.point y) / 2) : HasConvexCorners H D := by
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

namespace HasConvexCorners

/-- A domain with convex corners has nonnegative multiplicity on every quadrant. -/
theorem nonneg_regionAt (hD : HasConvexCorners H D) (d : Corner Point) :
    0 ≤ D (H.regionAt d) :=
  hD.nonneg _

/-- At a corner of `D` the multiplicities of the four quadrants sum to one. -/
theorem sum_regionAt_eq_one (hD : HasConvexCorners H D) {d : Corner Point}
    (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0) :
    D (H.regionAt d) + D (H.regionAt d.crossAlpha) +
      (D (H.regionAt d.crossBeta) + D (H.regionAt d.opposite)) = 1 :=
  H.sum_regionAt_eq_one_of_pointMeasure_eq_inv_four (hD.pointMeasure_eq_inv_four _ h)

/-- Two different quadrants of nonzero multiplicity at a point exclude a corner there. -/
theorem alphaArcBoundary_alphaBoundary_eq_zero (hD : HasConvexCorners H D) {d e : Corner Point}
    (hde : e.point = d.point) (hne : e ≠ d) (hd : 1 ≤ D (H.regionAt d))
    (he : 1 ≤ D (H.regionAt e)) : H.alphaArcBoundary (H.alphaBoundary D) d.point = 0 := by
  by_contra h
  exact hne (H.eq_of_pointMeasure_eq_inv_four hD.nonneg (hD.pointMeasure_eq_inv_four _ h) hde hd he)

/-- At a corner, a quadrant of nonzero multiplicity has multiplicity one and the three others
multiplicity zero. -/
private theorem regionAt_eq_one_and_eq_zero (hD : HasConvexCorners H D) {d : Corner Point}
    (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0) (h₁ : 1 ≤ D (H.regionAt d)) :
    D (H.regionAt d) = 1 ∧ D (H.regionAt d.crossAlpha) = 0 ∧ D (H.regionAt d.crossBeta) = 0 := by
  have := hD.sum_regionAt_eq_one h
  have := hD.nonneg_regionAt d.crossAlpha
  have := hD.nonneg_regionAt d.crossBeta
  have := hD.nonneg_regionAt d.opposite
  omega

/-- At a corner, a quadrant of nonzero multiplicity has multiplicity one. -/
theorem regionAt_eq_one (hD : HasConvexCorners H D) {d : Corner Point}
    (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0) (h₁ : 1 ≤ D (H.regionAt d)) :
    D (H.regionAt d) = 1 :=
  (hD.regionAt_eq_one_and_eq_zero h h₁).1

/-- At a corner, the quadrant across the `α`-curve from a quadrant of nonzero multiplicity has
multiplicity zero. -/
theorem regionAt_crossAlpha_eq_zero (hD : HasConvexCorners H D) {d : Corner Point}
    (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0) (h₁ : 1 ≤ D (H.regionAt d)) :
    D (H.regionAt d.crossAlpha) = 0 :=
  (hD.regionAt_eq_one_and_eq_zero h h₁).2.1

/-- At a corner, the quadrant across the `β`-curve from a quadrant of nonzero multiplicity has
multiplicity zero. -/
theorem regionAt_crossBeta_eq_zero (hD : HasConvexCorners H D) {d : Corner Point}
    (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0) (h₁ : 1 ≤ D (H.regionAt d)) :
    D (H.regionAt d.crossBeta) = 0 :=
  (hD.regionAt_eq_one_and_eq_zero h h₁).2.2

/-- At a corner where a positive quadrant has nonzero multiplicity, the boundary of the `α`-part
has coefficient `-1`. -/
theorem alphaArcBoundary_alphaBoundary_eq_neg_one (hD : HasConvexCorners H D) {d : Corner Point}
    (hd : d.IsPositive) (h : H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0)
    (h₁ : 1 ≤ D (H.regionAt d)) : H.alphaArcBoundary (H.alphaBoundary D) d.point = -1 := by
  have := hD.sum_regionAt_eq_one h
  have := hD.regionAt_eq_one_and_eq_zero h h₁
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner D d, ite_eq_left hd]
  omega

/-- **A side at a convex corner.** Let `T` be a step along one of the curves and `t` the crossing
of that curve. From a convex corner of `D` the steps follow the boundary of `D`, across which its
multiplicity drops by one, up to the next corner, which has coefficient `1`. -/
private theorem exists_side [Finite Point] (hD : HasConvexCorners H D)
    (T : Equiv.Perm (Corner Point)) (t : Corner Point → Corner Point)
    (hT : ∀ d, (T d).IsPositive ↔ d.IsPositive)
    (hstep : ∀ d : Corner Point, d.IsPositive →
      D (H.regionAt (T d)) - D (H.regionAt (t (T d))) = D (H.regionAt d) - D (H.regionAt (t d)) -
        H.alphaArcBoundary (H.alphaBoundary D) (T d).point)
    (ht : ∀ d : Corner Point, 1 ≤ D (H.regionAt d) →
      H.alphaArcBoundary (H.alphaBoundary D) d.point ≠ 0 → D (H.regionAt (t d)) = 0)
    (hc : c.IsPositive) (hc₁ : 1 ≤ D (H.regionAt c))
    (hc₀ : H.alphaArcBoundary (H.alphaBoundary D) c.point ≠ 0) :
    ∃ m, 0 < m ∧ H.alphaArcBoundary (H.alphaBoundary D) ((T ^ m) c).point = 1 ∧
      ∀ i < m, D (H.regionAt ((T ^ i) c)) - D (H.regionAt (t ((T ^ i) c))) = 1 ∧
        1 ≤ D (H.regionAt ((T ^ i) c)) ∧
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
    | zero => simpa [ht c hc₁ hc₀] using hD.regionAt_eq_one hc₀ hc₁
    | succ i ih =>
      have h := hlt _ hi i.succ_pos
      rw [pow_succ', Equiv.Perm.mul_apply] at h ⊢
      rw [hstep _ (hpos i), ih (by omega), h, sub_zero]
  refine ⟨Nat.find hex, hm, ?_, fun i hi => ⟨hdrop i hi, ?_, hlt i hi⟩⟩
  · obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_lt hm
    rw [zero_add] at hm'
    have h := hstep _ (hpos m)
    rw [hdrop m (by omega), ← Equiv.Perm.mul_apply, ← pow_succ', ← hm'] at h
    have h₀ := hD.nonneg_regionAt (t ((T ^ Nat.find hex) c))
    rcases lt_or_ge 0 (D (H.regionAt ((T ^ Nat.find hex) c))) with h₁ | h₁
    · -- A positive quadrant would make the drop two.
      have h₂ := hD.regionAt_eq_one hm₀ h₁
      have := ht _ h₁ hm₀
      omega
    · have h₂ := H.abs_alphaArcBoundary_alphaBoundary_le_four_mul_pointMeasure hD.nonneg
        ((T ^ Nat.find hex) c).point
      rw [hD.pointMeasure_eq_inv_four _ hm₀, mul_inv_cancel₀ (by norm_num)] at h₂
      have h₂ := (abs_le.mp h₂).2
      norm_cast at h₂
      omega
  · have := hdrop i hi
    have := hD.nonneg_regionAt (t ((T ^ i) c))
    omega

/-- **The two sides at a convex corner.** From a positive convex corner `c` of `D` the `α`-steps
follow the boundary of `D` up to the next corner of `D`, after `N` steps, and so do the `β`-steps,
after `M` steps. Along each side the multiplicity of `D` drops by one across the curve, so it is
nonzero, `D` has no corner before the end of the side, and the boundary of the `α`-part has
coefficient `1` at the end. -/
theorem exists_sides [Finite Point] (hD : HasConvexCorners H D) (hσ : H.IsCrossingSign σ)
    (hc : c.IsPositive) (hc₁ : 1 ≤ D (H.regionAt c))
    (hc₀ : H.alphaArcBoundary (H.alphaBoundary D) c.point ≠ 0) :
    ∃ N M, 0 < N ∧ 0 < M ∧
      H.alphaArcBoundary (H.alphaBoundary D) ((H.alphaStep ^ N) c).point = 1 ∧
      H.alphaArcBoundary (H.alphaBoundary D) ((H.betaStep σ ^ M) c).point = 1 ∧
      (∀ i < N, D (H.regionAt ((H.alphaStep ^ i) c)) -
          D (H.regionAt ((H.alphaStep ^ i) c).crossAlpha) = 1 ∧
        1 ≤ D (H.regionAt ((H.alphaStep ^ i) c)) ∧
        (0 < i → H.alphaArcBoundary (H.alphaBoundary D) ((H.alphaStep ^ i) c).point = 0)) ∧
      ∀ j < M, D (H.regionAt ((H.betaStep σ ^ j) c)) -
          D (H.regionAt ((H.betaStep σ ^ j) c).crossBeta) = 1 ∧
        1 ≤ D (H.regionAt ((H.betaStep σ ^ j) c)) ∧
        (0 < j → H.alphaArcBoundary (H.alphaBoundary D) ((H.betaStep σ ^ j) c).point = 0) := by
  obtain ⟨N, hN, hN₁, hN₂⟩ := hD.exists_side H.alphaStep crossAlpha H.isPositive_alphaStep
    (fun d hd => by simpa [hd] using H.sub_crossAlpha_alphaStep D d)
    (fun _ h₁ h => hD.regionAt_crossAlpha_eq_zero h h₁) hc hc₁ hc₀
  obtain ⟨M, hM, hM₁, hM₂⟩ := hD.exists_side (H.betaStep σ) crossBeta (H.isPositive_betaStep σ)
    (fun d hd => by simpa [hd] using hσ.sub_crossBeta_betaStep D d)
    (fun _ h₁ h => hD.regionAt_crossBeta_eq_zero h h₁) hc hc₁ hc₀
  exact ⟨N, M, hN, hM, hN₁, hM₁, hN₂, hM₂⟩

end HasConvexCorners

end HeegaardRegionSystem

end TauCeti
