/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.SineWeights
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Determinantal
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Corner
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Mixing
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Edge.Ergodic

/-!
# An ergodic Gibbs measure of every slope

For every `(s, t)` in the closed slope triangle there is an ergodic translation-invariant lozenge
Gibbs measure of slope `(s, t)` (`TauCeti.exists_ergodicGibbs_of_slope`). Together with
`TauCeti.lozengeSlope_mem_slopeTriangle` this says that the slopes of the ergodic invariant lozenge
Gibbs measures are exactly the points of the closed slope triangle
(`TauCeti.image_lozengeSlope_setOf_ergodicVAdd`).

* At a corner, the point mass at the frozen tiling by one type of lozenge has the given slope.
* On an open edge, `TauCeti.two_ergodicGibbs_of_slopeEdge` gives two such measures.
* For an interior slope, the determinantal measure of the sine weights
  `(sin πs, sin πt, sin π(1 − s − t))` has slope `(s, t)`
  (`TauCeti.lozengeSlope_lozengeLiquidMeasure_lozengeSineWeights`), because `πs` and `πt` are the
  angles opposite the first two sides of the triangle with these sides. It is ergodic because it is
  mixing (`TauCeti.ergodicVAdd_lozengeLiquidMeasure`).

## References

* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Theorem 2.1 (existence).
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Corollary 6.3.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **The slope of the determinantal measure of the sine weights** of an interior slope `(s, t)` is
`(s, t)`. -/
theorem lozengeSlope_lozengeLiquidMeasure_lozengeSineWeights {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t < 1) :
    lozengeSlope (lozengeLiquidMeasure (lozengeSineWeights s t)
      (isLiquidWeights_lozengeSineWeights hs ht hst)) = (s, t) := by
  rw [lozengeSlope_lozengeLiquidMeasure,
    lozengeTriangleAngle_lozengeSineWeights_zero hs.le ht hst,
    lozengeTriangleAngle_lozengeSineWeights_one hs ht.le hst,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- **An ergodic Gibbs measure of every slope.** For every `(s, t)` in the closed slope triangle
there is an ergodic invariant lozenge Gibbs measure of slope `(s, t)`. -/
theorem exists_ergodicGibbs_of_slope (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    ∃ μ ∈ lozengeGibbsInvariant, ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ ∧
      lozengeSlope μ = (s, t) := by
  by_cases hedge : (0 < s ∧ s < 1 ∧ t = 0) ∨ (s = 0 ∧ 0 < t ∧ t < 1) ∨ (0 < s ∧ 0 < t ∧ s + t = 1)
  · obtain ⟨μ, hμ, _, _, _, he, _, hslope, _⟩ := two_ergodicGibbs_of_slopeEdge s t hedge
    exact ⟨μ, hμ, he, hslope⟩
  rcases hs.eq_or_lt with rfl | hs
  · rcases ht.eq_or_lt with rfl | ht
    · exact ⟨_, dirac_decide_k_eq_mem_lozengeGibbsInvariant 2, ergodicVAdd_dirac_decide_k_eq 2,
        by simp [Prod.ext_iff]⟩
    · obtain rfl : t = 1 := by
        by_contra ht1
        exact hedge (.inr (.inl ⟨rfl, ht, lt_of_le_of_ne (by linarith) ht1⟩))
      exact ⟨_, dirac_decide_k_eq_mem_lozengeGibbsInvariant 1, ergodicVAdd_dirac_decide_k_eq 1,
        by simp [Prod.ext_iff]⟩
  · rcases ht.eq_or_lt with rfl | ht
    · obtain rfl : s = 1 := by
        by_contra hs1
        exact hedge (.inl ⟨hs, lt_of_le_of_ne (by linarith) hs1, rfl⟩)
      exact ⟨_, dirac_decide_k_eq_mem_lozengeGibbsInvariant 0, ergodicVAdd_dirac_decide_k_eq 0,
        by simp [Prod.ext_iff]⟩
    · have hst : s + t < 1 := lt_of_le_of_ne hst fun h => hedge (.inr (.inr ⟨hs, ht, h⟩))
      have hw := isLiquidWeights_lozengeSineWeights hs ht hst
      exact ⟨lozengeLiquidMeasure (lozengeSineWeights s t) hw,
        lozengeLiquidMeasure_mem_lozengeGibbsInvariant hw, ergodicVAdd_lozengeLiquidMeasure hw,
        lozengeSlope_lozengeLiquidMeasure_lozengeSineWeights hs ht hst⟩

/-- **The slopes of the ergodic invariant lozenge Gibbs measures** are exactly the points of the
closed slope triangle. -/
theorem image_lozengeSlope_setOf_ergodicVAdd :
    lozengeSlope '' {μ : Measure (TriEdge → Bool) |
      μ ∈ lozengeGibbsInvariant ∧ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ} = slopeTriangle := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨μ, ⟨hμ, -⟩, rfl⟩
    obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
    have := hG.isProbabilityMeasure
    exact lozengeSlope_mem_slopeTriangle hG.ae_isTiling
  · obtain ⟨h₁, h₂, h₁₂⟩ := mem_slopeTriangle.1 hp
    obtain ⟨μ, hμ, he, hslope⟩ := exists_ergodicGibbs_of_slope p.1 p.2 h₁ h₂ h₁₂
    exact ⟨μ, ⟨hμ, he⟩, hslope⟩

end TauCeti
