/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# Weak momentum and interval regularity

Consider a path in a real Banach space given on `[a, b]` by integrating a velocity `w`
from `a`. Suppose the momentum `s ↦ A s (w s)` is integrable with integrable weak derivative
`Q` on the interval. If `A` is continuous with a continuous family of left inverses, then
`w` has a continuous representative and the path is C¹ on `[a, b]`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 7.2.
* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff Distributions

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Let `u` be a path in a real Banach space given on `[a, b]` by `u s = u a + ∫ r in a..s, w r`.
Suppose the momentum `s ↦ A s (w s)` is integrable with integrable weak derivative `Q`.
If `A` and its family of left inverses `B` are continuous, then for some `c` the function
`s ↦ B s (c + ∫ r in a..s, Q r)` is a continuous representative of `w` on `[a, b]`.
It gives the derivative of `u` within the interval, and `u` is C¹ there. -/
theorem exists_continuous_velocity_of_weak_momentum {a b : ℝ}
    (u w : ℝ → E)
    (hprimitive : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (A B : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hinv : ∀ s ∈ Icc a b, ∀ v : E, B s (A s v) = v)
    (Q : ℝ → E) (hQ : IntervalIntegrable Q volume a b)
    (hP : IntervalIntegrable (fun s ↦ A s (w s)) volume a b)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • A s (w s)) =
        -(∫ s in a..b, φ s • Q s)) :
    ∃ (c : E) (q : ℝ → E),
      (∀ s, q s = B s (c + ∫ r in a..s, Q r)) ∧
      ContinuousOn q (Icc a b) ∧
      w =ᵐ[volume.restrict (Icc a b)] q ∧
      (∀ s ∈ Icc a b, A s (q s) = c + ∫ r in a..s, Q r) ∧
      (∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt u (q s) (Icc a b) s) ∧
      ContDiffOn ℝ 1 u (Icc a b) := by
  by_cases hab : a < b
  case neg =>
    -- On an empty or singleton interval, zero initial momentum suffices.
    have hs := subsingleton_Icc_of_ge (le_of_not_gt hab)
    have ha (t : ℝ) (ht : t ∈ Icc a b) : t = a := hs ht (left_mem_Icc.mpr (ht.1.trans ht.2))
    let q := fun t ↦ B t (0 + ∫ r in a..t, Q r)
    have hu : EqOn u (fun _ ↦ u a) (Icc a b) := fun t ht ↦ congrArg u (ha t ht)
    refine ⟨0, q, fun _ ↦ rfl, hs.continuousOn _, ?_, ?_, ?_, ?_, contDiffOn_const.congr hu⟩
    · simp [Filter.EventuallyEq, Measure.restrict_eq_zero.mpr (hs.measure_zero volume)]
    · intro t ht; simp [ha t ht, q]
    · intro t ht; simp [ha t ht]
    · exact fun _ _ ↦ HasFDerivWithinAt.of_subsingleton hs
  have hweak' := hasWeakLineDerivOn_of_intervalIntegral_test hab.le
    (fun s ↦ A s (w s)) Q hP hQ hweak
  obtain ⟨c, hc⟩ := hweak'.exists_ae_eq_add_intervalIntegral_left
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hQ)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hc
  let q : ℝ → E := fun s ↦ B s (c + ∫ r in a..s, Q r)
  have hH : ContinuousOn (fun s ↦ c + ∫ r in a..s, Q r) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hQ left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hq : ContinuousOn q (Icc a b) := hB.clm_apply hH
  have hwq : w =ᵐ[volume.restrict (Icc a b)] q := by
    filter_upwards [hc, ae_restrict_mem measurableSet_Icc] with s hs hmem
    dsimp only [q]
    rw [← hs]
    exact (hinv s hmem (w s)).symm
  have hmomentum : ∀ s ∈ Icc a b, A s (q s) = c + ∫ r in a..s, Q r := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab.ne
    · filter_upwards [hc, hwq] with s hs hws
      rw [← hws]
      exact hs
    · exact hA.clm_apply hq
    · exact hH
  have hprimitiveQ (s : ℝ) (hs : s ∈ Icc a b) :
      u s = u a + ∫ r in a..s, q r := by
    rw [hprimitive s hs]
    congr 1
    exact intervalIntegral.integral_eq_of_ae_eq_Icc hwq hs
  obtain ⟨hderiv, hC1⟩ :=
    hq.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral
      (left_mem_Icc.mpr hab.le) hprimitiveQ
  exact ⟨c, q, fun _ ↦ rfl, hq, hwq, hmomentum, hprimitiveQ, hderiv, hC1⟩

end Normed

end TauCeti
