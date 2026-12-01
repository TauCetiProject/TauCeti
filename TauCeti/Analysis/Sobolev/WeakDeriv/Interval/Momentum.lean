/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Weak momentum and interval regularity

An integrable weak momentum has a continuous primitive. A continuous left inverse of its
kinetic coefficient gives a continuous velocity and C¹ regularity of the same integral path.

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

/-- A continuous momentum coefficient with a continuous left inverse gives the weak velocity a
continuous representative and its primitive C¹ regularity, including at the endpoints. -/
theorem exists_continuous_velocity_of_weak_momentum {a b : ℝ} (hab : a < b)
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
    intervalIntegral.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral
      hab u q hq hprimitiveQ
  exact ⟨c, q, fun _ ↦ rfl, hq, hwq, hmomentum, hprimitiveQ, hderiv, hC1⟩

end Normed

end TauCeti
