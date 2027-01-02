/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.HittingTime.InverseClock
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.MaximalInequality
import TauCeti.Probability.Martingale.Local.Plateau
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The time change of a local martingale by the inverse of its clock

Let `M` be a strongly progressive right-continuous local martingale with a square-integrable
initial value, and let `A` be a continuous nonnegative process with `A 0 = 0` such that `‖M‖² - A`
is a local martingale. For a continuous real or Hilbert-valued `M` and an increasing `A` this is the
quadratic variation of `M`, the *clock* of `M`. Let `T s = inf {t | s < A t}` be the infimum of
the times at which the clock exceeds `s`, so that `A (T s) = s` if `T s` is finite. Suppose that
the times `T s` are stopping times and almost surely finite. The time-changed process
`N s = M (T s)` runs on the time scale of the clock: `N` and `‖N s‖² - s` are true martingales for
the filtration of the events known at the times `T s`.

If `M` is continuous and Hilbert-valued, and `A` is nondecreasing and tends to infinity, then almost
surely `N` is continuous and `N (A t) = M t` for all `t`: a path of `M` is constant wherever its
clock is, so the jumps of `T` do not cause jumps of `N`, and `M` is recovered from `N` by its clock.

These are the properties from which the theorem of Dambis, Dubins and Schwarz follows for real `M`
with `M 0 = 0`: by Lévy's characterization, a continuous martingale `N` with `N 0 = 0` for which
`N s² - s` is a martingale is a Brownian motion. The conclusion is drawn in
`TauCeti.Probability.BrownianMotion.DambisDubinsSchwarz`.

## Main results

* `ProbabilityTheory.Locally.exists_memLp_two_forall_le_hittingAfter_Ioi`: a square-integrable bound
  of the path of `M` up to the time `T s`, which may be infinite.
* `ProbabilityTheory.Locally.memLp_two_stoppedValue_hittingAfter_Ioi`: `M (T s)` is square
  integrable.
* `ProbabilityTheory.Locally.martingale_stoppedValue_hittingAfter_Ioi`: `N` is a martingale.
* `ProbabilityTheory.Locally.martingale_norm_sq_stoppedValue_hittingAfter_Ioi_sub`: `‖N s‖² - s` is
  a martingale.
* `ProbabilityTheory.Locally.martingale_inner_stoppedValue_hittingAfter_Ioi`: the inner product of
  the time changes of two local martingales with the same clock, whose inner product is a local
  martingale, is a martingale.
* `ProbabilityTheory.Locally.ae_continuous_stoppedValue_hittingAfter_Ioi`: `N` is continuous and
  `N (A t) = M t`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter V, §1.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.4.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped NNReal

namespace ProbabilityTheory.Locally

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E]
  {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ}

section Martingale

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **A square-integrable bound up to the inverse of the clock.** Let `M` and `‖M‖² - A` be local
martingales, where `M` is strongly progressive with almost surely right-continuous paths and a
square-integrable initial value, and `A` is almost surely continuous with `0 ≤ A 0 ≤ t` for a level
`t`. If the time `T = inf {u | t < A u}` is a stopping time, then almost surely a square-integrable
random variable bounds `‖M u‖`, and `t` bounds `A u`, for all times `u ≤ T` simultaneously. The time
`T` may be infinite. -/
theorem exists_memLp_two_forall_le_hittingAfter_Ioi
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (h0 : MemLp (M 0) 2 P)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) {t : ℝ≥0} (hA0 : ∀ᵐ ω ∂P, A 0 ω ∈ Icc (0 : ℝ) t)
    (hT : IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (t : ℝ)) 0) :
    ∃ g : Ω → ℝ, MemLp g 2 P ∧
      ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ hittingAfter (A · ω) (Ioi (t : ℝ)) 0 → ‖M u ω‖ ≤ g ω ∧ A u ω ≤ t := by
  have hC : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ hittingAfter (A · ω) (Ioi (t : ℝ)) 0 → A u ω ≤ t := by
    filter_upwards [hAc, hA0] with ω h1 h2 u hu
    exact h1.isLeftContinuous.apply_le_of_le_hittingAfter_Ioi h2.2 zero_le hu
  obtain ⟨g, hg, hgM⟩ := hM.exists_memLp_two_forall_norm_le hprog hMc hMA
    (hAc.mono fun _ h ↦ h.isRightContinuous) (hA0.mono fun _ h ↦ h.1) h0 hT hC
  exact ⟨g, hg, hgM.mp (hC.mono fun ω h1 h2 u hu ↦ ⟨h2 u hu, h1 u hu⟩)⟩

/-- **The local martingale is square integrable at the inverse of the clock.** Let `M` and
`‖M‖² - A` be local martingales, where `M` is strongly progressive with almost surely
right-continuous paths and a square-integrable initial value, and `A` is almost surely continuous
with `0 ≤ A 0 ≤ t` for a level `t`. If the time `T = inf {u | t < A u}` is a stopping time, then
`M T` is square integrable. The time `T` may be infinite, and then `stoppedValue` evaluates `M` at a
fixed finite time. -/
theorem memLp_two_stoppedValue_hittingAfter_Ioi
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (h0 : MemLp (M 0) 2 P)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) {t : ℝ≥0} (hA0 : ∀ᵐ ω ∂P, A 0 ω ∈ Icc (0 : ℝ) t)
    (hT : IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (t : ℝ)) 0) :
    MemLp (stoppedValue M fun ω ↦ hittingAfter (A · ω) (Ioi (t : ℝ)) 0) 2 P := by
  obtain ⟨g, hg, hgM⟩ :=
    hM.exists_memLp_two_forall_le_hittingAfter_Ioi hprog hMc h0 hMA hAc hA0 hT
  exact hg.mono' ((hprog.stronglyMeasurable_stoppedValue hT).mono
    hT.measurableSpace_le).aestronglyMeasurable
    (hgM.mono fun ω h ↦ (h _ (WithTop.coe_untopD_le _ _)).1)

/-- **The time-changed local martingale is a martingale.** Let `M` and `‖M‖² - A` be local
martingales, where `M` is strongly progressive with almost surely right-continuous paths and a
square-integrable initial value, and `A` is almost surely continuous with `A 0 = 0`. Suppose that
the times `T s = inf {t | s < A t}` are stopping times and almost surely finite. Then
`s ↦ M (T s)` is a martingale for the filtration of the events known at the times `T s`. The process
`A` need be neither monotone nor nonnegative. -/
theorem martingale_stoppedValue_hittingAfter_Ioi
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (h0 : MemLp (M 0) 2 P)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hfin : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, hittingAfter (A · ω) (Ioi (s : ℝ)) 0 ≠ ⊤)
    (hT : ∀ s : ℝ≥0, IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) :
    Martingale (fun (s : ℝ≥0) ↦ stoppedValue M fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0)
      (𝓕.ofStoppingTimes (fun (s : ℝ≥0) ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) hT
        fun _ _ hs ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hs)) P := by
  have hA0t (t : ℝ≥0) : ∀ᵐ ω ∂P, A 0 ω ∈ Icc (0 : ℝ) t :=
    hA0.mono fun _ h ↦ ⟨h.ge, h.trans_le t.coe_nonneg⟩
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (fun s ↦ ?_) fun t ↦ ?_).2
    fun s t hst S hS ↦ ?_
  · exact (Filtration.stronglyMeasurable_ofStoppingTimes_iff ..).2
      (hprog.stronglyMeasurable_stoppedValue (hT s))
  · exact (hM.memLp_two_stoppedValue_hittingAfter_Ioi hprog hMc h0 hMA hAc (hA0t t)
      (hT t)).integrable one_le_two
  · obtain ⟨g, hg, hgM⟩ :=
      hM.exists_memLp_two_forall_le_hittingAfter_Ioi hprog hMc h0 hMA hAc (hA0t t) (hT t)
    exact hM.setIntegral_stoppedValue_eq_of_dominated hMc (hT s) (hT t)
      (.of_forall fun ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hst)) (hfin t)
      (hg.integrable one_le_two) (hgM.mono fun ω h u hu ↦ (h u hu).1)
      ((Filtration.measurableSet_ofStoppingTimes_iff ..).1 hS)

/-- **The square of the time-changed local martingale is compensated by time.** Let `M` and
`‖M‖² - A` be local martingales, where `M` is strongly progressive with almost surely
right-continuous paths and a square-integrable initial value, and `A` is almost surely continuous
and nonnegative with `A 0 = 0`. Suppose that the times `T s = inf {t | s < A t}` are stopping times
and almost surely finite. Then `s ↦ ‖M (T s)‖² - s` is a martingale for the filtration of the events
known at the times `T s`. The process `A` need not be monotone. -/
theorem martingale_norm_sq_stoppedValue_hittingAfter_Ioi_sub
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (h0 : MemLp (M 0) 2 P)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hAn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hfin : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, hittingAfter (A · ω) (Ioi (s : ℝ)) 0 ≠ ⊤)
    (hT : ∀ s : ℝ≥0, IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) :
    Martingale (fun (s : ℝ≥0) ω ↦
        ‖stoppedValue M (fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) ω‖ ^ 2 - s)
      (𝓕.ofStoppingTimes (fun (s : ℝ≥0) ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) hT
        fun _ _ hs ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hs)) P := by
  have hval (r : ℝ≥0) : stoppedValue (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω)
        (fun ω ↦ hittingAfter (A · ω) (Ioi (r : ℝ)) 0) =ᵐ[P]
      fun ω ↦ ‖stoppedValue M (fun ω ↦ hittingAfter (A · ω) (Ioi (r : ℝ)) 0) ω‖ ^ 2 - r := by
    filter_upwards [hAc, hA0, hfin r] with ω h1 h2 h3
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h3
    have h4 := h1.apply_eq_of_hittingAfter_Ioi_eq (h2.trans_le r.coe_nonneg) hu.symm
    simp only [stoppedValue, ← hu, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe, h4]
  have hA0t (t : ℝ≥0) : ∀ᵐ ω ∂P, A 0 ω ∈ Icc (0 : ℝ) t :=
    hA0.mono fun _ h ↦ ⟨h.ge, h.trans_le t.coe_nonneg⟩
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (fun s ↦ ?_) fun t ↦ ?_).2
    fun s t hst S hS ↦ ?_
  · exact (Filtration.stronglyMeasurable_ofStoppingTimes_iff ..).2
      (((hprog.stronglyMeasurable_stoppedValue (hT s)).norm.pow 2).sub stronglyMeasurable_const)
  · exact (hM.memLp_two_stoppedValue_hittingAfter_Ioi hprog hMc h0 hMA hAc (hA0t t)
      (hT t)).norm.integrable_sq.sub (integrable_const _)
  · obtain ⟨g, hg, hgM⟩ :=
      hM.exists_memLp_two_forall_le_hittingAfter_Ioi hprog hMc h0 hMA hAc (hA0t t) (hT t)
    rw [← integral_congr_ae (ae_restrict_of_ae (hval s)),
      ← integral_congr_ae (ae_restrict_of_ae (hval t))]
    refine hMA.setIntegral_stoppedValue_eq_of_dominated ?_ (hT s) (hT t)
      (.of_forall fun ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hst)) (hfin t)
      (hg.integrable_sq.add (integrable_const (t : ℝ))) ?_
      ((Filtration.measurableSet_ofStoppingTimes_iff ..).1 hS)
    · filter_upwards [hMc, hAc] with ω h1 h2 u
      exact ((h1 u).norm.pow 2).sub (h2.isRightContinuous u)
    · filter_upwards [hgM, hAn] with ω h1 h2 u hu
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (h1 u hu).1 2
      · rw [Real.norm_of_nonneg (h2 u)]
        exact (h1 u hu).2

end Martingale

/-- **The inner product of two time-changed local martingales is a martingale.** Let the local
martingales `M` and `M'` have the same clock `A`: the processes `‖M‖² - A` and `‖M'‖² - A` are local
martingales too. Here `M` and `M'` take values in a real or complex Hilbert space, and are strongly
progressive with almost surely right-continuous paths and square-integrable initial values, and `A`
is almost surely continuous with `A 0 = 0`. Suppose that the times `T s = inf {t | s < A t}` are
stopping times and almost surely finite. If `⟪M, M'⟫` is a local martingale, then
`s ↦ ⟪M (T s), M' (T s)⟫` is a martingale for the filtration of the events known at the times
`T s`. -/
theorem martingale_inner_stoppedValue_hittingAfter_Ioi {𝕜 : Type*} [RCLike 𝕜]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E] {M' : ℝ≥0 → Ω → E}
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hM' : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M' P)
    (hMM' : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ inner 𝕜 (M t ω) (M' t ω)) P)
    (hprog : IsStronglyProgressive 𝓕 M) (hprog' : IsStronglyProgressive 𝓕 M')
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hMc' : ∀ᵐ ω ∂P, IsRightContinuous (M' · ω))
    (h0 : MemLp (M 0) 2 P) (h0' : MemLp (M' 0) 2 P)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hMA' : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M' t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hfin : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, hittingAfter (A · ω) (Ioi (s : ℝ)) 0 ≠ ⊤)
    (hT : ∀ s : ℝ≥0, IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) :
    Martingale (fun (s : ℝ≥0) ω ↦
        inner 𝕜 (stoppedValue M (fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) ω)
          (stoppedValue M' (fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) ω))
      (𝓕.ofStoppingTimes (fun (s : ℝ≥0) ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) hT
        fun _ _ hs ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hs)) P := by
  have hA0t (t : ℝ≥0) : ∀ᵐ ω ∂P, A 0 ω ∈ Icc (0 : ℝ) t :=
    hA0.mono fun _ h ↦ ⟨h.ge, h.trans_le t.coe_nonneg⟩
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (fun s ↦ ?_) fun t ↦ ?_).2
    fun s t hst S hS ↦ ?_
  · exact (Filtration.stronglyMeasurable_ofStoppingTimes_iff ..).2
      ((hprog.stronglyMeasurable_stoppedValue (hT s)).inner
        (hprog'.stronglyMeasurable_stoppedValue (hT s)))
  · exact (hM.memLp_two_stoppedValue_hittingAfter_Ioi hprog hMc h0 hMA hAc (hA0t t)
      (hT t)).integrable_inner (hM'.memLp_two_stoppedValue_hittingAfter_Ioi hprog' hMc' h0' hMA' hAc
        (hA0t t) (hT t))
  · obtain ⟨g, hg, hgM⟩ :=
      hM.exists_memLp_two_forall_le_hittingAfter_Ioi hprog hMc h0 hMA hAc (hA0t t) (hT t)
    obtain ⟨g', hg', hgM'⟩ :=
      hM'.exists_memLp_two_forall_le_hittingAfter_Ioi hprog' hMc' h0' hMA' hAc (hA0t t) (hT t)
    have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun u ↦ inner 𝕜 (M u ω) (M' u ω) := by
      filter_upwards [hMc, hMc'] with ω h1 h2 u
      exact (h1 u).inner (h2 u)
    have hdom : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ hittingAfter (A · ω) (Ioi (t : ℝ)) 0 →
        ‖inner 𝕜 (M u ω) (M' u ω)‖ ≤ g ω * g' ω := by
      filter_upwards [hgM, hgM'] with ω h1 h2 u hu
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (h1 u hu).1 (h2 u hu).1 (norm_nonneg _)
        ((norm_nonneg _).trans (h1 u hu).1))
    simpa only [stoppedValue_inner] using
      hMM'.setIntegral_stoppedValue_eq_of_dominated hrc (hT s) (hT t)
        (.of_forall fun ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hst)) (hfin t)
        (hg.integrable_mul hg') hdom ((Filtration.measurableSet_ofStoppingTimes_iff ..).1 hS)

/-- **The time change of a continuous local martingale by the inverse of its clock is continuous and
is undone by the clock.** Let `M` and `‖M‖² - A` be local martingales, where `M` is Hilbert-valued
with almost surely continuous paths, and `A` is almost surely continuous, nondecreasing and tends to
infinity. Almost surely, the value of `M` at the time `inf {t | s < A t}` is a continuous function
of the real level `s`, and for every `t` it equals `M t` at the level `s = A t`. Neither process
need be adapted, and their initial values are arbitrary. -/
theorem ae_continuous_stoppedValue_hittingAfter_Ioi [InnerProductSpace ℝ E] [CompleteSpace E]
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω))
    (htop : ∀ᵐ ω ∂P, Tendsto (A · ω) atTop atTop) :
    ∀ᵐ ω ∂P, (Continuous fun s : ℝ ↦
        stoppedValue M (fun ω ↦ hittingAfter (A · ω) (Ioi s) 0) ω) ∧
      ∀ t, stoppedValue M (fun ω ↦ hittingAfter (A · ω) (Ioi (A t ω)) 0) ω = M t ω := by
  filter_upwards [hM.ae_forall_apply_eq_iff_forall_mem_Icc hMc hMA hA, hMc, hA, htop]
    with ω h h1 h2 h3
  have hle (s t : ℝ≥0) (hst : s ≤ t) (hA : A s ω = A t ω) : M s ω = M t ω :=
    ((h s t hst).1 hA t (right_mem_Icc.2 hst)).symm
  have hf : (M · ω).FactorsThrough (A · ω) := fun s t hA ↦
    (le_total s t).elim (hle s t · hA) fun hts ↦ (hle t s hts hA.symm).symm
  have hfin (s : ℝ) : hittingAfter (A · ω) (Ioi s) 0 ≠ ⊤ := h3.hittingAfter_Ioi_ne_top s 0
  exact ⟨h2.2.apply_untopA_hittingAfter_Ioi hfin h1 hf, fun t ↦
    h2.1.apply_untopA_hittingAfter_Ioi_apply (f := (M · ω)) h2.2.isLeftContinuous (hfin _) hf
      zero_le⟩

end ProbabilityTheory.Locally
