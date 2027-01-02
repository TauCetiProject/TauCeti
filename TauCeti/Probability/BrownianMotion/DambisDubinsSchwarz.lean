/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.Process.HittingTime.InverseClock
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.Probability.BrownianMotion.LevyCharacterization
import TauCeti.Probability.Martingale.Local.TimeChange
import TauCeti.Probability.Martingale.Local.Version
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Martingale.RightContinuousFiltration
import TauCeti.Probability.Process.HittingTime

/-!
# The theorem of Dambis, Dubins and Schwarz

A continuous local martingale `M` which starts at zero and whose quadratic variation `A` tends to
infinity is a Brownian motion run by the clock `A`: there is a Brownian motion `B` such that almost
surely `M t = B (A t)` for all times `t`. That `A` is the quadratic variation of `M` is expressed by
saying that `A` is continuous and nondecreasing, starts at zero, and that `M ^ 2 - A` is a local
martingale.

The Brownian motion is the time change `B s = M (T s)` of `M` by the inverse
`T s = inf {t | s < A t}` of the clock. If `M` is strongly progressive and the `T s` are stopping
times, then this time change is a pre-Brownian motion relative to the filtration of the events known
at the times `T s`. That its paths are almost surely continuous is a separate statement,
`ProbabilityTheory.Locally.ae_continuous_stoppedValue_hittingAfter_Ioi`, which needs neither of
these two conditions. The `T s` are stopping times if the clock is adapted with continuous paths and
the filtration is right-continuous. In the theorem on the existence of `B` the filtration is
arbitrary, and neither `M` nor `A` is assumed to be progressive or even adapted. There the time
change is not applied to `M` itself but to a version of `M` with continuous paths, with a continuous
version of the clock. These versions are adapted to the filtration with the ambient-measurable null
events adjoined, and the time change is carried out on the right-continuous hull of that filtration.

The statement on the time change and the theorem on the existence of `B` are also proved for a
family of local martingales `M i` with a common clock `A`, for which the products `M i * M j` with
`i ≠ j` are local martingales. The resulting Brownian motions `B i` are then independent, which does
not follow from the theorem for the single `M i`. This is the form used for conformal martingales,
and so for the conformal invariance of planar Brownian motion.

The assumption that `A` tends to infinity cannot be dropped: if `M = 0` and `A = 0`, then `B` is not
determined by `M`, and the underlying probability space need not carry any Brownian motion.

## Main results

* `TauCeti.Probability.isFilteredPreBrownianVector_stoppedValue_hittingAfter_Ioi`,
  `ProbabilityTheory.Locally.isFilteredPreBrownianReal_stoppedValue_hittingAfter_Ioi`: the time
  change of strongly progressive local martingales by the inverse of the clock is pre-Brownian
  relative to the time-changed filtration.
* `TauCeti.Probability.exists_isBrownianVector_ae_forall_eq_toNNReal`,
  `ProbabilityTheory.Locally.exists_isBrownianReal_ae_forall_eq_toNNReal`: **the theorem of Dambis,
  Dubins and Schwarz** on an arbitrary filtration.

## References

* K. E. Dambis, *On the decomposition of continuous submartingales*, Theory Probab. Appl. 10 (1965),
  401–410.
* L. E. Dubins and G. Schwarz, *On continuous martingales*, Proc. Nat. Acad. Sci. U.S.A. 53 (1965),
  913–916.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, Theorem 3.4.6.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter V, Theorems 1.6 and 1.9.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ}

namespace TauCeti.Probability

/-- **The time change of local martingales with a common clock is a vector pre-Brownian motion.**
Let `M i`, for `i` in any index type, be strongly progressive local martingales which have almost
surely continuous paths and start at zero. Let the clock `A` be almost surely continuous and
nondecreasing with `A 0 = 0`, and let it tend to infinity. Suppose that `M i ^ 2 - A` and the
products `M i * M j` with `i ≠ j` are local martingales, and that the times
`T s = inf {t | s < A t}` are stopping times. Then the `s ↦ M i (T s)` are the coordinates of a
vector pre-Brownian motion relative to the filtration of the events known at the times `T s`. -/
theorem isFilteredPreBrownianVector_stoppedValue_hittingAfter_Ioi {ι : Type*}
    {M : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (M i) P)
    (hprog : ∀ i, IsStronglyProgressive 𝓕 (M i)) (hMc : ∀ i, ∀ᵐ ω ∂P, Continuous (M i · ω))
    (h0 : ∀ i, ∀ᵐ ω ∂P, M i 0 ω = 0)
    (hsq : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω ^ 2 - A t ω) P)
    (hmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω * M j t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (htop : ∀ᵐ ω ∂P, Tendsto (A · ω) atTop atTop)
    (hT : ∀ s : ℝ≥0, IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) :
    IsFilteredPreBrownianVector
      (𝓕.ofStoppingTimes (fun (s : ℝ≥0) ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) hT
        fun _ _ hs ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hs))
      (fun i (s : ℝ≥0) ↦ stoppedValue (M i) fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) P := by
  have hrc (i : ι) : ∀ᵐ ω ∂P, IsRightContinuous (M i · ω) :=
    (hMc i).mono fun _ h ↦ h.isRightContinuous
  have hAc : ∀ᵐ ω ∂P, Continuous (A · ω) := hA.mono fun _ h ↦ h.2
  have hL2 (i : ι) : MemLp (M i 0) 2 P :=
    (MemLp.zero (ε := ℝ)).ae_eq ((h0 i).mono fun _ h ↦ h.symm)
  have hnorm (i : ι) :
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M i t ω‖ ^ 2 - A t ω) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hsq i
  have hfin (s : ℝ≥0) : ∀ᵐ ω ∂P, hittingAfter (A · ω) (Ioi (s : ℝ)) 0 ≠ ⊤ :=
    htop.mono fun _ h ↦ h.hittingAfter_Ioi_ne_top _ _
  have hN (i : ι) := (hM i).martingale_stoppedValue_hittingAfter_Ioi (hprog i) (hrc i) (hL2 i)
    (hnorm i) hAc hA0 hfin hT
  refine StronglyAdapted.isFilteredPreBrownianVector_of_locally_martingale
    (fun i ↦ (hN i).stronglyAdapted) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ .of_prop (hN i))
    (fun i ↦ .of_prop ?_) fun i j hij ↦ .of_prop ?_
  · filter_upwards [(hM i).ae_continuous_stoppedValue_hittingAfter_Ioi (hMc i) (hnorm i) hA htop]
      with ω h
    exact h.1.comp NNReal.continuous_coe
  · filter_upwards [(hM i).ae_continuous_stoppedValue_hittingAfter_Ioi (hMc i) (hnorm i) hA htop,
      hA0, h0 i] with ω h1 h2 h3
    simpa only [stoppedValue, h2, h3, NNReal.coe_zero] using h1.2 0
  · simpa only [Real.norm_eq_abs, sq_abs] using
      (hM i).martingale_norm_sq_stoppedValue_hittingAfter_Ioi_sub (hprog i) (hrc i) (hL2 i)
        (hnorm i) hAc (hA.and hA0 |>.mono fun _ h t ↦ h.2.ge.trans (h.1.1 zero_le)) hA0 hfin hT
  · simpa only [Real.inner_apply] using
      (hM i).martingale_inner_stoppedValue_hittingAfter_Ioi (𝕜 := ℝ) (hM j)
        (by simpa only [Real.inner_apply] using hmul hij) (hprog i) (hprog j) (hrc i) (hrc j)
        (hL2 i) (hL2 j) (hnorm i) (hnorm j) hAc hA0 hfin hT

/-- The theorem of Dambis, Dubins and Schwarz for vectors, for adapted processes all of whose paths
are continuous and a right-continuous filtration. -/
private theorem exists_isBrownianVector_ae_forall_eq_toNNReal_of_isRightContinuous {ι : Type*}
    [𝓕.IsRightContinuous] {M : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (M i) P) (hMa : ∀ i, StronglyAdapted 𝓕 (M i))
    (hMc : ∀ i ω, Continuous (M i · ω)) (h0 : ∀ i, ∀ᵐ ω ∂P, M i 0 ω = 0)
    (hsq : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω ^ 2 - A t ω) P)
    (hmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω * M j t ω) P)
    (hAa : StronglyAdapted 𝓕 A) (hAc : ∀ ω, Continuous (A · ω)) (hA : ∀ᵐ ω ∂P, Monotone (A · ω))
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) (htop : ∀ᵐ ω ∂P, Tendsto (A · ω) atTop atTop) :
    ∃ B : ι → ℝ≥0 → Ω → ℝ, IsBrownianVector B P ∧
      ∀ i, ∀ᵐ ω ∂P, ∀ t, M i t ω = B i (A t ω).toNNReal ω := by
  -- the Brownian motion is the time change by the inverse of the clock, whose values are stopping
  -- times
  have hA' : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω) := hA.mono fun ω h ↦ ⟨h, hAc ω⟩
  have hT (s : ℝ≥0) : IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0 :=
    hAa.adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
      (fun ω ↦ (hAc ω).isRightContinuous) isOpen_Ioi 0
  have hpath (i : ι) := (hM i).ae_continuous_stoppedValue_hittingAfter_Ioi
    (.of_forall (hMc i)) (by simpa only [Real.norm_eq_abs, sq_abs] using hsq i) hA' htop
  refine ⟨_, ⟨(isFilteredPreBrownianVector_stoppedValue_hittingAfter_Ioi hM
    (fun i ↦ (hMa i).isStronglyProgressive_of_continuous (hMc i)) (fun i ↦ .of_forall (hMc i))
    h0 hsq hmul hA' hA0 htop hT).toIsPreBrownianVector, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · filter_upwards [hpath i] with ω h
    exact h.1.comp NNReal.continuous_coe
  · filter_upwards [hpath i, hA, hA0] with ω h1 h2 h3 t
    have hpos : 0 ≤ A t ω := h3.ge.trans (h2 zero_le)
    simpa only [stoppedValue, Real.coe_toNNReal _ hpos] using (h1.2 t).symm

/-- **The theorem of Dambis, Dubins and Schwarz for vectors.** Let `M i`, for `i` in any index type,
be local martingales which have almost surely continuous paths and start at zero. Let the clock `A`
be almost surely continuous and nondecreasing with `A 0 = 0`, and let it tend to infinity. If
`M i ^ 2 - A` and the products `M i * M j` with `i ≠ j` are local martingales, then there is a
vector Brownian motion `B` on the same probability space such that, for each `i`, almost surely
`M i t = B i (A t)` for all times `t`. In particular the Brownian motions `B i` are independent. The
filtration need not be complete or right-continuous, and the processes need not be adapted. -/
theorem exists_isBrownianVector_ae_forall_eq_toNNReal {ι : Type*} {M : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (M i) P)
    (hMc : ∀ i, ∀ᵐ ω ∂P, Continuous (M i · ω)) (h0 : ∀ i, ∀ᵐ ω ∂P, M i 0 ω = 0)
    (hsq : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω ^ 2 - A t ω) P)
    (hmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω * M j t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (htop : ∀ᵐ ω ∂P, Tendsto (A · ω) atTop atTop) :
    ∃ B : ι → ℝ≥0 → Ω → ℝ, IsBrownianVector B P ∧
      ∀ i, ∀ᵐ ω ∂P, ∀ t, M i t ω = B i (A t ω).toNNReal ω := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k⟩⟩
  · exact ⟨M, .of_isEmpty M, isEmptyElim⟩
  -- the right-continuous hull of the filtration with the ambient-measurable null events adjoined,
  -- and continuous versions of the processes on it
  let 𝓖 : Filtration ℝ≥0 mΩ := (Filtration.ambientNullAugmentation P 𝓕).rightCont
  choose Y hY hYc hYM hYl using fun i ↦
    (hM i).exists_continuous_indist_locally_martingale_rightCont_ambientNullAugmentation (hMc i)
  obtain ⟨K, hK, hKc, hKM, -⟩ :=
    (hsq k).exists_continuous_indist_locally_martingale_rightCont_ambientNullAugmentation
      (by filter_upwards [hMc k, hA] with ω h1 h2 using (h1.pow 2).sub h2.2)
  let C (t : ℝ≥0) (ω : Ω) : ℝ := Y k t ω ^ 2 - K t ω
  have hCc (ω : Ω) : Continuous (C · ω) := ((hYc k ω).pow 2).sub (hKc ω)
  have hYG (i : ι) : StronglyAdapted 𝓖 (Y i) := fun t ↦ (hY i t).mono (Filtration.le_rightCont _ t)
  have hCG : StronglyAdapted 𝓖 C := fun t ↦
    ((hYG k t).pow 2).sub ((hK t).mono (Filtration.le_rightCont _ t))
  have hCA : ∀ᵐ ω ∂P, ∀ t, C t ω = A t ω := by
    filter_upwards [hYM k, hKM] with ω h1 h2 t
    simp only [C, h1 t, h2 t, sub_sub_cancel]
  have hYsq (i : ι) : Locally (fun Y ↦ Martingale Y 𝓖 P) 𝓖 (fun t ω ↦ Y i t ω ^ 2 - C t ω) P := by
    refine ((hsq i).martingale_ambientNullAugmentation_of_indist ?_).martingale_rightCont
      fun _ ↦ .of_forall fun ω ↦ (((hYc i ω).pow 2).sub (hCc ω)).continuousWithinAt
    filter_upwards [hYM i, hCA] with ω h1 h2 t
    rw [h1, h2]
  have hYmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓖 P) 𝓖 (fun t ω ↦ Y i t ω * Y j t ω) P := by
    refine fun i j hij ↦
      ((hmul hij).martingale_ambientNullAugmentation_of_indist ?_).martingale_rightCont
        fun _ ↦ .of_forall fun ω ↦ ((hYc i ω).mul (hYc j ω)).continuousWithinAt
    filter_upwards [hYM i, hYM j] with ω h1 h2 t
    rw [h1, h2]
  have hY0 (i : ι) : ∀ᵐ ω ∂P, Y i 0 ω = 0 := by
    filter_upwards [h0 i, hYM i] with ω h1 h2
    rw [h2, h1]
  have hC : ∀ᵐ ω ∂P, Monotone (C · ω) ∧ C 0 ω = 0 ∧ Tendsto (C · ω) atTop atTop := by
    filter_upwards [hA, hA0, htop, hCA] with ω h1 h2 h3 h4
    simpa only [h4] using ⟨h1.1, h2, h3⟩
  obtain ⟨B, hB, hYB⟩ := exists_isBrownianVector_ae_forall_eq_toNNReal_of_isRightContinuous hYl hYG
    hYc hY0 hYsq hYmul hCG hCc (hC.mono fun _ h ↦ h.1) (hC.mono fun _ h ↦ h.2.1)
    (hC.mono fun _ h ↦ h.2.2)
  refine ⟨B, hB, fun i ↦ ?_⟩
  filter_upwards [hYB i, hYM i, hCA] with ω h1 h2 h3 t
  rw [← h2, h1, h3]

end TauCeti.Probability

namespace ProbabilityTheory.Locally

/-- **The time change of a local martingale by the inverse of its clock is a pre-Brownian motion.**
Let `M` be a strongly progressive local martingale which has almost surely continuous paths and
starts at zero. Let the clock `A` be almost surely continuous and nondecreasing with `A 0 = 0`, and
let it tend to infinity. Suppose that `M ^ 2 - A` is a local martingale, and that the times
`T s = inf {t | s < A t}` are stopping times. Then `s ↦ M (T s)` is a pre-Brownian motion relative
to the filtration of the events known at the times `T s`. -/
theorem isFilteredPreBrownianReal_stoppedValue_hittingAfter_Ioi {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hsq : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (htop : ∀ᵐ ω ∂P, Tendsto (A · ω) atTop atTop)
    (hT : ∀ s : ℝ≥0, IsStoppingTime 𝓕 fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) :
    IsFilteredPreBrownianReal
      (𝓕.ofStoppingTimes (fun (s : ℝ≥0) ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) hT
        fun _ _ hs ω ↦ monotone_hittingAfter_Ioi (A · ω) 0 (NNReal.coe_le_coe.2 hs))
      (fun (s : ℝ≥0) ↦ stoppedValue M fun ω ↦ hittingAfter (A · ω) (Ioi (s : ℝ)) 0) P :=
  (isFilteredPreBrownianVector_stoppedValue_hittingAfter_Ioi (M := fun _ : Unit ↦ M)
    (fun _ ↦ hM) (fun _ ↦ hprog) (fun _ ↦ hMc) (fun _ ↦ h0) (fun _ ↦ hsq)
    Subsingleton.pairwise hA hA0 htop hT).isFilteredPreBrownianReal ()

/-- **The theorem of Dambis, Dubins and Schwarz.** Let `M` be a local martingale which has almost
surely continuous paths and starts at zero. Let `A` be almost surely continuous and nondecreasing
with `A 0 = 0`, and let `M ^ 2 - A` be a local martingale, so that `A` is the quadratic variation of
`M`. If `A` tends to infinity, then there is a Brownian motion `B` on the same probability space
such that almost surely `M t = B (A t)` for all times `t`. The filtration need not be complete or
right-continuous, and the processes need not be adapted. -/
theorem exists_isBrownianReal_ae_forall_eq_toNNReal {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hsq : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (htop : ∀ᵐ ω ∂P, Tendsto (A · ω) atTop atTop) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧ ∀ᵐ ω ∂P, ∀ t, M t ω = B (A t ω).toNNReal ω := by
  obtain ⟨B, hB, h⟩ := exists_isBrownianVector_ae_forall_eq_toNNReal (M := fun _ : Unit ↦ M)
    (fun _ ↦ hM) (fun _ ↦ hMc) (fun _ ↦ h0) (fun _ ↦ hsq) Subsingleton.pairwise hA hA0 htop
  exact ⟨B (), hB.isBrownianReal (), h ()⟩

end ProbabilityTheory.Locally
