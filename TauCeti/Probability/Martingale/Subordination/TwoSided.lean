/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Subordination.Basic
public import TauCeti.Probability.Martingale.Subordination.Truncation
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Integer-time Hilbert-space differential subordination

If the backward Lᵖ limits of two Hilbert-valued martingales have ordered norms and
each jump of the second path is dominated by the corresponding jump of the first,
their terminal Lᵖ seminorms compare with coefficient
`max p (Real.conjExponent p) - 1`. The measure may be infinite and the Hilbert spaces
may differ. Only the dominating terminal value is assumed to belong to Lᵖ.

At a lower cutoff, clip the second path's initial value to the ball with radius
given by the first path, retaining every later increment. Finite-interval
differential subordination gives a uniform bound for these clipped paths. The
backward convergence makes their terminal clipping error tend to zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–347, with the corrected jump comparison in the authors' errata.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
-/

public section

open Filter MeasureTheory Order
open scoped ENNReal Topology

namespace TauCeti.MartingaleOnCover

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {f : ℤ → Ω → H} {g : ℤ → Ω → K}

/-- A clipped finite-cutoff path satisfies the sharp Hilbert subordination bound
whenever its later jumps are subordinate. There is no comparison assumption on the
original initial values. -/
theorem eLpNorm_subordinationCutoff_le
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    {a n : ℤ} (han : a ≤ n) {p : ℝ} (hp : 1 < p)
    (hfn : MemLp (f n) (.ofReal p) μ)
    (hsub : ∀ j, a < j → j ≤ n →
      ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ ≤ ‖f j ω - f (j - 1) ω‖) :
    eLpNorm (TauCeti.subordinationCutoff f g a n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  have h := (hf.comp (monotone_const.max monotone_id)).eLpNorm_le_of_differential_subordination
    (hg.subordinationCutoff hf.stronglyAdapted a) han hp
    (by simpa only [id_eq, max_eq_right han] using hfn)
    (.of_forall fun ω ↦ by simpa only [id_eq, max_self] using
      norm_subordinationCutoff_le f g (a := a) (j := a) le_rfl ω) ?_
  · simpa only [id_eq, max_eq_right han] using h
  · intro j haj hjn
    have hajs : a ≤ j + 1 := by omega
    filter_upwards [hsub (j + 1) (by omega) (by simpa using hjn)] with ω hω
    rw [subordinationCutoff_sub f g haj (by simpa using hajs)]
    simpa only [id_eq, succ_eq_add_one, max_eq_right haj, max_eq_right hajs,
      add_sub_cancel_right] using hω

/-- **Integer-time differential subordination.** Ordered norms of the backward Lᵖ
limits and domination of every jump through `n` imply the terminal estimate with
coefficient `max p (Real.conjExponent p) - 1`. Only `f n` is assumed in Lᵖ; no
finite lower cutoff, global integrability or sigma-finiteness of the tail is needed
when the backward limits and their Lᵖ convergence are supplied. -/
theorem eLpNorm_le_of_differential_subordination_int
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    {n : ℤ} {p : ℝ} (hp : 1 < p) (hfn : MemLp (f n) (.ofReal p) μ)
    {u : Ω → H} {v : Ω → K}
    (hu : Tendsto (fun a ↦ eLpNorm (f a - u) (.ofReal p) μ) atBot (𝓝 0))
    (hv : Tendsto (fun a ↦ eLpNorm (g a - v) (.ofReal p) μ) atBot (𝓝 0))
    (h₀ : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ ‖u ω‖)
    (hsub : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ ≤ ‖f j ω - f (j - 1) ω‖) :
    eLpNorm (g n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  obtain ⟨a, ha⟩ := (hu.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hum : AEStronglyMeasurable u μ := by
    simpa only [sub_sub_cancel] using
      (((hf.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable.sub
        (aestronglyMeasurable_of_eLpNorm_lt_top ha))
  obtain ⟨b, hb⟩ := (hv.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hvm : AEStronglyMeasurable v μ := by
    simpa only [sub_sub_cancel] using
      (((hg.stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable.sub
        (aestronglyMeasurable_of_eLpNorm_lt_top hb))
  have hcut := TauCeti.tendsto_eLpNorm_sub_subordinationCutoff hum hvm h₀
    (ENNReal.one_le_ofReal.mpr hp.le) hu hv n
  have hnorm := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0) hcut
  simp only [sub_zero] at hnorm
  exact le_of_tendsto hnorm ((eventually_le_atBot n).mono fun a ha ↦
    hf.eLpNorm_subordinationCutoff_le hg ha hp hfn (fun j _ hj ↦ hsub j hj))

end TauCeti.MartingaleOnCover
