/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.CharFun
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Independence.Process.ConvergenceInDistribution
import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Limits of Lévy processes

A process `Y` whose finite-dimensional laws are limits of those of Lévy processes in law `X i` is
again a Lévy process in law. Independence and stationarity of the increments pass to the limit.
Continuity in probability also holds, although it is not assumed of `Y` and the convergence is not
uniform in time: the law of `X i 1` is infinitely divisible, so the characteristic function of the
limit law has no zeros, the distinguished logarithms converge, and
`E exp (i u Y t) = exp (t L u)` with `L` the distinguished logarithm of the characteristic function
of `Y 1`. This tends to `1` as `t → 0`. The index filter need not be countably generated: the space
of laws on `ℝ` is metrizable, so sequences of indices suffice.

Conversely, if `Y` is known to be a Lévy process in law, then the finite-dimensional laws of the
`X i` converge to those of `Y` as soon as the laws at time `1` do, again by the convergence of the
distinguished logarithms.

If moreover almost every path of `X i` converges locally uniformly to that of `Y`, and the paths of
the `X i` are almost surely càdlàg, then so are those of `Y`, which is then a Lévy process. This is
how the compensated sum of the small jumps of a Lévy process, a limit of processes with finitely
many jumps on bounded intervals, and the continuous part that remains after removing all jumps are
seen to be Lévy processes.

## Main results

* `TauCeti.IsLevyProcessInLaw.of_tendstoInDistribution`: limits of finite-dimensional laws.
* `TauCeti.IsLevyProcessInLaw.tendstoInDistribution_finset`: convergence of the finite-dimensional
  laws from convergence of the laws at time `1`.
* `TauCeti.IsLevyProcessInLaw.of_tendstoInMeasure`: limits in probability at every time.
* `TauCeti.IsLevyProcess.of_ae_tendstoLocallyUniformly`: almost sure locally uniform limits.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, §7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} [l.NeBot]

section Distribution

variable {Ω : ι → Type*} {Ω' : Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ i, ℝ≥0 → Ω i → ℝ} {Y : ℝ≥0 → Ω' → ℝ}

omit [l.NeBot] in
/-- If the laws at time `1` of the Lévy processes in law `X i` converge to a law `ν` whose
characteristic function has no zeros, then their characteristic functions at every time converge,
because the distinguished logarithms do. -/
private theorem tendsto_charFun_map_of_tendsto (hX : ∀ i, IsLevyProcessInLaw (X i) (P i))
    {ν : ProbabilityMeasure ℝ} (hν : ∀ u, charFun (ν : Measure ℝ) u ≠ 0)
    (h : Tendsto (fun i ↦ ((P i).map (X i 1)).toProbabilityMeasure) l (𝓝 ν)) (t : ℝ≥0) (u : ℝ) :
    Tendsto (fun i ↦ charFun ((P i).map (X i t)) u) l
      (𝓝 (cexp (t * distLog (charFun (ν : Measure ℝ)) u))) := by
  have hlog := tendstoLocallyUniformly_distLog (fun i ↦ continuous_charFun_of_opensMeasurableSpace)
    (fun i ↦ by simp) (fun i ↦ (hX i).charFun_map_ne_zero 1) hν (tendstoLocallyUniformly_charFun h)
  simpa only [(hX _).charFun_map_eq_cexp_mul_distLog t u] using
    ((hlog.tendsto_at u).const_mul (t : ℂ)).cexp

/-- The law at time `1` determines the characteristic functions of a limit of Lévy processes in law
at every time, as it does for a Lévy process in law. -/
private theorem charFun_map_eq_of_tendstoInDistribution
    (hX : ∀ i, IsLevyProcessInLaw (X i) (P i))
    (h : ∀ t, TendstoInDistribution (fun i ↦ X i t) l (Y t) P Q) (t : ℝ≥0) (u : ℝ) :
    charFun (Q.map (Y t)) u = cexp (t * distLog (charFun (Q.map (Y 1))) u) := by
  -- The space of laws is metrizable, so a sequence of indices suffices for the times `1` and `t`,
  -- even if `l` is not countably generated.
  let F (i : ι) :=
    (((P i).map (X i 1)).toProbabilityMeasure, ((P i).map (X i t)).toProbabilityMeasure)
  let y := ((Q.map (Y 1)).toProbabilityMeasure, (Q.map (Y t)).toProbabilityMeasure)
  have hF : Tendsto F l (𝓝 y) := (h 1).tendsto.prodMk_nhds (h t).tendsto
  have : (comap F (𝓝 y)).NeBot := .mono ‹_› hF.le_comap
  obtain ⟨n, hn⟩ := (comap F (𝓝 y)).exists_seq_tendsto
  have hseq := tendsto_comap.comp hn
  have h1 := (continuous_fst.tendsto y).comp hseq
  have ht : TendstoInDistribution (fun k ↦ X (n k) t) atTop (Y t) (fun k ↦ P (n k)) Q :=
    ⟨fun k ↦ (h t).forall_aemeasurable _, (h t).aemeasurable_limit,
      (continuous_snd.tendsto y).comp hseq⟩
  exact tendsto_nhds_unique (ht.tendsto_charFun u) <| tendsto_charFun_map_of_tendsto
    (fun k ↦ hX (n k))
    (charFun_ne_zero_of_tendsto h1 fun k ↦ (hX (n k)).isInfinitelyDivisible_map 1) h1 t u

/-- The increments of a limit of Lévy processes in law are stationary. -/
private theorem map_sub_eq_of_tendstoInDistribution (hX : ∀ i, IsLevyProcessInLaw (X i) (P i))
    (h : ∀ I : Finset ℝ≥0,
      TendstoInDistribution (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P Q)
    {s t : ℝ≥0} (hst : s ≤ t) : Q.map (fun ω ↦ Y t ω - Y s ω) = Q.map (Y (t - s)) := by
  have hsub : TendstoInDistribution (fun i ω ↦ X i t ω - X i s ω) l (fun ω ↦ Y t ω - Y s ω) P Q :=
    (h {s, t}).continuous_comp
      (g := fun x : ({s, t} : Finset ℝ≥0) → ℝ ↦ x ⟨t, by simp⟩ - x ⟨s, by simp⟩) (by fun_prop)
  have heval : TendstoInDistribution (fun i ↦ X i (t - s)) l (Y (t - s)) P Q :=
    (h {t - s}).continuous_comp
      (g := fun x : ({t - s} : Finset ℝ≥0) → ℝ ↦ x ⟨t - s, by simp⟩) (by fun_prop)
  have hlaw (i : ι) : (P i).map (fun ω ↦ X i t ω - X i s ω) = (P i).map (X i (t - s)) := by
    simpa [Pi.sub_def, add_tsub_cancel_of_le hst] using (hX i).map_eval_add_sub s (t - s)
  exact tendstoInDistribution_unique (fun i ↦ X i (t - s))
    (hsub.congr_map heval.forall_aemeasurable hsub.aemeasurable_limit (.of_forall hlaw) rfl) heval

/-- **Limits of Lévy processes in law.** If the finite-dimensional laws of the Lévy processes in
law `X i` converge to those of a process `Y` with measurable coordinates, then `Y` is a Lévy process
in law. In particular `Y` is continuous in probability, which is not assumed. The processes may live
on different probability spaces. -/
theorem IsLevyProcessInLaw.of_tendstoInDistribution (hX : ∀ i, IsLevyProcessInLaw (X i) (P i))
    (hY : ∀ t, Measurable (Y t))
    (h : ∀ I : Finset ℝ≥0,
      TendstoInDistribution (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P Q) :
    IsLevyProcessInLaw Y Q where
  measurable := hY
  ae_eval_zero := by
    have h0 := (h {0}).ae_mem_of_isClosed (s := {x | x ⟨0, by simp⟩ = 0})
      (isClosed_eq (by fun_prop) continuous_const) (.of_forall fun i ↦ (hX i).ae_eval_zero)
    exact h0
  hasIndepIncrements := .of_tendstoInDistribution (fun i ↦ (hX i).hasIndepIncrements) h
  identDistrib_eval_add_sub s t := ⟨by fun_prop, (hY t).aemeasurable, by
    simpa using map_sub_eq_of_tendstoInDistribution hX h (le_self_add : s ≤ s + t)⟩
  tendstoInMeasure := by
    have heval (t : ℝ≥0) : TendstoInDistribution (fun i ↦ X i t) l (Y t) P Q :=
      (h {t}).continuous_comp (g := fun x : ({t} : Finset ℝ≥0) → ℝ ↦ x ⟨t, by simp⟩) (by fun_prop)
    refine tendstoInMeasure_of_charFun_map_sub
      (φ := fun t u ↦ cexp (t * distLog (charFun (Q.map (Y 1))) u))
      (fun t ↦ (hY t).aemeasurable) (fun s t hst ↦ ?_) fun u ↦ ?_
    · rw [map_sub_eq_of_tendstoInDistribution hX h hst]
      exact funext (charFun_map_eq_of_tendstoInDistribution hX heval (t - s))
    · simpa using (by fun_prop : Continuous fun t : ℝ≥0 ↦
        cexp (t * distLog (charFun (Q.map (Y 1))) u)).tendsto 0

omit [l.NeBot] in
/-- **Convergence of the finite-dimensional laws of Lévy processes.** If the laws at time `1` of the
Lévy processes in law `X i` converge to that of a Lévy process in law `Y`, then so do all their
finite-dimensional laws. The processes may live on different probability spaces. -/
theorem IsLevyProcessInLaw.tendstoInDistribution_finset (hX : ∀ i, IsLevyProcessInLaw (X i) (P i))
    (hY : IsLevyProcessInLaw Y Q) (h : TendstoInDistribution (fun i ↦ X i 1) l (Y 1) P Q)
    (I : Finset ℝ≥0) :
    TendstoInDistribution (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P Q := by
  have heval (t : ℝ≥0) : TendstoInDistribution (fun i ↦ X i t) l (Y t) P Q := by
    refine ⟨fun i ↦ (hX i).aemeasurable t, hY.aemeasurable t, ?_⟩
    -- The space of laws is metrizable, so sequences of indices suffice, even if `l` is not
    -- countably generated.
    let F (i : ι) := ((P i).map (X i 1)).toProbabilityMeasure
    refine Tendsto.mono_left (tendsto_of_seq_tendsto fun n hn ↦ ?_) h.tendsto.le_comap
    have h1 : Tendsto (F ∘ n) atTop (𝓝 (Q.map (Y 1)).toProbabilityMeasure) :=
      tendsto_comap.comp hn
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
    simpa [hY.charFun_map_eq_cexp_mul_distLog t u] using
      tendsto_charFun_map_of_tendsto (ν := (Q.map (Y 1)).toProbabilityMeasure)
        (fun k ↦ hX (n k)) (hY.charFun_map_ne_zero 1) h1 t u
  refine HasIndepIncrements.tendstoInDistribution_finset (fun i ↦ (hX i).hasIndepIncrements)
    hY.hasIndepIncrements (fun i ↦ (hX i).ae_eval_zero) hY.ae_eval_zero (fun s t hst ↦ ?_) I
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  exact (heval r).congr_map (fun i ↦ ((hX i).aemeasurable _).sub ((hX i).aemeasurable s))
    ((hY.aemeasurable _).sub (hY.aemeasurable s))
    (.of_forall fun i ↦ ((hX i).map_eval_add_sub s r).symm) (hY.map_eval_add_sub s r).symm

end Distribution

section Measure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℝ≥0 → Ω → ℝ}
  {Y : ℝ≥0 → Ω → ℝ}

/-- **Limits in probability of Lévy processes in law.** If the Lévy processes in law `X i` converge
in probability to `Y` at every time, and `Y` has measurable coordinates, then `Y` is a Lévy process
in law. -/
theorem IsLevyProcessInLaw.of_tendstoInMeasure (hX : ∀ i, IsLevyProcessInLaw (X i) P)
    (hY : ∀ t, Measurable (Y t)) (h : ∀ t, TendstoInMeasure P (fun i ↦ X i t) l (Y t)) :
    IsLevyProcessInLaw Y P := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have := (hX i₀).isProbabilityMeasure
  refine .of_tendstoInDistribution (l := l) hX hY fun I ↦ ?_
  have hconst : TendstoInDistribution (fun (_ : ι) ω (t : I) ↦ Y t ω) l (fun ω (t : I) ↦ Y t ω)
      (fun _ ↦ P) P := tendstoInDistribution_const (.of_eval fun t ↦ (hY t).aemeasurable)
  refine hconst.of_tendstoInProbability_dist (fun i ↦ .of_eval fun t ↦ (hX i).aemeasurable t)
    (tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_)
  simpa using tendstoInMeasure_iff_dist.1 (TendstoInMeasure.pi fun t : I ↦ h t) ε hε

/-- **Locally uniform limits of Lévy processes.** If almost every path of the Lévy processes `X i`
converges to that of `Y`, uniformly near every time, and `Y` has measurable coordinates, then `Y` is
a Lévy process. The uniformity makes the paths of `Y` càdlàg. -/
theorem IsLevyProcess.of_ae_tendstoLocallyUniformly [l.IsCountablyGenerated]
    (hX : ∀ i, IsLevyProcess (X i) P) (hY : ∀ t, Measurable (Y t))
    (h : ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun i t ↦ X i t ω) (fun t ↦ Y t ω) l) :
    IsLevyProcess Y P where
  toIsLevyProcessInLaw := by
    obtain ⟨i₀⟩ := l.nonempty_of_neBot
    have := (hX i₀).isProbabilityMeasure
    refine .of_tendstoInDistribution (fun i ↦ (hX i).toIsLevyProcessInLaw) hY fun I ↦
      tendstoInDistribution_of_ae_tendsto (l := l) (fun i ↦ .of_eval fun t ↦ (hX i).aemeasurable t)
        (.of_eval fun t ↦ (hY t).aemeasurable) ?_
    filter_upwards [h] with ω hω
    exact tendsto_pi_nhds.2 fun t ↦ hω.tendsto_at t
  ae_isCadlag := by
    obtain ⟨n, hn⟩ := l.exists_seq_tendsto
    filter_upwards [h, ae_all_iff.2 fun k ↦ (hX (n k)).ae_isCadlag] with ω hω hc
    exact (hω.comp_tendsto hn).isCadlag (.of_forall hc)

end Measure

end TauCeti
