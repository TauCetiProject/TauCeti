/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.LargeJumpSum
public import TauCeti.Probability.LevyProcesses.ShellSum
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Lévy processes from a Brownian motion and a Poisson random measure

Let `T = (b, σ², ν)` be a Lévy–Khintchine triplet, `N` a Poisson random measure on `ℝ≥0 × ℝ` of
intensity `ds ⊗ ν(dr)`, and `B` a standard Brownian motion independent of `N`. The Lévy–Itô
synthesis assembles a Lévy process with triplet `T` from the independent parts `b t + σ B_t`, the
large-jump sum `L_t = ∫_{(0,t] × {|r| > 1}} r N(ds, dr)` and the compensated sum `M_t` of the marks
of size at most `1`.

This file proves two facts about these parts. The process `b t + σ B_t + L_t` is a Lévy process,
with triplet `(b, σ², ν|_{|r| > 1})`; no moment of the large jumps is needed. And `M` and `L` have
independent paths, since they are built from the points of `N` with marks in the disjoint sets
`{|r| ≤ 1}` and `{|r| > 1}`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_drift_add_brownian_add_largeJumpSum`:
  `b t + σ B_t + L_t` is a Lévy process.
* `IsPoissonRandomMeasure.hasLevyTriplet_map_drift_add_brownian_add_largeJumpSum`:
  its law at time `1` has the triplet `(b, σ², ν|_{|r| > 1})`.
* `TauCeti.Probability.IsPoissonRandomMeasure.indepFun_compensatedSmallJumps_largeJumpSum`: the
  paths of `M` and `L` are independent.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, Theorem 7.5.
* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by
  P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Section 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}

/-! ### Independence of the small and the large jumps -/

/-- The large-jump sum of a random measure depends only on its points with marks in
`{r | 1 < |r|}`. -/
private theorem largeJumpSum_eq_restrict (t : ℝ≥0) (ω : Ω) :
    largeJumpSum N t ω = largeJumpSum id t ((N ω).restrict (univ ×ˢ {r : ℝ | 1 < |r|})) := by
  have hB : MeasurableSet {r : ℝ | 1 < |r|} := measurableSet_lt measurable_const measurable_norm
  rw [largeJumpSum_def, largeJumpSum_def, id_eq,
    Measure.restrict_restrict (measurableSet_Ioc.prod hB), prod_inter_prod, inter_univ, inter_self]

/-- The compensated sum of the small marks of a random measure depends only on its points with
marks in `{r | |r| ≤ 1}`. -/
private theorem compensatedSmallJumps_eq_restrict (ν : Measure ℝ) (t : ℝ≥0) (ω : Ω) :
    compensatedSmallJumps N ν t ω =
      compensatedSmallJumps id ν t ((N ω).restrict (univ ×ˢ {r : ℝ | |r| ≤ 1})) := by
  have h (n : ℕ) : compensatedShellSum N ν n t ω =
      compensatedShellSum id ν n t ((N ω).restrict (univ ×ˢ {r : ℝ | |r| ≤ 1})) := by
    rw [compensatedShellSum_def, compensatedShellSum_def, id_eq, Measure.restrict_restrict
      (measurableSet_Ioc.prod (measurableSet_smallJumpShell n)), prod_inter_prod, inter_univ,
      inter_eq_left.2 (smallJumpShell_subset n)]
  by_cases hc : ∃ c, Tendsto (fun n ↦ compensatedShellSum N ν n t ω) atTop (𝓝 c)
  · obtain ⟨c, hc⟩ := hc
    rw [compensatedSmallJumps_eq_of_tendsto hc,
      compensatedSmallJumps_eq_of_tendsto (hc.congr h)]
  · rw [compensatedSmallJumps_eq_zero_of_not_exists_tendsto hc,
      compensatedSmallJumps_eq_zero_of_not_exists_tendsto (by simpa only [h] using hc)]

/-- **The small and the large jumps are independent.** For a Poisson random measure `N` on
`ℝ≥0 × ℝ`, of any intensity, the path of the compensated sum `M` of its marks of size at most `1`
is independent of the path of the sum `L` of its marks of size larger than `1`. -/
theorem IsPoissonRandomMeasure.indepFun_compensatedSmallJumps_largeJumpSum
    {Λ : Measure (ℝ≥0 × ℝ)} (hN : IsPoissonRandomMeasure P N Λ) (ν : Measure ℝ) :
    IndepFun (fun ω t ↦ compensatedSmallJumps N ν t ω) (fun ω t ↦ largeJumpSum N t ω) P := by
  have hd : Disjoint {r : ℝ | |r| ≤ 1} {r : ℝ | 1 < |r|} :=
    disjoint_left.2 fun _ h₁ h₂ ↦ (mem_ofPred.1 h₂).not_ge (mem_ofPred.1 h₁)
  simp only [compensatedSmallJumps_eq_restrict (N := N), largeJumpSum_eq_restrict (N := N)]
  exact (hN.indepFun_restrict
      (MeasurableSet.univ.prod (measurableSet_le measurable_norm measurable_const))
      (MeasurableSet.univ.prod (measurableSet_lt measurable_const measurable_norm))
      (hd.set_prod_right univ univ)).comp
    (Measurable.of_eval fun t ↦ measurable_compensatedSmallJumps measurable_id ν t)
    (Measurable.of_eval fun t ↦ measurable_largeJumpSum measurable_id t)

/-! ### Drift, Brownian motion and large jumps -/

section Synthesis

variable {T : LevyTriplet} {B : ℝ≥0 → Ω → ℝ}

/-- The path of `b t + σ B_t` is independent of the path of the large-jump sum of `N` when the path
of `B` is independent of `N`. -/
private theorem indepFun_drift_add_brownian_largeJumpSum
    (hBN : IndepFun (fun ω t ↦ B t ω) N P) (b σ : ℝ) :
    IndepFun (fun ω (t : ℝ≥0) ↦ b * t + σ * B t ω) (fun ω t ↦ largeJumpSum N t ω) P := by
  have hφ : Measurable fun (x : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ b * t + σ * x t := by fun_prop
  have hψ : Measurable fun (μ : Measure (ℝ≥0 × ℝ)) t ↦ largeJumpSum id t μ :=
    Measurable.of_eval fun t ↦ measurable_largeJumpSum measurable_id t
  simpa only [Function.comp_def, largeJumpSum_def, id_eq] using hBN.comp hφ hψ

/-- **Drift, Brownian motion and large jumps make a Lévy process.** Let `T = (b, σ², ν)` be a
triplet, `N` a Poisson random measure of intensity `ds ⊗ ν` and `B` a Brownian motion with
measurable coordinates whose path is independent of `N`. Then `b t + σ B_t + L_t` is a Lévy process,
where `L` is the sum of the marks of `N` of size larger than `1`. -/
theorem IsPoissonRandomMeasure.isLevyProcess_drift_add_brownian_add_largeJumpSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure)) (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBN : IndepFun (fun ω t ↦ B t ω) N P) :
    IsLevyProcess (fun t ω ↦ T.drift * t + √(T.gaussVar : ℝ) * B t ω + largeJumpSum N t ω) P :=
  ((IsLevyProcess.of_isBrownianReal hB hBm).affine _ _).add
    (hN.isLevyProcess_largeJumpSum (T.measure_abs_gt_lt_top one_pos))
    (indepFun_drift_add_brownian_largeJumpSum hBN _ _)

/-- **The triplet of drift, Brownian motion and large jumps.** Let `T = (b, σ², ν)` be a triplet,
`N` a Poisson random measure of intensity `ds ⊗ ν` and `B` a pre-Brownian motion whose path is
independent of `N`. Then the law at time `1` of `b t + σ B_t + L_t` has the triplet
`(b, σ², ν|_{|r| > 1})`, where `L` is the sum of the marks of `N` of size larger than `1`. -/
theorem IsPoissonRandomMeasure.hasLevyTriplet_map_drift_add_brownian_add_largeJumpSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure)) (hB : IsPreBrownianReal B P)
    (hBN : IndepFun (fun ω t ↦ B t ω) N P) :
    HasLevyTriplet
      (P.map fun ω ↦ T.drift + √(T.gaussVar : ℝ) * B 1 ω + largeJumpSum N 1 ω)
      (T.restrict {r : ℝ | 1 < |r|}) := by
  have hfin : IsFiniteMeasure (T.levyMeasure.restrict {r : ℝ | 1 < |r|}) :=
    isFiniteMeasure_restrict.2 (T.measure_abs_gt_lt_top one_pos).ne
  have hfin' : IsFiniteMeasure (T.restrict {r : ℝ | 1 < |r|}).levyMeasure := by
    rwa [LevyTriplet.restrict_levyMeasure]
  -- The jumps larger than `1` are not truncated, so they add nothing to the drift.
  have htrunc : ∫ x in {r : ℝ | 1 < |r|}, Real.truncate 1 x ∂T.levyMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ Real.truncate_of_lt_abs hx
  have hT := (T.restrict {r : ℝ | 1 < |r|}).gaussian_add_compoundPoisson
  simp only [LevyTriplet.restrict_drift, LevyTriplet.restrict_gaussVar,
    LevyTriplet.restrict_levyMeasure, htrunc, sub_zero] at hT
  have hG : HasLevyTriplet (P.map fun ω ↦ T.drift + √(T.gaussVar : ℝ) * B 1 ω)
      (LevyTriplet.gaussian T.drift T.gaussVar) := by
    convert hB.hasLevyTriplet_map_const_add_const_mul T.drift √(T.gaussVar : ℝ) using 2
    ext
    simp
  have hL := hN.hasLevyTriplet_map_largeJumpSum 1
  rw [one_smul] at hL
  rw [← hT]
  refine hG.map_add hL (((hB.aemeasurable 1).const_mul _).const_add _)
    (measurable_largeJumpSum hN.measurable 1).aemeasurable ?_
  simpa only [Function.comp_def, NNReal.coe_one, mul_one] using
    (indepFun_drift_add_brownian_largeJumpSum hBN T.drift √(T.gaussVar : ℝ)).comp
      (measurable_pi_apply 1) (measurable_pi_apply 1)

end Synthesis

end TauCeti.Probability
