/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.LargeJumpSum
public import TauCeti.Probability.LevyProcesses.ShellSum
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.LevyProcesses.CompensatedSmallJumps
import TauCeti.Probability.LevyProcesses.Limit
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# Lévy processes from a Brownian motion and a Poisson random measure

Let `T = (b, σ², ν)` be a Lévy–Khintchine triplet, `N` a Poisson random measure on `ℝ≥0 × ℝ` of
intensity `ds ⊗ ν(dr)`, and `B` a standard Brownian motion independent of `N`. The Lévy–Itô
synthesis assembles a Lévy process with triplet `T` from the independent parts `b t + σ B_t`, the
large-jump sum `L_t = ∫_{(0,t] × {|r| > 1}} r N(ds, dr)` and the compensated sum `M_t` of the marks
of size at most `1`.

This file proves that `Y_t = b t + σ B_t + M_t + L_t` is a Lévy process and that the law of `Y_1`
has the triplet `T`. The integral defining `M` need not converge absolutely, so `M` is only an
almost sure locally uniform limit of the compensated sums over the marks with
`(n + 1)⁻¹ < |r| ≤ 1`. Both facts about `M`, that it is a Lévy process and the characteristic
function of `M_1`, pass to this limit. The summands of `Y` are independent: `B` does not depend on
`N`, and `M` and `L` are built from the points of `N` with marks in the disjoint sets `{|r| ≤ 1}`
and `{|r| > 1}`.

The process `b t + σ B_t + L_t` without the small jumps is treated on the way. It is a Lévy process
with triplet `(b, σ², ν|_{|r| > 1})`; no moment of the large jumps is needed.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_drift_add_brownian_add_jumps`:
  `b t + σ B_t + M_t + L_t` is a Lévy process.
* `TauCeti.Probability.IsPoissonRandomMeasure.hasLevyTriplet_map_drift_add_brownian_add_jumps`:
  its law at time `1` has the triplet `(b, σ², ν)`.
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

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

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

/-- If `Z` is independent of the Poisson random measure `N`, then the path of the large-jump sum of
`N` and `Z` are jointly independent of the path of the compensated sum of the small marks of `N`. -/
private theorem indepFun_largeJumpSum_prodMk_compensatedSmallJumps {β : Type*} [MeasurableSpace β]
    {Λ : Measure (ℝ≥0 × ℝ)} (hN : IsPoissonRandomMeasure P N Λ) {Z : Ω → β}
    (hZ : AEMeasurable Z P) (hZN : IndepFun Z N P) (ν : Measure ℝ) :
    IndepFun (fun ω ↦ ((fun t ↦ largeJumpSum N t ω), Z ω))
      (fun ω t ↦ compensatedSmallJumps N ν t ω) P := by
  have := hN.isProbabilityMeasure
  have hS : MeasurableSet ((univ : Set ℝ≥0) ×ˢ {r : ℝ | |r| ≤ 1}) :=
    MeasurableSet.univ.prod (measurableSet_le measurable_norm measurable_const)
  have hL : MeasurableSet ((univ : Set ℝ≥0) ×ˢ {r : ℝ | 1 < |r|}) :=
    MeasurableSet.univ.prod (measurableSet_lt measurable_const measurable_norm)
  have hd : Disjoint {r : ℝ | 1 < |r|} {r : ℝ | |r| ≤ 1} :=
    disjoint_left.2 fun _ h₁ h₂ ↦ (mem_ofPred.1 h₁).not_ge (mem_ofPred.1 h₂)
  have hr {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) := Measure.measurable_restrict hA
  -- `N` on the large marks and `Z` are together independent of `N` on the small marks.
  have hind := (hN.indepFun_restrict hL hS (hd.set_prod_right univ univ)).prodMk_left
    (hZN.comp measurable_id ((hr hL).prodMk (hr hS))) ((hr hL).comp hN.measurable).aemeasurable hZ
    ((hr hS).comp hN.measurable).aemeasurable
  simp only [compensatedSmallJumps_eq_restrict (N := N), largeJumpSum_eq_restrict (N := N)]
  exact hind.comp
    ((Measurable.of_eval fun t ↦ measurable_largeJumpSum measurable_id t).prodMap measurable_id)
    (Measurable.of_eval fun t ↦ measurable_compensatedSmallJumps measurable_id ν t)

/-- **The small and the large jumps are independent.** For a Poisson random measure `N` on
`ℝ≥0 × ℝ`, of any intensity, the path of the compensated sum `M` of its marks of size at most `1`
is independent of the path of the sum `L` of its marks of size larger than `1`. -/
theorem IsPoissonRandomMeasure.indepFun_compensatedSmallJumps_largeJumpSum
    {Λ : Measure (ℝ≥0 × ℝ)} (hN : IsPoissonRandomMeasure P N Λ) (ν : Measure ℝ) :
    IndepFun (fun ω t ↦ compensatedSmallJumps N ν t ω) (fun ω t ↦ largeJumpSum N t ω) P := by
  have := hN.isProbabilityMeasure
  exact ((indepFun_largeJumpSum_prodMk_compensatedSmallJumps hN (Z := fun _ ↦ ())
    aemeasurable_const (indepFun_const_left () N) ν).comp measurable_fst measurable_id).symm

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

/-! ### Adding the compensated small jumps -/

/-- A Lévy measure integrates `r²` over `{r | |r| ≤ 1}`. -/
private theorem setLIntegral_sq_levyMeasure_lt_top :
    ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂T.levyMeasure < ∞ := by
  have hm : MeasurableSet {r : ℝ | |r| ≤ 1} := measurableSet_le measurable_norm measurable_const
  refine ((setLIntegral_mono' hm fun r hr ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)).trans_lt T.lintegral_min_lt_top
  rw [min_eq_right ((sq_le_one_iff_abs_le_one r).2 hr)]

/-- The exponent of a triplet is that of the triplet with its Lévy measure restricted to the jumps
larger than `1`, plus the fully compensated integral over the jumps of size at most `1`. -/
private theorem exponent_restrict_one_lt_abs_add (T : LevyTriplet) (u : ℝ) :
    (T.restrict {r : ℝ | 1 < |r|}).exponent u +
      ∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I) ∂T.levyMeasure =
        T.exponent u := by
  have hm : MeasurableSet {r : ℝ | |r| ≤ 1} := measurableSet_le measurable_norm measurable_const
  have hc : {r : ℝ | |r| ≤ 1}ᶜ = {r : ℝ | 1 < |r|} := by ext; simp
  have hs : ∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I)
      ∂T.levyMeasure = ∫ r in {r : ℝ | |r| ≤ 1}, levyIntegrand u r ∂T.levyMeasure :=
    setIntegral_congr_fun hm fun r hr ↦ by
      simp [levyIntegrand_def, Real.truncate_of_abs_le hr]
  rw [hs, LevyTriplet.exponent_def, LevyTriplet.exponent_def, LevyTriplet.restrict_drift,
    LevyTriplet.restrict_gaussVar, LevyTriplet.restrict_levyMeasure, ← hc,
    ← integral_add_compl hm (T.integrable_levyIntegrand u)]
  ring

/-- **The Lévy–Itô synthesis.** Let `T = (b, σ², ν)` be a triplet, `N` a Poisson random measure of
intensity `ds ⊗ ν` and `B` a Brownian motion with measurable coordinates whose path is independent
of `N`. Then `b t + σ B_t + M_t + L_t` is a Lévy process, where `M` is the compensated sum of the
marks of `N` of size at most `1` and `L` is the sum of its marks of size larger than `1`. -/
theorem IsPoissonRandomMeasure.isLevyProcess_drift_add_brownian_add_jumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure)) (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBN : IndepFun (fun ω t ↦ B t ω) N P) :
    IsLevyProcess (fun t ω ↦ T.drift * t + √(T.gaussVar : ℝ) * B t ω +
      compensatedSmallJumps N T.levyMeasure t ω + largeJumpSum N t ω) P := by
  have hν := setLIntegral_sq_levyMeasure_lt_top (T := T)
  -- The compensated small jumps are a locally uniform limit of Lévy processes.
  have hM : IsLevyProcess (compensatedSmallJumps N T.levyMeasure) P :=
    .of_ae_tendstoLocallyUniformly
      (fun n ↦ hN.isLevyProcess_compensatedShellSum (measure_smallJumpShell_lt_top hν n))
      (measurable_compensatedSmallJumps hN.measurable _)
      ((hN.ae_tendstoUniformlyOn_compensatedShellSum hν).mono fun _ h ↦
        tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic h)
  have hφ : Measurable fun (x : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : ℝ≥0) ↦
      T.drift * t + √(T.gaussVar : ℝ) * x.2 t + x.1 t := by fun_prop
  have hind := (indepFun_largeJumpSum_prodMk_compensatedSmallJumps hN
    (Measurable.of_eval hBm).aemeasurable hBN T.levyMeasure).comp hφ measurable_id
  convert (hN.isLevyProcess_drift_add_brownian_add_largeJumpSum hB hBm hBN).add hM hind using 3
  exact add_right_comm _ _ _

/-- **The triplet of the Lévy–Itô synthesis.** Let `T = (b, σ², ν)` be a triplet, `N` a Poisson
random measure of intensity `ds ⊗ ν` and `B` a pre-Brownian motion whose path is independent of
`N`. Then the law at time `1` of `b t + σ B_t + M_t + L_t` has the triplet `T`, where `M` is the
compensated sum of the marks of `N` of size at most `1` and `L` is the sum of its marks of size
larger than `1`. -/
theorem IsPoissonRandomMeasure.hasLevyTriplet_map_drift_add_brownian_add_jumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure)) (hB : IsPreBrownianReal B P)
    (hBN : IndepFun (fun ω t ↦ B t ω) N P) :
    HasLevyTriplet (P.map fun ω ↦ T.drift + √(T.gaussVar : ℝ) * B 1 ω +
      compensatedSmallJumps N T.levyMeasure 1 ω + largeJumpSum N 1 ω) T := by
  have := hN.isProbabilityMeasure
  have hν := setLIntegral_sq_levyMeasure_lt_top (T := T)
  have hMm := measurable_compensatedSmallJumps hN.measurable T.levyMeasure 1
  have hLm := measurable_largeJumpSum hN.measurable 1
  have hB1 := hB.aemeasurable 1
  have hφ : Measurable fun x : (ℝ≥0 → ℝ) × ℝ ↦
      T.drift + √(T.gaussVar : ℝ) * x.2 + x.1 1 := by fun_prop
  have hind : IndepFun (fun ω ↦ T.drift + √(T.gaussVar : ℝ) * B 1 ω + largeJumpSum N 1 ω)
      (compensatedSmallJumps N T.levyMeasure 1) P :=
    (indepFun_largeJumpSum_prodMk_compensatedSmallJumps hN hB1
      (hBN.comp (measurable_pi_apply 1) measurable_id) T.levyMeasure).comp hφ
      (measurable_pi_apply 1)
  refine hasLevyTriplet_iff.2 fun u ↦ ?_
  -- The characteristic function of the compensated small jumps is the limit of those of the shells.
  have hM : charFun (P.map (compensatedSmallJumps N T.levyMeasure 1)) u =
      cexp (∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I)
        ∂T.levyMeasure) := by
    have hlim := tendstoInDistribution_of_ae_tendsto (l := atTop)
      (fun n ↦ (measurable_compensatedShellSum hN.measurable T.levyMeasure n 1).aemeasurable)
      hMm.aemeasurable ((hN.ae_tendstoUniformlyOn_compensatedShellSum hν).mono fun _ h ↦
        (h 1).tendsto_at self_mem_Iic)
    simpa using tendsto_nhds_unique (hlim.tendsto_charFun u)
      (hN.tendsto_charFun_map_compensatedShellSum hν 1 u)
  simp only [add_right_comm _ (compensatedSmallJumps N T.levyMeasure 1 _)]
  rw [IndepFun.charFun_map_fun_add_eq_mul (by fun_prop) hMm.aemeasurable hind, Pi.mul_apply, hM,
    (hN.hasLevyTriplet_map_drift_add_brownian_add_largeJumpSum hB hBN).charFun_eq,
    ← Complex.exp_add, exponent_restrict_one_lt_abs_add]

end Synthesis

end TauCeti.Probability
