/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Probability.Process.MeanVariation.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Filter

/-!
# The direction of the conditional increments, and mean variation of good integrators

Let `Y` be a process with values in a real Hilbert space `H`, let `G` be a finite set of times and
write `s⁺ = G.gridNext s`. The *direction* of the conditional increment `E[Y s⁺ - Y s | 𝓕 s]` is the
functional `⟪u, ·⟫`, where `u` is the unit vector in the direction of this increment; for real
processes it is multiplication by its sign. The *direction process* takes the value
`1_{s < ρ} ⟪u, ·⟫` on `(s, s⁺]`. It is a simple process with values in the unit ball of the dual,
and the expectation of its elementary integral against `Y` is the mean variation of `Y` before the
stopping time `ρ`: the mean variation is attained by an elementary integral.

As a consequence, if the elementary integrals against a bounded process `Y` of the simple processes
with values in the unit ball of the dual are bounded in probability, then the mean variation of `Y`
along `G` is bounded before a stopping time that is infinite with high probability, by a bound that
does not depend on `G` (`exists_isStoppingTime_stoppedMeanVariation_le`). This is the step from
bounds in probability to bounds in mean in the proof of the Bichteler–Dellacherie theorem by
Beiglböck and Siorpaes.

## Main definitions

* `TauCeti.condIncrDir Y 𝓕 P G s`: the direction of `E[Y s⁺ - Y s | 𝓕 s]`, as a functional.
* `TauCeti.condIncrDirProcess Y P G hρ`: the direction process, restricted to the
  intervals `(s, s⁺]` with `s < ρ`.

## Main statements

* `TauCeti.integral_integral_condIncrDirProcess`: the direction process attains the mean variation.
* `TauCeti.exists_isStoppingTime_stoppedMeanVariation_le`: the mean variation of a bounded process
  whose elementary integrals are bounded in probability is bounded before a stopping time that is
  infinite with high probability (Beiglböck–Siorpaes, Lemma 4.1).

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/MeanVariation.lean` by Rémy Degenne, declarations
`condIncrDir`, `condIncrDirProcess` and `integral_integral_condIncrDirProcess`, and file
`BrownianMotion/BichtelerDellacherie/GoodIntegrator.lean` by Rémy Degenne, declaration
`exists_isStoppingTime_stoppedMeanVariation_le`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω H : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Y : ι → Ω → H} {𝓕 : Filtration ι mΩ}
  {P : Measure Ω} {G : Finset ι} {ρ : Ω → WithTop ι} {K : ℝ} {T : ι}

/-- The **direction of the conditional increment** `E[Y s⁺ - Y s | 𝓕 s]`, for `s⁺ = G.gridNext s`:
the functional `⟪u, ·⟫` for the unit vector `u` in the direction of the conditional increment, and
`0` where the conditional increment vanishes. -/
def condIncrDir (Y : ι → Ω → H) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (G : Finset ι) (s : ι)
    (ω : Ω) : H →L[ℝ] ℝ :=
  innerSL ℝ (NormedSpace.normalize (P[Y (G.gridNext s) - Y s | 𝓕 s] ω))

theorem condIncrDir_apply (s : ι) (ω : Ω) (x : H) :
    condIncrDir Y 𝓕 P G s ω x =
      ⟪NormedSpace.normalize (P[Y (G.gridNext s) - Y s | 𝓕 s] ω), x⟫_ℝ := by
  simp [condIncrDir]

/-- The direction of the conditional increment is known at time `s`. -/
theorem stronglyMeasurable_condIncrDir (s : ι) :
    StronglyMeasurable[𝓕 s] (condIncrDir Y 𝓕 P G s) := by
  -- the unit vector in the direction of `x` is `‖x‖⁻¹ • x`
  unfold condIncrDir NormedSpace.normalize
  exact (innerSL ℝ).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_condExp.norm.inv₀.smul stronglyMeasurable_condExp)

theorem norm_condIncrDir_le_one (s : ι) (ω : Ω) : ‖condIncrDir Y 𝓕 P G s ω‖ ≤ 1 := by
  rw [condIncrDir, innerSL_apply_norm]
  by_cases h : P[Y (G.gridNext s) - Y s | 𝓕 s] ω = 0
  · simp [h]
  · exact (NormedSpace.norm_normalize h).le

/-- The direction of the conditional increment maps the conditional increment to its norm. -/
@[simp]
theorem condIncrDir_apply_condExp (s : ι) (ω : Ω) :
    condIncrDir Y 𝓕 P G s ω (P[Y (G.gridNext s) - Y s | 𝓕 s] ω) =
      ‖P[Y (G.gridNext s) - Y s | 𝓕 s] ω‖ := by
  rw [condIncrDir_apply]
  nth_rw 2 [← NormedSpace.norm_smul_normalize (P[Y (G.gridNext s) - Y s | 𝓕 s] ω)]
  by_cases h : P[Y (G.gridNext s) - Y s | 𝓕 s] ω = 0
  · simp [h]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, NormedSpace.norm_normalize h, one_pow,
      mul_one]

/-- The first point `u` of `G` at which `S u` reaches `C₀` is a stopping time, if each `S u` is
known at time `u`. -/
private theorem isStoppingTime_min_filter_le {S : ι → Ω → ℝ} {C₀ : ℝ}
    (hS : ∀ u ∈ G, StronglyMeasurable[𝓕 u] (S u)) :
    IsStoppingTime 𝓕 fun ω ↦ {u ∈ G | C₀ ≤ S u ω}.min := by
  intro t
  have : {ω | {u ∈ G | C₀ ≤ S u ω}.min ≤ t} = ⋃ u ∈ {u ∈ G | u ≤ t}, {ω | C₀ ≤ S u ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.min_eq_inf_withTop,
      Finset.inf_le_iff (WithTop.coe_lt_top t), Finset.mem_filter, Set.mem_iUnion,
      WithTop.coe_le_coe, exists_prop]
    grind
  rw [this]
  refine Finset.measurableSet_biUnion _ fun u hu ↦ ?_
  obtain ⟨huG, hut⟩ := Finset.mem_filter.1 hu
  exact 𝓕.mono hut _ (stronglyMeasurable_const.measurableSet_le (hS u huG))

variable [OrderBot ι]

/-- The **direction process** of `Y` along `G`, restricted to the intervals `(s, G.gridNext s]` with
`s < ρ`: the simple process with value `1_{s < ρ} condIncrDir Y 𝓕 P G s` on `(s, G.gridNext s]` for
`s ∈ G`. It keeps its value after `ρ` until the next point of `G`. -/
def condIncrDirProcess (Y : ι → Ω → H) (P : Measure Ω) (G : Finset ι) (hρ : IsStoppingTime 𝓕 ρ) :
    SimpleProcess (H →L[ℝ] ℝ) 𝓕 :=
  .ofGrid G (fun s ↦ {ω | s < ρ ω}.indicator (condIncrDir Y 𝓕 P G s))
    (fun s _ ↦ (stronglyMeasurable_condIncrDir s).indicator (hρ.measurableSet_gt s))
    ⟨1, fun s _ ω ↦ (norm_indicator_le_norm_self _ _).trans (norm_condIncrDir_le_one s ω)⟩

/-- The direction process as a simple process on the finite set of times `G`. -/
theorem condIncrDirProcess_def (hρ : IsStoppingTime 𝓕 ρ) :
    condIncrDirProcess Y P G hρ =
      .ofGrid G (fun s ↦ {ω | s < ρ ω}.indicator (condIncrDir Y 𝓕 P G s))
        (fun s _ ↦ (stronglyMeasurable_condIncrDir s).indicator (hρ.measurableSet_gt s))
        ⟨1, fun s _ ω ↦ (norm_indicator_le_norm_self _ _).trans (norm_condIncrDir_le_one s ω)⟩ :=
  (rfl)

/-- The direction process vanishes at `⊥`. -/
@[simp]
theorem valueBot_condIncrDirProcess (hρ : IsStoppingTime 𝓕 ρ) :
    (condIncrDirProcess Y P G hρ).valueBot = 0 :=
  SimpleProcess.valueBot_ofGrid _ _

/-- The endpoints of the intervals of the direction process are in `G`. -/
theorem endpoints_condIncrDirProcess_subset (hρ : IsStoppingTime 𝓕 ρ) :
    (condIncrDirProcess Y P G hρ).endpoints ⊆ G :=
  SimpleProcess.endpoints_ofGrid_subset _ _

/-- The direction process is `∑ s ∈ G, 1_{s < ρ} condIncrDir Y 𝓕 P G s 1_{(s, G.gridNext s]}`. -/
theorem condIncrDirProcess_apply (hρ : IsStoppingTime 𝓕 ρ) (t : ι) (ω : Ω) :
    condIncrDirProcess Y P G hρ t ω = ∑ s ∈ G, (Set.Ioc s (G.gridNext s)).indicator
      (fun _ ↦ {ω | s < ρ ω}.indicator (condIncrDir Y 𝓕 P G s) ω) t :=
  SimpleProcess.ofGrid_apply _ _ t ω

/-- On `(s, G.gridNext s]`, for `s ∈ G`, the direction process is
`1_{s < ρ} condIncrDir Y 𝓕 P G s`. -/
theorem condIncrDirProcess_apply_of_mem_Ioc (hρ : IsStoppingTime 𝓕 ρ) {s : ι} (hs : s ∈ G) {t : ι}
    (ht : t ∈ Set.Ioc s (G.gridNext s)) (ω : Ω) :
    condIncrDirProcess Y P G hρ t ω = {ω | s < ρ ω}.indicator (condIncrDir Y 𝓕 P G s) ω :=
  SimpleProcess.ofGrid_apply_of_mem_Ioc _ _ hs ht ω

/-- The direction process has values in the unit ball of the dual. -/
theorem norm_condIncrDirProcess_le_one (hρ : IsStoppingTime 𝓕 ρ) (t : ι) (ω : Ω) :
    ‖condIncrDirProcess Y P G hρ t ω‖ ≤ 1 :=
  SimpleProcess.norm_ofGrid_apply_le _ _ zero_le_one
    (fun s _ ↦ (norm_indicator_le_norm_self _ _).trans (norm_condIncrDir_le_one s ω)) t

/-- After the last point of `G`, the elementary integral of the direction process is the sum over
the points `s` of `G` before `ρ` of the components of the increments of the integrator in the
directions of the conditional increments of `Y`. -/
theorem integral_condIncrDirProcess_apply (hρ : IsStoppingTime 𝓕 ρ) (hGT : ∀ s ∈ G, s ≤ T)
    (X : ι → Ω → H) (ω : Ω) :
    (condIncrDirProcess Y P G hρ ●L X) T ω =
      ∑ s ∈ G with WithTop.some s < ρ ω,
        condIncrDir Y 𝓕 P G s ω (X (G.gridNext s) ω - X s ω) := by
  rw [condIncrDirProcess, SimpleProcess.integralEval,
    SimpleProcess.integral_ofGrid_apply_of_forall_le _ _ _ hGT, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s < ρ ω <;> simp [h]

variable [CompleteSpace H]

/-- **The direction process attains the mean variation**: the expectation of its elementary
integral against `Y`, after the last point of `G`, is the mean variation of `Y` along `G` before
`ρ`. -/
theorem integral_integral_condIncrDirProcess [SigmaFiniteFiltration P 𝓕]
    (hY : ∀ s ∈ G, Integrable (Y s) P) (hρ : IsStoppingTime 𝓕 ρ) (hGT : ∀ s ∈ G, s ≤ T) :
    ∫ ω, (condIncrDirProcess Y P G hρ ●L Y) T ω ∂P = stoppedMeanVariation Y 𝓕 P G ρ := by
  simp_rw [integral_condIncrDirProcess_apply hρ hGT]
  rw [integral_sum_filter_apply_sub hY hρ (fun s _ ↦ stronglyMeasurable_condIncrDir s)
    fun s _ ↦ ae_of_all _ (norm_condIncrDir_le_one s), stoppedMeanVariation_def]
  simp_rw [condIncrDir_apply_condExp]

/-- **Mean variation of a good integrator before a stopping time** (Beiglböck–Siorpaes, Lemma 4.1).
Let `G ⊆ [⊥, T]` be a finite set of times, let `Y` be a process which is adapted and bounded by `K`
at the points of `G`, and suppose that, for every simple process `V` with values in the unit ball of
the dual, `P(‖(V ●L Y) T‖ ≥ C₀) ≤ ε`. Then there is a stopping time `ρ` with `P(ρ < ∞) ≤ ε` before
which the mean variation of `Y` along `G` is at most `(C₀ + 2 K) P(Ω)`. The bound does not depend on
`G`. -/
theorem exists_isStoppingTime_stoppedMeanVariation_le [IsFiniteMeasure P]
    (hY : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (Y s)) (hK : 0 ≤ K)
    (hYK : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ K) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {ε : ℝ≥0∞}
    (hε : ∀ V : SimpleProcess (H →L[ℝ] ℝ) 𝓕, (∀ t ω, ‖V t ω‖ ≤ 1) →
      P {ω | C₀ ≤ ‖(V ●L Y) T ω‖} ≤ ε) (hGT : ∀ s ∈ G, s ≤ T) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω < ⊤} ≤ ε ∧
      stoppedMeanVariation Y 𝓕 P G ρ ≤ (C₀ + 2 * K) * P.real Set.univ := by
  classical
  have hY_int (s : ι) (hs : s ∈ G) : Integrable (Y s) P :=
    .of_bound ((hY s hs).mono (𝓕.le s)).aestronglyMeasurable K (hYK s hs)
  -- `S u` is the integral up to `u` of the direction process, and `ρ` is the first point of `G` at
  -- which it reaches `C₀`
  set f : ι → Ω → ℝ := fun s ω ↦ condIncrDir Y 𝓕 P G s ω (Y (G.gridNext s) ω - Y s ω)
  set S : ι → Ω → ℝ := fun u ω ↦ ∑ s ∈ G with s < u, f s ω
  have hS (u : ι) (hu : u ∈ G) : StronglyMeasurable[𝓕 u] (S u) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
    obtain ⟨hsG, hsu⟩ := Finset.mem_filter.1 hs
    exact (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).continuous₂.comp_stronglyMeasurable
      (((stronglyMeasurable_condIncrDir s).mono (𝓕.mono hsu.le)).prodMk
        (((hY _ (Finset.gridNext_mem hsG)).mono (𝓕.mono (Finset.gridNext_le hu hsu))).sub
          ((hY s hsG).mono (𝓕.mono hsu.le))))
  set ρ : Ω → WithTop ι := fun ω ↦ {u ∈ G | C₀ ≤ S u ω}.min
  have hρ : IsStoppingTime 𝓕 ρ := isStoppingTime_min_filter_le hS
  refine ⟨ρ, hρ, (measure_mono fun ω hω ↦ ?_).trans
    (hε (condIncrDirProcess Y P G hρ) (norm_condIncrDirProcess_le_one hρ)), ?_⟩
  · -- if `ρ` is finite, the integral of the direction process stopped at `ρ` is `S ρ ≥ C₀`
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (show ρ ω < ⊤ from hω).ne
    have hSu : C₀ ≤ S u ω := (Finset.mem_filter.1 (Finset.mem_of_min hu.symm)).2
    rw [Set.mem_ofPred_eq, integral_condIncrDirProcess_apply hρ hGT, ← hu]
    simp only [WithTop.coe_lt_coe]
    exact hSu.trans (Real.le_norm_self _)
  · rw [← integral_integral_condIncrDirProcess hY_int hρ hGT]
    simp_rw [integral_condIncrDirProcess_apply hρ hGT]
    have hsum := integrable_sum_filter_apply_sub hY_int
      (fun s _ ↦ 𝓕.le s _ (hρ.measurableSet_gt s)) (fun s _ ↦
        ((stronglyMeasurable_condIncrDir (Y := Y) (P := P) (G := G) s).mono
          (𝓕.le s)).aestronglyMeasurable)
      fun s _ ↦ ae_of_all P (norm_condIncrDir_le_one s)
    refine (integral_mono_ae hsum (integrable_const (C₀ + 2 * K)) ?_).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])
    filter_upwards [(Filter.eventually_all_finset G).2 hYK] with ω hω
    refine Finset.sum_filter_lt_le_add hC₀ (by positivity) (fun s hs ↦ ?_) fun u hu huρ ↦ ?_
    · have := (condIncrDir Y 𝓕 P G s ω).le_of_opNorm_le_of_le (norm_condIncrDir_le_one s ω)
        (norm_sub_le_of_le (hω _ (Finset.gridNext_mem hs)) (hω s hs))
      linarith [Real.le_norm_self (condIncrDir Y 𝓕 P G s ω (Y (G.gridNext s) ω - Y s ω))]
    · exact le_of_not_ge fun h ↦ (Finset.min_le (Finset.mem_filter.2 ⟨hu, h⟩)).not_gt huρ

end TauCeti
