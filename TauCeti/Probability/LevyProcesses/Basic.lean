/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.LeftLim
import TauCeti.MeasureTheory.Measure.Update
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Topology.Order.Cadlag

/-!
# Lévy processes

A real process `X : ℝ≥0 → Ω → ℝ` on a measure space `(Ω, P)` is a **Lévy process in law** if
every `X t` is measurable, `X 0 = 0` almost surely, its increments are independent (Mathlib's
`ProbabilityTheory.HasIndepIncrements`), the increment `X (s + t) - X s` has the law of `X t`, and
`X s → X t` in probability as `s → t`. No condition is put on the paths. A **Lévy process** is a
Lévy process in law whose paths are almost surely càdlàg (Mathlib's `IsCadlag`).

The two notions differ: changing a Poisson process at an independent uniform time gives a Lévy
process in law with the same finite-dimensional laws, whose paths are not right-continuous.

## Main definitions and results

* `TauCeti.IsLevyProcessInLaw`, `TauCeti.IsLevyProcess`: the two notions.
* `TauCeti.IsLevyProcessInLaw.isProbabilityMeasure`: independent increments force `P` to be a
  probability measure.
* `TauCeti.IsLevyProcessInLaw.map_eval_add_sub`, `TauCeti.IsLevyProcessInLaw.indepFun_eval_sub`:
  `X (s + t) - X s` has the law of `X t` and is independent of `X s`.
* `TauCeti.IsLevyProcessInLaw.identDistrib_eval_sub_eval_sub`: increments over intervals of the
  same length have the same law.
* `TauCeti.IsLevyProcessInLaw.ae_leftLim_eq`: a Lévy process in law has no fixed jump times, as
  does every process continuous in probability (`MeasureTheory.TendstoInMeasure.ae_leftLim_eq`).
* `TauCeti.IsLevyProcess.ae_continuousAt`: for every fixed time `u`, almost every path of a Lévy
  process is continuous at `u`.
* `TauCeti.IsLevyProcessInLaw.of_identDistrib`: a process with measurable coordinates and the path
  law of a Lévy process in law is a Lévy process in law.
* `TauCeti.IsLevyProcessInLaw.congr`: a process with measurable coordinates that agrees almost
  surely at every time with a Lévy process in law is one.
* `TauCeti.IsLevyProcessInLaw.update`: changing a Lévy process in law at an atomless random time
  gives a Lévy process in law.
* `TauCeti.IsLevyProcess.of_ae_isCadlag`: a process with independent and stationary increments and
  almost surely càdlàg paths is a Lévy process.
* `TauCeti.IsLevyProcessInLaw.affine`, `TauCeti.IsLevyProcess.affine`: `t ↦ b t + c X t` is again
  a Lévy process (in law).
* `TauCeti.IsLevyProcessInLaw.comp_mul_left`, `TauCeti.IsLevyProcess.comp_mul_left`:
  `t ↦ X (c t)` is again a Lévy process (in law), for `c ≥ 0`.
* `TauCeti.IsLevyProcessInLaw.add`, `TauCeti.IsLevyProcess.add`: the sum of two Lévy processes
  (in law) with independent paths is again one.
* `TauCeti.IsLevyProcessInLaw.shift`, `TauCeti.IsLevyProcess.shift`: restarted at a fixed time
  `s`, `t ↦ X (s + t) - X s` is again a Lévy process (in law), and it keeps the path law of `X`
  (`TauCeti.IsLevyProcessInLaw.hasLaw_shift`).
* `TauCeti.IsLevyProcess.zero`, `TauCeti.IsLevyProcess.drift`: the zero process and the
  deterministic drift `t ↦ b t` are Lévy processes.
* `TauCeti.IsLevyProcessInLaw.of_isPreBrownianReal`, `TauCeti.IsLevyProcess.of_isBrownianReal`: a
  (pre-)Brownian motion with measurable coordinates is a Lévy process (in law).

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Definition 1.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- A **Lévy process in law** (Sato, Definition 1.6): every `X t` is measurable, `X 0 = 0` almost
surely, the increments are independent, the increment `X (s + t) - X s` has the law of `X t`, and
`X` is continuous in probability. No condition is put on the paths; see `TauCeti.IsLevyProcess`. -/
structure IsLevyProcessInLaw (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Every coordinate is measurable. -/
  measurable : ∀ t, Measurable (X t)
  /-- The process starts at `0` almost surely. -/
  ae_eval_zero : ∀ᵐ ω ∂P, X 0 ω = 0
  /-- The increments over monotone times are independent. -/
  hasIndepIncrements : HasIndepIncrements X P
  /-- The increments are stationary: `X (s + t) - X s` has the law of `X t`. -/
  identDistrib_eval_add_sub : ∀ s t, IdentDistrib (fun ω ↦ X (s + t) ω - X s ω) (X t) P P
  /-- The process is continuous in probability. -/
  tendstoInMeasure : ∀ t, TendstoInMeasure P X (𝓝 t) (X t)

/-- A **Lévy process**: a Lévy process in law whose paths are almost surely càdlàg. -/
structure IsLevyProcess (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop
    extends IsLevyProcessInLaw X P where
  /-- Almost every path is càdlàg. -/
  ae_isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω

namespace IsLevyProcessInLaw

/-- The measure carrying a Lévy process in law is a probability measure. -/
lemma isProbabilityMeasure (hX : IsLevyProcessInLaw X P) : IsProbabilityMeasure P :=
  -- Independence of the empty family of increments forces a probability measure.
  (hX.hasIndepIncrements 0 (fun _ ↦ 0) fun _ _ _ ↦ le_rfl).isProbabilityMeasure

/-- Every coordinate is almost everywhere measurable. -/
lemma aemeasurable (hX : IsLevyProcessInLaw X P) (t : ℝ≥0) : AEMeasurable (X t) P :=
  (hX.measurable t).aemeasurable

/-- The law of the increment `X (s + t) - X s` is the law of `X t`. -/
lemma map_eval_add_sub (hX : IsLevyProcessInLaw X P) (s t : ℝ≥0) :
    P.map (X (s + t) - X s) = P.map (X t) :=
  (hX.identDistrib_eval_add_sub s t).map_eq

/-- Increments of a Lévy process in law over intervals of the same length have the same law. -/
lemma identDistrib_eval_sub_eval_sub (hX : IsLevyProcessInLaw X P) {a b a' b' : ℝ≥0}
    (hab : a ≤ b) (hab' : a' ≤ b') (h : b - a = b' - a') :
    IdentDistrib (fun ω ↦ X b ω - X a ω) (fun ω ↦ X b' ω - X a' ω) P P := by
  have h₁ := hX.identDistrib_eval_add_sub a (b - a)
  have h₂ := hX.identDistrib_eval_add_sub a' (b' - a')
  rw [add_tsub_cancel_of_le hab] at h₁
  rw [add_tsub_cancel_of_le hab', ← h] at h₂
  exact h₁.trans h₂.symm

/-- The value `X s` is independent of the increment `X t - X s` for `s ≤ t`. -/
lemma indepFun_eval_sub (hX : IsLevyProcessInLaw X P) {s t : ℝ≥0} (hst : s ≤ t) :
    (X s) ⟂ᵢ[P] (X t - X s) :=
  hX.hasIndepIncrements.indepFun_eval_sub zero_le hst hX.ae_eval_zero

/-- The law of `X 0` is the Dirac mass at `0`. -/
lemma map_eval_zero (hX : IsLevyProcessInLaw X P) : P.map (X 0) = Measure.dirac 0 := by
  have := hX.isProbabilityMeasure
  rw [Measure.map_congr hX.ae_eval_zero, Measure.map_const, measure_univ, one_smul]

/-- **No fixed jump times.** At a fixed time `u`, almost every path of a Lévy process in law has
left limit `X u` at `u`: continuity in probability rules out a jump at a deterministic time. (A path
without a left limit at `u` satisfies this through the fallback value of `Function.leftLim`.) -/
theorem ae_leftLim_eq (hX : IsLevyProcessInLaw X P) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, Function.leftLim (fun t ↦ X t ω) u = X u ω :=
  ((hX.tendstoInMeasure u).mono nhdsWithin_le_nhds).ae_leftLim_eq

/-- **Being a Lévy process in law is a property of the path law.** A process with measurable
coordinates that has the path law of a Lévy process in law is a Lévy process in law. -/
theorem of_identDistrib (hX : IsLevyProcessInLaw X P) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {X' : ℝ≥0 → Ω' → ℝ} (hX' : ∀ t, Measurable (X' t))
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P') : IsLevyProcessInLaw X' P' where
  measurable := hX'
  ae_eval_zero := h.ae_snd (p := fun x ↦ x 0 = 0)
    (measurable_pi_apply 0 (measurableSet_singleton 0)) hX.ae_eval_zero
  hasIndepIncrements := hX.hasIndepIncrements.of_identDistrib h
  identDistrib_eval_add_sub s t :=
    ((h.comp (u := fun x : ℝ≥0 → ℝ ↦ x (s + t) - x s) (by fun_prop)).symm.trans
      (hX.identDistrib_eval_add_sub s t)).trans (h.comp (measurable_pi_apply t))
  tendstoInMeasure t := by
    refine tendstoInMeasure_iff_dist.2 fun ε hε ↦
      (tendstoInMeasure_iff_dist.1 (hX.tendstoInMeasure t) ε hε).congr fun s ↦ ?_
    exact h.measure_mem_eq (s := {x | ε ≤ dist (x s) (x t)})
      (measurableSet_le measurable_const (by fun_prop))

/-- **Modifications.** A process with measurable coordinates that agrees almost surely at every
time with a Lévy process in law is a Lévy process in law. Nothing is assumed of its paths. -/
theorem congr (hX : IsLevyProcessInLaw X P) {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hXY : ∀ t, X t =ᵐ[P] Y t) : IsLevyProcessInLaw Y P :=
  have := hX.isProbabilityMeasure
  have hmX := (Measurable.of_eval hX.measurable).aemeasurable
  have hmY := (Measurable.of_eval hY).aemeasurable
  hX.of_identDistrib hY ⟨hmX, hmY, map_eq_of_forall_ae_eq hmX hmY hXY⟩

/-- **Changing a Lévy process in law at a random time.** If `U` is a random time whose law has no
atoms and `V` is a random variable, then the process equal to `X` except at the time `U`, where it
is `V`, is again a Lévy process in law: at each time `t` it differs from `X t` only on the null
event `{U = t}`. -/
theorem update (hX : IsLevyProcessInLaw X P) {U : Ω → ℝ≥0} (hU : Measurable U)
    (hU₀ : ∀ t, P (U ⁻¹' {t}) = 0) {V : Ω → ℝ} (hV : Measurable V) :
    IsLevyProcessInLaw (fun t ω ↦ Function.update (X · ω) (U ω) (V ω) t) P := by
  refine hX.congr (fun t ↦ ?_) fun t ↦ (update_ae_eq_of_measure_zero X U V (hU₀ t)).symm
  simp_rw [Function.update_apply, eq_comm (a := t)]
  exact Measurable.ite (hU (measurableSet_singleton t)) hV (hX.measurable t)

/-- **Affine images.** If `X` is a Lévy process in law, so is `t ↦ b t + c X t`, for all real `b`
and `c`. -/
theorem affine (hX : IsLevyProcessInLaw X P) (b c : ℝ) :
    IsLevyProcessInLaw (fun t ω ↦ b * t + c * X t ω) P where
  measurable t := by
    have := hX.measurable t
    fun_prop
  ae_eval_zero := by
    filter_upwards [hX.ae_eval_zero] with ω hω
    simp [hω]
  hasIndepIncrements n t ht := by
    -- Each increment is an affine function of the corresponding increment of `X`.
    convert (hX.hasIndepIncrements n t ht).comp
      (fun i x ↦ b * ((t i.succ : ℝ) - t i.castSucc) + c * x) (fun _ ↦ by fun_prop) using 1
    ext i ω
    simp only [Function.comp_apply]
    ring
  identDistrib_eval_add_sub s t := by
    convert (hX.identDistrib_eval_add_sub s t).comp (u := fun x ↦ b * t + c * x)
      (by fun_prop) using 1
    · ext ω
      simp only [Function.comp_apply, NNReal.coe_add]
      ring
    · rfl
  tendstoInMeasure t := by
    -- The drift converges deterministically, and `c X s` converges in measure.
    have hb : Tendsto (fun s : ℝ≥0 ↦ b * (s : ℝ)) (𝓝 t) (𝓝 (b * t)) :=
      (continuous_const.mul NNReal.continuous_coe).tendsto t
    simpa only [smul_eq_mul] using
      hb.tendstoInMeasure_const.add ((hX.tendstoInMeasure t).const_smul c)

/-- **Linear changes of time.** If `X` is a Lévy process in law, so is `t ↦ X (c t)`, for every
`c ≥ 0`. -/
theorem comp_mul_left (hX : IsLevyProcessInLaw X P) (c : ℝ≥0) :
    IsLevyProcessInLaw (fun t ω ↦ X (c * t) ω) P where
  measurable t := hX.measurable (c * t)
  ae_eval_zero := by simpa using hX.ae_eval_zero
  hasIndepIncrements := hX.hasIndepIncrements.comp_monotone fun _ _ h ↦ mul_le_mul_right h c
  identDistrib_eval_add_sub s t := by
    simpa only [mul_add] using hX.identDistrib_eval_add_sub (c * s) (c * t)
  tendstoInMeasure t := (hX.tendstoInMeasure (c * t)).comp
    ((continuous_const_mul (c : ℝ≥0)).tendsto t)

/-- **Sums of independent processes.** If the paths of two Lévy processes in law `X` and `Y` are
independent, then `X + Y` is a Lévy process in law. -/
theorem add (hX : IsLevyProcessInLaw X P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsLevyProcessInLaw Y P)
    (hXY : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P) :
    IsLevyProcessInLaw (fun t ω ↦ X t ω + Y t ω) P where
  measurable t := (hX.measurable t).add (hY.measurable t)
  ae_eval_zero := by
    filter_upwards [hX.ae_eval_zero, hY.ae_eval_zero] with ω h₁ h₂
    rw [h₁, h₂, add_zero]
  hasIndepIncrements :=
    hX.hasIndepIncrements.add hY.hasIndepIncrements hX.measurable hY.measurable hXY
  identDistrib_eval_add_sub s t := by
    have := hX.isProbabilityMeasure
    -- The increments of `X` and `Y` over `(s, s + t]` are independent, as are `X t` and `Y t`.
    have hm : Measurable fun x : ℝ≥0 → ℝ ↦ x (s + t) - x s := by fun_prop
    have h := (hX.identDistrib_eval_add_sub s t).prodMk (hY.identDistrib_eval_add_sub s t)
      (hXY.comp hm hm) (hXY.comp (measurable_pi_apply t) (measurable_pi_apply t))
    simpa only [Function.comp_def, add_sub_add_comm] using h.comp measurable_add
  tendstoInMeasure t := (hX.tendstoInMeasure t).add (hY.tendstoInMeasure t)

/-- Restarted at a fixed time `s`, a Lévy process in law keeps its path law. -/
theorem hasLaw_shift (hX : IsLevyProcessInLaw X P) (s : ℝ≥0) :
    HasLaw (fun ω t ↦ X (s + t) ω - X s ω) (P.map fun ω t ↦ X t ω) P :=
  have h := hX.hasIndepIncrements.identDistrib_shift hX.measurable hX.ae_eval_zero s
    fun u t hut ↦ hX.identDistrib_eval_sub_eval_sub (by gcongr) hut
      (add_tsub_add_eq_tsub_left s t u)
  ⟨h.aemeasurable_fst, h.map_eq⟩

/-- **Restarting at a fixed time.** If `X` is a Lévy process in law, so is
`t ↦ X (s + t) - X s`, for every time `s`. -/
theorem shift (hX : IsLevyProcessInLaw X P) (s : ℝ≥0) :
    IsLevyProcessInLaw (fun t ω ↦ X (s + t) ω - X s ω) P :=
  hX.of_identDistrib (fun _ ↦ (hX.measurable _).sub (hX.measurable s)) <|
    (hasLaw_map (Measurable.of_eval hX.measurable).aemeasurable).identDistrib (hX.hasLaw_shift s)

end IsLevyProcessInLaw

/-- **Continuity at fixed times.** For every fixed time `u`, almost every path of a Lévy process is
continuous at `u`. The exceptional null set may depend on `u`: the paths can still jump at random
times. -/
theorem IsLevyProcess.ae_continuousAt (hX : IsLevyProcess X P) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, ContinuousAt (fun t ↦ X t ω) u := by
  filter_upwards [hX.ae_isCadlag, hX.ae_leftLim_eq u] with ω hω hu
  exact hω.inseparable_leftLim_iff.1 (.of_eq hu)

/-- **Lévy processes from their increments and paths.** A process with measurable coordinates, with
independent and stationary increments and with almost surely càdlàg paths is a Lévy process: it
starts at `0` almost surely and it is continuous in probability. -/
theorem IsLevyProcess.of_ae_isCadlag (hm : ∀ t, Measurable (X t)) (hind : HasIndepIncrements X P)
    (hstat : ∀ s t, IdentDistrib (fun ω ↦ X (s + t) ω - X s ω) (X t) P P)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) : IsLevyProcess X P where
  measurable := hm
  ae_eval_zero := eval_zero_ae_eq_zero_of_identDistrib_sub sub_self hstat
  hasIndepIncrements := hind
  identDistrib_eval_add_sub := hstat
  tendstoInMeasure := by
    have := hind.isProbabilityMeasure
    refine tendstoInMeasure_nhds_of_identDistrib_sub hstat
      (tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated
        (.of_forall fun t ↦ (hm t).aestronglyMeasurable) ?_)
    filter_upwards [hc, eval_zero_ae_eq_zero_of_identDistrib_sub sub_self hstat] with ω hω h0
    simpa only [ContinuousAt, h0, Pi.zero_apply] using
      (hω.isRightContinuous 0).continuousAt_of_isBot fun _ ↦ zero_le
  ae_isCadlag := hc

/-- **Affine images.** If `X` is a Lévy process, so is `t ↦ b t + c X t`, for all real `b` and
`c`. -/
theorem IsLevyProcess.affine (hX : IsLevyProcess X P) (b c : ℝ) :
    IsLevyProcess (fun t ω ↦ b * t + c * X t ω) P where
  toIsLevyProcessInLaw := hX.toIsLevyProcessInLaw.affine b c
  ae_isCadlag := hX.ae_isCadlag.mono fun _ h ↦
    h.continuous_comp₂ (g := fun t : ℝ≥0 ↦ (t : ℝ)) NNReal.continuous_coe.isCadlag
      (φ := fun x s ↦ b * s + c * x) (by fun_prop)

/-- **Sums of independent processes.** If the paths of two Lévy processes `X` and `Y` are
independent, then `X + Y` is a Lévy process. -/
theorem IsLevyProcess.add (hX : IsLevyProcess X P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsLevyProcess Y P)
    (hXY : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P) :
    IsLevyProcess (fun t ω ↦ X t ω + Y t ω) P where
  toIsLevyProcessInLaw := hX.toIsLevyProcessInLaw.add hY.toIsLevyProcessInLaw hXY
  ae_isCadlag := by
    filter_upwards [hX.ae_isCadlag, hY.ae_isCadlag] with ω h₁ h₂ using h₁.add h₂

/-- **Restarting at a fixed time.** If `X` is a Lévy process, so is `t ↦ X (s + t) - X s`, for
every time `s`. -/
theorem IsLevyProcess.shift (hX : IsLevyProcess X P) (s : ℝ≥0) :
    IsLevyProcess (fun t ω ↦ X (s + t) ω - X s ω) P where
  toIsLevyProcessInLaw := hX.toIsLevyProcessInLaw.shift s
  ae_isCadlag := hX.ae_isCadlag.mono fun _ h ↦
    (h.comp_strictMono (add_right_strictMono (a := s)) (continuous_const_add s)).sub .const

/-- **Linear changes of time.** If `X` is a Lévy process, so is `t ↦ X (c t)`, for every
`c ≥ 0`. -/
theorem IsLevyProcess.comp_mul_left (hX : IsLevyProcess X P) (c : ℝ≥0) :
    IsLevyProcess (fun t ω ↦ X (c * t) ω) P where
  toIsLevyProcessInLaw := hX.toIsLevyProcessInLaw.comp_mul_left c
  ae_isCadlag := by
    rcases eq_zero_or_pos c with rfl | hc
    · simp
    · exact hX.ae_isCadlag.mono fun _ h ↦
        h.comp_strictMono (strictMono_mul_left_of_pos hc) (continuous_const_mul c)

/-- **The zero process.** Under a probability measure, the zero process is a Lévy process. -/
theorem IsLevyProcess.zero [IsProbabilityMeasure P] : IsLevyProcess (0 : ℝ≥0 → Ω → ℝ) P where
  measurable _ := measurable_const
  ae_eval_zero := ae_of_all _ fun _ ↦ rfl
  -- The increments are constants, which are independent.
  hasIndepIncrements _ _ _ := Probability.iIndepFun_of_ae_eq_const_outside_subsingleton
    Set.subsingleton_empty fun _ _ ↦ ⟨0, ae_of_all _ fun _ ↦ sub_zero 0⟩
  identDistrib_eval_add_sub _ _ := by
    simpa [Pi.zero_def] using IdentDistrib.refl (μ := P) (aemeasurable_const (b := (0 : ℝ)))
  tendstoInMeasure _ := tendstoInMeasure_const 0
  ae_isCadlag := ae_of_all _ fun _ ↦ continuous_const.isCadlag

/-- **Deterministic drift.** Under a probability measure, `t ↦ b t` is a Lévy process. -/
theorem IsLevyProcess.drift [IsProbabilityMeasure P] (b : ℝ) :
    IsLevyProcess (fun t (_ : Ω) ↦ b * t) P := by
  simpa using (IsLevyProcess.zero (P := P)).affine b 0

/-! ### Brownian motion -/

/-- A pre-Brownian motion with measurable coordinates is a Lévy process in law. -/
theorem IsLevyProcessInLaw.of_isPreBrownianReal (hB : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) : IsLevyProcessInLaw X P where
  measurable := hm
  ae_eval_zero := hB.eval_zero_ae_eq_zero
  hasIndepIncrements := hB.hasIndepIncrements
  identDistrib_eval_add_sub s t := by
    have h := hB.hasLaw_sub (s + t) s
    have hd : nnDist (s + t).val s.val = t := by
      ext
      simp [coe_nnDist]
    rw [hd] at h
    exact ⟨h.aemeasurable, (hm t).aemeasurable, h.map_eq.trans (hB.hasLaw_eval t).map_eq.symm⟩
  tendstoInMeasure t := by
    have := (hB.hasLaw_eval 0).isProbabilityMeasure
    refine tendstoInMeasure_iff_dist.2 fun ε hε ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun s ↦ ENNReal.ofReal (dist s t / ε ^ 2)) ?_ (fun _ ↦ zero_le) fun s ↦ ?_
    · have : Tendsto (fun s : ℝ≥0 ↦ dist s t / ε ^ 2) (𝓝 t) (𝓝 (dist t t / ε ^ 2)) :=
        (tendsto_id.dist tendsto_const_nhds).div_const _
      simpa using ENNReal.tendsto_ofReal this
    · have h := hB.hasLaw_sub s t
      have hmean : P[X s - X t] = 0 := by rw [h.integral_eq, integral_id_gaussianReal]
      have hvar : variance (X s - X t) P = dist s t := by
        simp [h.variance_eq, coe_nnDist, NNReal.dist_eq, Real.dist_eq]
      calc P {ω | ε ≤ dist (X s ω) (X t ω)}
          = P {ω | ε ≤ |(X s - X t) ω - P[X s - X t]|} := by
            rw [hmean]
            simp [Real.dist_eq]
        _ ≤ ENNReal.ofReal (variance (X s - X t) P / ε ^ 2) :=
            meas_ge_le_variance_div_sq (h.memLp (memLp_id_gaussianReal 2)) hε
        _ = ENNReal.ofReal (dist s t / ε ^ 2) := by rw [hvar]

/-- A Brownian motion with measurable coordinates is a Lévy process. -/
theorem IsLevyProcess.of_isBrownianReal (hB : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    IsLevyProcess X P where
  toIsLevyProcessInLaw := .of_isPreBrownianReal hB.toIsPreBrownianReal hm
  ae_isCadlag := hB.cont.mono fun _ h ↦ h.isCadlag

end TauCeti
