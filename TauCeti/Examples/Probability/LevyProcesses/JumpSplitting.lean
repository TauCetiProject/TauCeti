/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Jump.Splitting
public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.SimpleCountingPath
public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.Probability.LevyProcesses.Poisson.Basic

/-!
# Examples: splitting off the jumps of a Lévy process

Let `X` be a Lévy process with càdlàg paths and jump measure `N`, and let `U` be a measurable set of
marks at positive distance from `0`. The sum `J` of the jumps of `X` in `U` is independent of
`X - J`. These examples identify `J` and `X - J`.

* For a Poisson process `X` with simple counting paths and `U = {1}`, all jumps are in `U`, so
  `J = X` and `X - J = 0`.
* On a continuous path there are no jumps: `N = 0`, `J = 0` and `X - J = X`. For a Brownian motion
  this holds almost surely.
* Let `X = B + K`, where `B` has continuous paths and `K` is a counting process with unit jumps.
  With `U = {1}`, `J = K` and `X - J = B`. So if `B + K` is a Lévy process, then `B` and `K` are
  independent. In particular, let `B` be a Brownian motion with measurable coordinates whose paths
  are all continuous, and `K` a Poisson process on the same probability space whose paths are all
  simple counting paths. Then `B + K` is a Lévy process if and only if `B` and `K` are independent.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.JumpSplitting

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → Ω → ℕ} {ω : Ω}

/-! ### The jumps on one path -/

/-- The jumps of the sum of a continuous path and a simple counting path have size `1`, and occur at
the discontinuities of the counting path. -/
theorem _root_.Continuous.add_natCast_sub_leftLim (hB : Continuous (B · ω))
    (hK : IsSimpleCountingPath (K · ω)) (s : ℝ≥0) [Decidable (ContinuousAt (K · ω) s)] :
    B s ω + K s ω - leftLim (fun t ↦ B t ω + (K t ω : ℝ)) s =
      if ContinuousAt (K · ω) s then 0 else 1 := by
  have hlim : leftLim (fun t ↦ B t ω + (K t ω : ℝ)) s = B s ω + (leftLim (K · ω) s : ℕ) := by
    rw [hB.isCadlag.leftLim_continuous_comp₂ hK.isCadlag (φ := fun x n ↦ x + (n : ℝ))
      (by fun_prop), hB.continuousAt.continuousWithinAt.leftLim_eq]
  rw [hlim, add_sub_add_left_eq_sub]
  split_ifs with h
  · rw [h.continuousWithinAt.leftLim_eq, sub_self]
  · rw [← hK.leftLim_add_one_eq_of_not_continuousAt h]
    simp

/-- **The jumps of size `1` add up to the counting path.** If the path of `B` is continuous and that
of `K` is a simple counting path, then the jumps of size `1` of `B + K` up to time `t` add up to
`K t`. -/
theorem _root_.Continuous.setIntegral_levyJumpMeasure_add_natCast (hB : Continuous (B · ω))
    (hK : IsSimpleCountingPath (K · ω)) (t : ℝ≥0) :
    ∫ p in Ioc 0 t ×ˢ {1}, p.2 ∂levyJumpMeasure (fun t ω ↦ B t ω + (K t ω : ℝ)) ω = K t ω := by
  classical
  have hc : IsCadlag fun t ↦ B t ω + (K t ω : ℝ) := hB.isCadlag.add hK.isCadlag_natCast
  have hS : MeasurableSet (Ioc 0 t ×ˢ {(1 : ℝ)}) :=
    measurableSet_Ioc.prod (measurableSet_singleton 1)
  have hset : {s | leftLim (fun t ↦ B t ω + (K t ω : ℝ)) s ≠ B s ω + K s ω ∧
      (s, B s ω + K s ω - leftLim (fun t ↦ B t ω + (K t ω : ℝ)) s) ∈ Ioc 0 t ×ˢ {1}} =
        {s | ¬ ContinuousAt (K · ω) s} ∩ Iic t := by
    ext s
    have hjump := hB.add_natCast_sub_leftLim hK s
    by_cases h : ContinuousAt (K · ω) s
    · simp [h, hjump]
    · have hne : leftLim (fun t ↦ B t ω + (K t ω : ℝ)) s ≠ B s ω + K s ω := fun h' ↦ by
        simp [h, h'] at hjump
      have hs0 : 0 < s := pos_iff_ne_zero.2 fun h0 ↦ h (h0 ▸ hK.continuousAt_zero)
      simp [h, hjump, hne, hs0]
  have hfin : ({s | ¬ ContinuousAt (K · ω) s} ∩ Iic t).Finite := by
    rw [ofPred_inter_eq_sep]
    exact hK.finite_Iic_not_continuousAt t
  -- The jumps of size `1` are the discontinuities of `K`, and there are `K t` of them.
  have hcount : levyJumpMeasure (fun t ω ↦ B t ω + (K t ω : ℝ)) ω (Ioc 0 t ×ˢ {1}) = K t ω := by
    rw [levyJumpMeasure_apply hc hS, hset, ← hfin.cast_ncard_eq, ← hK.eq_ncard_not_continuousAt t]
    simp
  rw [setIntegral_congr_fun hS (g := fun _ ↦ (1 : ℝ)) fun p hp ↦ hp.2,
    setIntegral_one_eq_measureReal]
  simp [measureReal_def, hcount]

/-- **The Poisson process, `J = X`.** On a simple counting path, all jumps have size `1`, and their
sum up to time `t` is the value of the path at time `t`. -/
example (hK : IsSimpleCountingPath (K · ω)) (t : ℝ≥0) :
    ∫ p in Ioc 0 t ×ˢ {1}, p.2 ∂levyJumpMeasure (fun t ω ↦ (K t ω : ℝ)) ω = K t ω := by
  simpa using Continuous.setIntegral_levyJumpMeasure_add_natCast (B := fun _ _ ↦ 0)
    continuous_const hK t

/-- **The Poisson process, `X - J = 0`.** Nothing is left of a simple counting path after its jumps
of size `1` are subtracted, so the independence of `J` and `X - J` is trivial. -/
example (hK : IsSimpleCountingPath (K · ω)) (t : ℝ≥0) :
    K t ω - ∫ p in Ioc 0 t ×ˢ {1}, p.2 ∂levyJumpMeasure (fun t ω ↦ (K t ω : ℝ)) ω = 0 := by
  rw [sub_eq_zero, eq_comm]
  simpa using Continuous.setIntegral_levyJumpMeasure_add_natCast (B := fun _ _ ↦ 0)
    continuous_const hK t

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Brownian motion -/

/-- **Brownian motion, `J = 0`.** Almost surely, the jump measure of a Brownian motion is `0`, and
for every set `U` of marks the sum `J` of the jumps in `U` vanishes at all times. So almost surely
`X - J = X`, and the splitting is trivial. -/
example (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, levyJumpMeasure B ω = 0 ∧
      ∀ (U : Set ℝ) (t : ℝ≥0), ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure B ω = 0 := by
  filter_upwards [hB.cont] with ω hω
  simp [hω.levyJumpMeasure_eq_zero]

/-! ### The sum of a continuous process and a counting process -/

/-- **The continuous part and the counting part are independent.** Let the paths of `B` be
continuous and those of `K` be simple counting paths. If `B + K` is a Lévy process, then the paths
of `K` and `B` are independent. -/
theorem indepFun_of_isLevyProcess_add_natCast (hB : ∀ ω, Continuous (B · ω))
    (hK : ∀ ω, IsSimpleCountingPath (K · ω))
    (hX : IsLevyProcess (fun t ω ↦ B t ω + (K t ω : ℝ)) P) :
    IndepFun (fun ω t ↦ (K t ω : ℝ)) (fun ω t ↦ B t ω) P := by
  simpa only [(hB _).setIntegral_levyJumpMeasure_add_natCast (hK _), add_sub_cancel_right] using
    hX.indepFun_setIntegral_levyJumpMeasure
      (fun ω ↦ (hB ω).isCadlag.add (hK ω).isCadlag_natCast) (measurableSet_singleton 1)
      ⟨1, one_pos, fun r hr ↦ by simp [mem_singleton_iff.1 hr]⟩

/-- **Brownian motion plus a Poisson process.** Let `B` be a Lévy process whose paths are all
continuous, for instance a Brownian motion with measurable coordinates and this property, and `K` a
Poisson process whose paths are all simple counting paths. Then `B + K` is a Lévy process if and
only if the paths of `K` and `B` are independent. -/
example {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} (hBL : IsLevyProcess B P) (hB : ∀ ω, Continuous (B · ω))
    (hKP : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (K t ω : ℝ)) P)
    (hK : ∀ ω, IsSimpleCountingPath (K · ω)) :
    IsLevyProcess (fun t ω ↦ B t ω + (K t ω : ℝ)) P ↔
      IndepFun (fun ω t ↦ (K t ω : ℝ)) (fun ω t ↦ B t ω) P :=
  ⟨indepFun_of_isLevyProcess_add_natCast hB hK, fun h ↦
    hBL.add ⟨hKP.isLevyProcessInLaw, ae_of_all _ fun ω ↦ (hK ω).isCadlag_natCast⟩ h.symm⟩

end TauCeti.Examples.JumpSplitting
