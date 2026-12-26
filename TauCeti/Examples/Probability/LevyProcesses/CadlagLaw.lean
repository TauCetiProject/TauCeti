/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.MeasureTheory.Measure.Update
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Modification

/-!
# Examples: laws of Lévy processes on the Skorokhod space

By `TauCeti.IsInfinitelyDivisible.existsUnique_levyLaw` there is exactly one law on `D([0, ∞); ℝ)`
under which the coordinate process is a Lévy process with a given infinitely divisible law at time
`1`. Here it is identified for three laws:

* for the standard normal law, it is the image of Wiener measure under the inclusion of the
  continuous paths;
* for the Poisson law of mean `r`, it is the law of the path of a Poisson process of rate `r`;
* for the Dirac mass at `b`, it is the Dirac mass at the path `t ↦ b t`.

The last example changes the paths of a Poisson process at a random time whose law has no atoms. The
result is a Lévy process in law that is not a Lévy process, and its càdlàg modification is the
Poisson process.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Examples.LevyCadlagLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Q : Measure (Cadlag ℝ)}

/-- **Brownian motion.** The law on `D([0, ∞); ℝ)` of the Lévy process with law `N(0, 1)` at time
`1` is the image of Wiener measure. -/
example : IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧ Q.map (fun x ↦ x 1) = gaussianReal 0 1 ↔
    Q = wienerMeasure.map Cadlag.ofContinuous := by
  have hW : IsLevyProcess (fun t ω ↦ Cadlag.ofContinuous ω t) wienerMeasure := by
    simpa only [Cadlag.coe_ofContinuous] using
      IsLevyProcess.of_isBrownianReal isBrownianReal_eval_wienerMeasure
        fun t ↦ ContinuousMap.measurable_eval t
  rw [hW.eq_map_cadlag_iff]
  simp only [Cadlag.coe_ofContinuous, (hasLaw_eval_wienerMeasure 1).map_eq]

/-- **The Poisson process.** If the random càdlàg path `Y` is a Poisson process of rate `r`, then
its law is the law on `D([0, ∞); ℝ)` of the Lévy process whose law at time `1` is the Poisson law of
mean `r`. -/
example {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {Y : Ω → Cadlag ℝ}
    (hY : Probability.IsFilteredPoissonProcess ℱ r (fun t ω ↦ Y ω t) P) :
    IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧
      Q.map (fun x ↦ x 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) ↔ Q = P.map Y := by
  have hL : IsLevyProcess (fun t ω ↦ Y ω t) P :=
    ⟨hY.isLevyProcessInLaw, .of_forall fun ω ↦ (Y ω).isCadlag⟩
  rw [hL.eq_map_cadlag_iff, (hY.hasLaw_eval 1).map_eq, mul_one]

/-- **Deterministic drift.** The law on `D([0, ∞); ℝ)` of the Lévy process with law `δ_b` at time
`1` is the Dirac mass at the path `t ↦ b t`. -/
example (b : ℝ) :
    IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧ Q.map (fun x ↦ x 1) = Measure.dirac b ↔
      Q = Measure.dirac (Cadlag.ofContinuous ⟨fun t : ℝ≥0 ↦ b * t, by fun_prop⟩) := by
  let x : Cadlag ℝ := .ofContinuous ⟨fun t : ℝ≥0 ↦ b * t, by fun_prop⟩
  have hx (t : ℝ≥0) : x t = b * t := by simp only [x, Cadlag.coe_ofContinuous, ContinuousMap.coe_mk]
  have hL : IsLevyProcess (fun t (_ : Unit) ↦ x t) (Measure.dirac ()) := by
    simpa only [hx] using IsLevyProcess.drift b
  have h := hL.eq_map_cadlag_iff (Q := Q)
  simp only [Measure.map_const, measure_univ, one_smul, hx, NNReal.coe_one, mul_one] at h
  exact h.symm

/-- **A modified Poisson process.** Let `M` be a Poisson process whose paths are all simple counting
paths, and `U` a random time whose law has no atoms, for example a uniform time independent of `M`.
The process `X` equal to `M` except at the time `U`, where it is `-1`, is a Lévy process in law. It
is not a Lévy process, since none of its paths is right-continuous at `U`. The Poisson process `M`,
seen as a random càdlàg path, is a modification of `X` and a Lévy process, and every càdlàg
modification of `X` is almost surely equal to it. -/
example {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {M : ℝ≥0 → Ω → ℕ}
    (hM : ∀ ω, Probability.IsSimpleCountingPath (M · ω))
    (hN : Probability.IsFilteredPoissonProcess ℱ r (fun t ω ↦ (M t ω : ℝ)) P)
    {U : Ω → ℝ≥0} (hU : Measurable U) (hU₀ : ∀ t, P (U ⁻¹' {t}) = 0) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ update (fun s ↦ (M s ω : ℝ)) (U ω) (-1) t
    let Y : Ω → Cadlag ℝ := fun ω ↦ ⟨fun t ↦ M t ω, (hM ω).isCadlag_natCast⟩
    IsLevyProcessInLaw X P ∧ ¬ IsLevyProcess X P ∧ IsLevyProcess (fun t ω ↦ Y ω t) P ∧
      (∀ t, (fun ω ↦ Y ω t) =ᵐ[P] X t) ∧
      ∀ Y' : Ω → Cadlag ℝ, (∀ t, (fun ω ↦ Y' ω t) =ᵐ[P] X t) → Y' =ᵐ[P] Y := by
  intro X Y
  have hYX (t : ℝ≥0) : (fun ω ↦ Y ω t) =ᵐ[P] X t :=
    (update_ae_eq_of_measure_zero (fun t ω ↦ (M t ω : ℝ)) U (fun _ ↦ -1) (hU₀ t)).symm
  refine ⟨hN.isLevyProcessInLaw.update hU hU₀ measurable_const, fun hX ↦ ?_,
    ⟨hN.isLevyProcessInLaw, .of_forall fun ω ↦ (Y ω).isCadlag⟩, hYX, fun Y' hY' ↦
    dense_univ.cadlag_ae_eq fun t _ ↦ (hY' t).trans (hYX t).symm⟩
  -- A càdlàg path of `X` would be the path of `M`, but it takes the value `-1`.
  have := hX.isProbabilityMeasure
  obtain ⟨ω, hω⟩ := hX.ae_isCadlag.exists
  have hXY : (⟨fun t ↦ X t ω, hω⟩ : Cadlag ℝ) = Y ω :=
    (dense_compl_singleton (U ω)).cadlag_eq fun t ht ↦ by
      simpa only [X, Y, Cadlag.coe_mk] using update_of_ne ht (-1) fun s ↦ (M s ω : ℝ)
  have hU : (-1 : ℝ) = M (U ω) ω := by
    simpa only [X, Y, Cadlag.coe_mk, update_self] using DFunLike.congr_fun hXY (U ω)
  linarith [(M (U ω) ω).cast_nonneg (α := ℝ)]

end TauCeti.Examples.LevyCadlagLaw
