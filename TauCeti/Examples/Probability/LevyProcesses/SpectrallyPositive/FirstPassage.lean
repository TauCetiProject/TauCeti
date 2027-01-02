/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Brownian
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.FirstPassage
import TauCeti.Probability.BrownianMotion.LogLaplace
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.InfinitelyDivisible.Gaussian
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Examples: first passage of spectrally positive Lévy processes below a level

Instances of `TauCeti.IsSpectrallyPositive.lintegral_exp_firstPassageBelow`, the Laplace transform
`E[e^{-q T_a}; T_a < ∞] = e^{-a Φ(q)}` of the first-passage time `T_a` below `-a`.

* For the drift `-c t` with `c > 0`, `T_a = ENNReal.ofReal (a / c)` for every real `a`. For
  `a, q ≥ 0` the transform is `e^{-q a / c}` and `Φ(q) = q / c`.
* For `√2 B`, with `B` a Brownian motion, the transform is `e^{-a √q}` for `a, q ≥ 0`.
* For `a > 0`, the level `-a` is passed with probability less than `1` if and only if the Laplace
  exponent takes a negative value on `(0, ∞)`. This is the case for `N t - c t`, with `N` a Poisson
  process of rate `r > c > 0`. So `T_a < ∞` cannot be omitted from the transform.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Cadlag
open scoped ENNReal NNReal

namespace TauCeti.Examples.SpectrallyPositive

/-- **A negative drift.** Let `x` be the path `t ↦ -c t` with `c > 0`. Its first-passage time below
`-a` is `ENNReal.ofReal (a / c)` for every real `a`, hence zero for `a ≤ 0`. The Laplace transform
of this deterministic time gives the right inverse `Φ(q) = q / c` for `q ≥ 0`. -/
example {c : ℝ} (hc : 0 < c) {x : Cadlag ℝ} (hx : ∀ t, x t = -c * t) :
    (∀ a, firstPassageBelow a x = ENNReal.ofReal (a / c)) ∧
      ∀ q, 0 ≤ q → logLaplaceRightInv ((Measure.dirac x).map fun y ↦ y 1) q = q / c := by
  have hT (a : ℝ) := firstPassageBelow_eq_ofReal_div_of_forall_eq_neg_mul (a := a) hc hx
  refine ⟨hT, fun q hq ↦ ?_⟩
  let P : Measure Unit := Measure.dirac ()
  have hTtrip : HasLevyTriplet (P.map fun _ : Unit ↦ x 1) (.gaussian (-c) 0) := by
    simp [P, hx]
  have hX : IsSpectrallyPositive (fun t (_ : Unit) ↦ x t) P :=
    (isSpectrallyPositive_iff (by simpa only [P, hx] using (IsLevyProcess.drift (P := P) (-c)))
      hTtrip).2 (by simp [hc])
  have hQ : IsSpectrallyPositive (fun t (y : Cadlag ℝ) ↦ y t) (Measure.dirac x) := by
    have hmap : P.map (fun _ : Unit ↦ x) = Measure.dirac x := by
      dsimp only [P]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [← hmap]
    exact ((measurable_const : Measurable fun _ : Unit ↦ x).isSpectrallyPositive_map_cadlag_iff
      (P := P)).2 hX
  let μ1 : Measure ℝ := (Measure.dirac x).map fun y : Cadlag ℝ ↦ y 1
  have hlin := hQ.lintegral_exp_firstPassageBelow (a := 1) (q := q) zero_le_one hq
  have hTmeas := Cadlag.measurable_firstPassageBelow 1
  have hf_meas : Measurable fun y : Cadlag ℝ ↦
      ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow 1 y).toReal))) := by fun_prop
  have hA_meas : MeasurableSet {y : Cadlag ℝ | Cadlag.firstPassageBelow 1 y ≠ ⊤} :=
    (Cadlag.measurable_firstPassageBelow 1 (measurableSet_singleton (⊤ : ℝ≥0∞))).compl
  have hx_mem : x ∈ {y : Cadlag ℝ | Cadlag.firstPassageBelow 1 y ≠ ⊤} := by
    simp only [Set.mem_ofPred_eq, hT 1]
    exact ENNReal.ofReal_ne_top
  have hLHS : ∫⁻ y in {y : Cadlag ℝ | Cadlag.firstPassageBelow 1 y ≠ ⊤},
      ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow 1 y).toReal)))
        ∂(Measure.dirac x) = ENNReal.ofReal (Real.exp (-(q * (1 / c)))) := by
    rw [setLIntegral_dirac' hf_meas hA_meas, ite_eq_left hx_mem, hT 1,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hLHS] at hlin
  have hExp : Real.exp (-(q * (1 / c))) =
      Real.exp (-(1 * logLaplaceRightInv μ1 q)) :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).mp hlin
  have hArg : -(q * (1 / c)) = -(1 * logLaplaceRightInv μ1 q) := Real.exp_injective hExp
  have hgoal : logLaplaceRightInv μ1 q = q / c := by
    linarith [hArg, div_eq_mul_one_div q c]
  simpa only [μ1] using hgoal

/-- **Brownian motion with variance `2 t`.** Let `Y` be a random càdlàg path such that almost surely
`Y t = √2 B t` for all `t`, for a Brownian motion `B`. Under its law, the Laplace transform of the
first-passage time below `-a` is `e^{-a √q}` for `a, q ≥ 0`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {Y : Ω → Cadlag ℝ} (hY : ∀ᵐ ω ∂P, ∀ t, Y ω t = √2 * B t ω)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    ∫⁻ x in {x | firstPassageBelow a x ≠ ⊤},
        ENNReal.ofReal (Real.exp (-(q * (firstPassageBelow a x).toReal))) ∂(P.map Y) =
      ENNReal.ofReal (Real.exp (-(a * √q))) := by
  -- Replace `B` by a version `W` with measurable coordinates and continuous paths, and `Y` by the
  -- measurable random path `Z` of `√2 W`.
  obtain ⟨W, hWm, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  let Z : Ω → Cadlag ℝ := fun ω ↦ ⟨fun t ↦ √2 * W t ω, (continuous_const.mul (hWc ω)).isCadlag⟩
  have hZ (ω : Ω) (t : ℝ≥0) : Z ω t = √2 * W t ω := rfl
  have hZm : Measurable Z :=
    Cadlag.measurable_iff_eval.2 fun t ↦ measurable_const.mul (hWm t).measurable
  have hYZ : Y =ᵐ[P] Z := by
    filter_upwards [hY, hWB] with ω hω hWω
    ext t
    rw [hω, hZ, hWω]
  have hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) (P.map Z) :=
    hZm.isSpectrallyPositive_map_cadlag_iff.2 <| by
      simpa [hZ] using hW.isSpectrallyPositive_affine (fun t ↦ (hWm t).measurable) 0
        (σ := √2) (by positivity)
  have hmap : (P.map Z).map (fun x : Cadlag ℝ ↦ x 1) = P.map fun ω ↦ √2 * W 1 ω :=
    Measure.map_map (Cadlag.measurable_eval 1) hZm
  have hΦ : logLaplaceRightInv (P.map fun ω ↦ √2 * W 1 ω) q = √q := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      hW.toIsPreBrownianReal.logLaplaceRightInv_map_const_mul √2 q
  rw [Measure.map_congr hYZ]
  simpa only [hmap, hΦ] using hQ.lintegral_exp_firstPassageBelow ha hq

/-- **Passage with probability less than `1`.** For `a > 0`, a spectrally positive Lévy process
passes below `-a` with probability less than `1` if and only if its Laplace exponent takes a
negative value on `(0, ∞)`. -/
example {Q : Measure (Cadlag ℝ)} (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    {a : ℝ} (ha : 0 < a) :
    Q {x | firstPassageBelow a x ≠ ⊤} < 1 ↔
      ∃ s, 0 < s ∧ logLaplace (Q.map fun x ↦ x 1) s < 0 := by
  exact hQ.measure_firstPassageBelow_ne_top_lt_one_iff ha

end TauCeti.Examples.SpectrallyPositive
