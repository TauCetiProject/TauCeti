/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Probability.LevyProcesses.Martingale
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LogLaplace
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet
import TauCeti.Probability.Martingale.ContinuousStopping.Dominated
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# First passage of a spectrally positive Lévy process below a level

A spectrally positive Lévy process has no negative jumps, so it passes below a level only
continuously. We consider the coordinate process on the space of real càdlàg paths under a law `Q`
for which it is spectrally positive, and its first-passage time `T_a` strictly below `-a`, `a ≥ 0`.

Almost surely, at every finite `T_a` with `a ≥ 0`, the path and its running infimum are equal to
`-a` (`TauCeti.IsSpectrallyPositive.ae_apply_firstPassageBelow`). The exceptional null set does not
depend on `a`, so the statement also applies at random levels.

Consequently the Laplace transform of `T_a` is explicit. Let `ψ(s) = log E e^{-s X_1}` be the
Laplace exponent and `Φ(q) = sup {s ≥ 0 | ψ(s) = q}` its right inverse
(`TauCeti.logLaplaceRightInv`). Then `E[e^{-q T_a}; T_a < ∞] = e^{-a Φ(q)}` for `a, q ≥ 0`
(`TauCeti.IsSpectrallyPositive.lintegral_exp_firstPassageBelow`). At `q = 0` this is the
probability `e^{-a Φ(0)}` that the process ever passes below `-a`
(`TauCeti.IsSpectrallyPositive.measure_firstPassageBelow_ne_top`). For `a = 0` the transform is
`1`. For `q > 0` it
follows by stopping the martingale `exp (-Φ(q) X_t - q t)` at `T_a`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Theorem 3.12, Corollary 3.13 and §8.1 (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §VII.1, in particular Theorem VII.1 (for the dual process `-X`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- **Continuous passage of a spectrally positive Lévy process.** Almost surely, for every `a ≥ 0`
whose level `-a` the path passes strictly below, the path and its running infimum are equal to `-a`
at the first-passage time. For `a < 0` this fails, since the path starts at `0 < -a`, so that its
first-passage time is `0`. -/
theorem IsSpectrallyPositive.ae_apply_firstPassageBelow {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) :
    ∀ᵐ x ∂Q, ∀ a : ℝ, 0 ≤ a → Cadlag.firstPassageBelow a x ≠ ⊤ →
      x (Cadlag.firstPassageBelow a x).toNNReal = -a ∧
        Cadlag.runningInf x (Cadlag.firstPassageBelow a x).toNNReal = -a := by
  filter_upwards [hQ.ae_leftLim_le, hQ.isLevyProcess.ae_eval_zero] with x hx h0 a ha h
  have hpass := Cadlag.apply_firstPassageBelow (hx _) (by simpa [h0] using ha) h
  exact ⟨hpass, (Cadlag.runningInf_firstPassageBelow a x).trans hpass⟩

/-- For a spectrally positive coordinate process under `Q` and `q ≥ 0`, there is a filtration
relative to which `exp (-Φ(q) x t - q t)` is a martingale and the first passage below `-a` is a
stopping time. -/
private theorem exists_martingale_exp_firstPassageBelow {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {a q : ℝ} (hq : 0 ≤ q) :
    ∃ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag ℝ)),
      Martingale (fun t (x : Cadlag ℝ) ↦
        Real.exp (-logLaplaceRightInv (Q.map fun y ↦ y 1) q * x t - t * q)) ℱ Q ∧
      IsStoppingTime ℱ fun x ↦ Cadlag.firstPassageBelow a x := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  let μ1 : Measure ℝ := Q.map fun x : Cadlag ℝ => x 1
  let s : ℝ := logLaplaceRightInv μ1 q
  have hs : 0 ≤ s := logLaplaceRightInv_nonneg μ1 q
  obtain ⟨T, hTr⟩ := hQ.isLevyProcess.exists_hasLevyTriplet
  have hν : ∀ᵐ y ∂T.levyMeasure, 0 ≤ y := hQ.ae_nonneg_levyMeasure hTr
  have hψ : tripletLogLaplace T s = q := by
    have h1 := (hQ.logLaplace_map_eq hTr 1 (s := s) hs).2
    have h2 := (hQ.logLaplaceRightInv_spec).1 q hq
    simpa only [NNReal.coe_one, one_mul] using h1.symm.trans h2
  obtain ⟨hℱ, hind, hstop⟩ :=
    (Cadlag.canonicalFiltration ℝ).isStoppingTime_firstPassageBelow (Q := Q)
      (Cadlag.adapted_canonicalFiltration ℝ).stronglyAdapted
      fun s t hst ↦ hQ.isLevyProcess.hasIndepIncrements.indep_comap_sub_canonicalFiltration
        hQ.isLevyProcess.ae_eval_zero hst
  refine ⟨(Cadlag.canonicalFiltration ℝ).rightCont, ?_, hstop a⟩
  have h := hQ.isLevyProcess.martingale_exp_neg_mul_sub_mul_tripletLogLaplace
    hℱ hind hTr hν hs
  simpa only [hψ, s, μ1] using h

/-- For a spectrally positive coordinate process and `a, q, s ≥ 0`, the exponential process
`exp (-s x t - q t)` stopped at the first passage below `-a` is bounded by `exp (a s)` almost
surely at every fixed time. -/
private theorem ae_stoppedProcess_exp_le {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    {a q s : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    ∀ t : ℝ≥0, ∀ᵐ x ∂Q,
      ‖MeasureTheory.stoppedProcess (fun t (x : Cadlag ℝ) ↦ Real.exp (-s * x t - t * q))
        (fun x ↦ Cadlag.firstPassageBelow a x) t x‖ ≤ Real.exp (a * s) := by
  intro t
  filter_upwards [hQ.ae_leftLim_le, hQ.isLevyProcess.ae_eval_zero] with x hx h0
  let τ : WithTop ℝ≥0 := Cadlag.firstPassageBelow a x
  let u : ℝ≥0 := min (τ.untopD t) t
  have hu_le : (u : WithTop ℝ≥0) ≤ τ :=
    (WithTop.coe_le_coe.2 (min_le_left _ _)).trans (WithTop.coe_untopD_le τ t)
  have hxu : -a ≤ x u :=
    Cadlag.le_apply_of_le_firstPassageBelow (x := x) (a := a) (t := u) (hx u)
      (by rwa [h0, neg_nonpos]) hu_le
  rw [stoppedProcess_of_eq (t := τ) rfl, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have hsneg : -s ≤ 0 := by linarith
  have hb := mul_le_mul_of_nonpos_left hxu hsneg
  nlinarith [NNReal.coe_nonneg u]

/-- For a spectrally positive coordinate process and `a ≥ 0`, almost surely on `{T_a < ∞}` the
stopped exponential is `exp (a s) exp (-q T_a)`. -/
private theorem ae_stoppedValue_exp_eq {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {a q s : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ x ∂Q, x ∈ {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤} →
      stoppedValue (fun t (x : Cadlag ℝ) ↦ Real.exp (-s * x t - t * q))
        (fun x ↦ Cadlag.firstPassageBelow a x) x =
        Real.exp (a * s) * Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal)) := by
  filter_upwards [hQ.ae_apply_firstPassageBelow] with x hx hmem
  let τ : Cadlag ℝ → ℝ≥0∞ := fun x => Cadlag.firstPassageBelow a x
  have hmem' : Cadlag.firstPassageBelow a x ≠ ⊤ := hmem
  have hτ : τ x = (ENNReal.toNNReal (τ x) : WithTop ℝ≥0) :=
    (ENNReal.coe_toNNReal hmem').symm
  have hxT : x (ENNReal.toNNReal (τ x)) = -a := (hx a ha hmem').1
  have hexponent : -s * (-a) - (τ x).toReal * q = a * s + -(q * (τ x).toReal) := by ring
  rw [stoppedValue_of_eq hτ, hxT, ENNReal.coe_toNNReal_eq_toReal, hexponent, Real.exp_add]

/-- **Optional stopping at the passage time.** For a spectrally positive coordinate process and
`a, s ≥ 0`, `q > 0`, if the exponential process is a martingale and `T_a` is a stopping time in
the same filtration, then the stopped exponential integrates over `{T_a < ∞}` to `1`. -/
private theorem setIntegral_exp_firstPassageBelow_eq_one {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q)
    {a q s : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hs : 0 ≤ s)
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag ℝ))}
    (hmart : Martingale (fun t (x : Cadlag ℝ) ↦ Real.exp (-s * x t - t * q)) ℱ Q)
    (hstop : IsStoppingTime ℱ fun x ↦ Cadlag.firstPassageBelow a x) :
    ∫ x in {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤},
      Real.exp (a * s) * Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal)) ∂Q = 1 := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  let M : ℝ≥0 → Cadlag ℝ → ℝ := fun t x => Real.exp (-s * x t - t * q)
  let τ : Cadlag ℝ → WithTop ℝ≥0 := fun x => Cadlag.firstPassageBelow a x
  have hM : Martingale M ℱ Q := hmart
  have hcont : ∀ᵐ x ∂Q, IsRightContinuous (M · x) := by
    refine .of_forall fun x => ?_
    refine (x.isCadlag.isRightContinuous.continuous_comp₂ continuous_id.isRightContinuous
      (φ := fun u : ℝ => fun v : ℝ≥0 => Real.exp (-s * u - (v : ℝ) * q)) ?_)
    fun_prop
  have htop : ∀ᵐ x ∂Q, τ x = ⊤ → Tendsto (M · x) atTop (𝓝 0) := by
    refine .of_forall fun x hx => ?_
    have hxa : ∀ t : ℝ≥0, -a ≤ x t := Cadlag.firstPassageBelow_eq_top_iff.1 hx
    have ht := (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_mul_const_of_neg (neg_lt_zero.mpr hq)
    have hbound : Tendsto (fun t : ℝ≥0 ↦ a * s - (t : ℝ) * q) atTop atBot := by
      simpa only [sub_eq_add_neg, mul_neg, id_eq] using
        tendsto_atBot_add_const_left atTop (a * s) ht
    refine Real.tendsto_exp_comp_nhds_zero.2 (tendsto_atBot_mono (fun t ↦ ?_) hbound)
    have hxt := mul_le_mul_of_nonpos_left (hxa t) (neg_nonpos.mpr hs)
    nlinarith only [hxt]
  have hopt := hM.setIntegral_stoppedValue_eq_of_norm_stoppedProcess_le
    hcont hstop htop (integrable_const (Real.exp (a * s))) (ae_stoppedProcess_exp_le hQ ha hq.le hs)
  have hRHS : ∫ x, M ⊥ x ∂Q = 1 := by
    have hfun : (fun x => M ⊥ x) =ᵐ[Q] fun _ => (1 : ℝ) :=
      hQ.isLevyProcess.ae_eval_zero.mono fun x hx => by
        dsimp only [M]
        rw [bot_eq_zero, hx]
        norm_num
    rw [integral_congr_ae hfun]
    simp
  have hA_meas : MeasurableSet {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤} :=
    hstop.measurableSet_eq_top.compl
  have hmain := setIntegral_congr_ae hA_meas
    (ae_stoppedValue_exp_eq (Q := Q) (q := q) (s := s) hQ ha)
  rw [← hmain, ← hRHS]
  exact hopt

/-- Under a finite measure and for `q ≥ 0`, the nonnegative integral of `exp (-q T_a)` over
`{T_a < ∞}` is the image of the corresponding Bochner integral in `ℝ≥0∞`. -/
private theorem lintegral_ofReal_exp_eq_ofReal_integral {Q : Measure (Cadlag ℝ)}
    [IsFiniteMeasure Q] {a q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ x in {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤},
        ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal))) ∂Q =
      ENNReal.ofReal (∫ x in {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤},
        Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal)) ∂Q) := by
  let μ := Q.restrict {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤}
  let T : Cadlag ℝ → ℝ≥0 := fun x ↦ (Cadlag.firstPassageBelow a x).toNNReal
  have hT : Measurable T := (Cadlag.measurable_firstPassageBelow a).ennreal_toNNReal
  have hg := (integrable_exp_neg_mul (μ.map T) hq).comp_aemeasurable hT.aemeasurable
  simpa only [Function.comp_apply, μ, T, ENNReal.coe_toNNReal_eq_toReal] using
    (ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm

/-- The case `q > 0` of `TauCeti.IsSpectrallyPositive.lintegral_exp_firstPassageBelow`. The
martingale `exp (-Φ(q) x t - q t)` stopped at the passage time is at most `exp (a Φ(q))`, and it
tends to `0` on the paths that never pass below `-a`. -/
private theorem IsSpectrallyPositive.lintegral_exp_firstPassageBelow_of_pos {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 < q) :
    ∫⁻ x in {x | Cadlag.firstPassageBelow a x ≠ ⊤},
        ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal))) ∂Q =
      ENNReal.ofReal (Real.exp (-(a * logLaplaceRightInv (Q.map fun x ↦ x 1) q))) := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  let μ1 : Measure ℝ := Q.map fun x : Cadlag ℝ => x 1
  let s : ℝ := logLaplaceRightInv μ1 q
  have hs : 0 ≤ s := logLaplaceRightInv_nonneg μ1 q
  obtain ⟨ℱ, hmart, hstop⟩ := exists_martingale_exp_firstPassageBelow (a := a) hQ hq.le
  have hmart' : Martingale (fun t (x : Cadlag ℝ) ↦ Real.exp (-s * x t - t * q)) ℱ Q := by
    simpa only [s, μ1] using hmart
  have hInt := setIntegral_exp_firstPassageBelow_eq_one hQ ha hq hs hmart' hstop
  have hInt' : ∫ x, Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal)) ∂(Q.restrict
      {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤}) = Real.exp (-(a * s)) := by
    have hconst : Real.exp (a * s) *
        ∫ x, Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal)) ∂(Q.restrict
          {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤}) = 1 := by
      rw [← integral_const_mul]
      exact hInt
    rw [Real.exp_neg]
    exact ((mul_eq_one_iff_inv_eq₀ (Real.exp_ne_zero _)).mp hconst).symm
  have hlin := lintegral_ofReal_exp_eq_ofReal_integral (Q := Q) (a := a) (q := q) hq.le
  rw [hInt'] at hlin
  simpa only [s, μ1] using hlin

/-- As the discounts decrease to zero, the Laplace integrals over finite passage tend to
the measure of the finite-passage event. -/
private theorem tendsto_lintegral_exp_firstPassageBelow_zero {Q : Measure (Cadlag ℝ)}
    {a : ℝ} {ε : ℕ → ℝ} (hε : Antitone ε) (hε₀ : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤},
        ENNReal.ofReal (Real.exp (-(ε n * (Cadlag.firstPassageBelow a x).toReal))) ∂Q)
      atTop (𝓝 (Q {x | Cadlag.firstPassageBelow a x ≠ ⊤})) := by
  let μ := Q.restrict {x : Cadlag ℝ | Cadlag.firstPassageBelow a x ≠ ⊤}
  let T : Cadlag ℝ → ℝ≥0 := fun x ↦ (Cadlag.firstPassageBelow a x).toNNReal
  have hT : Measurable T := (Cadlag.measurable_firstPassageBelow a).ennreal_toNNReal
  have hlim := tendsto_lintegral_ofReal_exp_mul (σ := μ.map T) (q := fun _ ↦ 1)
    hε hε₀ aemeasurable_const
  have hmap (n : ℕ) :
      ∫⁻ p, ENNReal.ofReal (Real.exp (-(ε n * (p : ℝ)))) ∂(μ.map T) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(ε n * (Cadlag.firstPassageBelow a x).toReal))) ∂μ := by
    rw [lintegral_map (by fun_prop) hT]
    simp only [T, ENNReal.coe_toNNReal_eq_toReal]
  simpa only [mul_one, hmap, ENNReal.ofReal_one, lintegral_one, Measure.map_apply hT
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, μ] using hlim

/-- **Laplace transform of the first passage below a level.** Let the coordinate process be a
spectrally positive Lévy process under `Q`, let `T_a` be its first-passage time strictly below `-a`,
and let `Φ` be the right inverse of its Laplace exponent. Then
`E[e^{-q T_a}; T_a < ∞] = e^{-a Φ(q)}` for all `a, q ≥ 0`. At `q = 0` the left side is the
probability of finite passage. At `a = 0` the transform equals `1` for every `q ≥ 0`. -/
theorem IsSpectrallyPositive.lintegral_exp_firstPassageBelow {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) :
    ∫⁻ x in {x | Cadlag.firstPassageBelow a x ≠ ⊤},
        ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal))) ∂Q =
      ENNReal.ofReal (Real.exp (-(a * logLaplaceRightInv (Q.map fun x ↦ x 1) q))) := by
  by_cases hq0 : q = 0
  · subst q
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hεpos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
    have hε : Antitone ε := by
      intro n m hnm
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hε_right : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hε₀, .of_forall hεpos⟩
    let μ1 : Measure ℝ := Q.map fun x : Cadlag ℝ => x 1
    have hΦ0 : ContinuousWithinAt (logLaplaceRightInv μ1) (Ioi 0) 0 :=
      (((hQ.logLaplaceRightInv_spec).2.2.1).continuousWithinAt (by simp)).mono
        fun _ hx => le_of_lt hx
    have harg : Tendsto (fun n ↦ -(a * logLaplaceRightInv μ1 (ε n))) atTop
        (𝓝 (-(a * logLaplaceRightInv μ1 0))) :=
      ((hΦ0.tendsto.comp hε_right).const_mul a).neg
    have hlim := tendsto_lintegral_exp_firstPassageBelow_zero (Q := Q) (a := a) hε hε₀
    have hval := tendsto_nhds_unique hlim
      ((ENNReal.tendsto_ofReal harg.rexp).congr fun n ↦
        (hQ.lintegral_exp_firstPassageBelow_of_pos ha (hεpos n)).symm)
    simpa only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one, μ1]
      using hval
  · exact IsSpectrallyPositive.lintegral_exp_firstPassageBelow_of_pos hQ ha
      (lt_of_le_of_ne hq (Ne.symm hq0))

/-- **Probability of passing below a level.** A spectrally positive Lévy process passes strictly
below `-a`, `a ≥ 0`, with probability `e^{-a Φ(0)}`, where `Φ(0)` is the largest zero on `[0, ∞)` of
its Laplace exponent. -/
theorem IsSpectrallyPositive.measure_firstPassageBelow_ne_top {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {a : ℝ} (ha : 0 ≤ a) :
    Q {x | Cadlag.firstPassageBelow a x ≠ ⊤} =
      ENNReal.ofReal (Real.exp (-(a * logLaplaceRightInv (Q.map fun x ↦ x 1) 0))) := by
  have h0 := hQ.lintegral_exp_firstPassageBelow ha le_rfl
  have hLHS : ∫⁻ x in {x | Cadlag.firstPassageBelow a x ≠ ⊤},
      ENNReal.ofReal (Real.exp (-(0 * (Cadlag.firstPassageBelow a x).toReal))) ∂Q =
      Q {x | Cadlag.firstPassageBelow a x ≠ ⊤} := by
    simpa only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one] using
      setLIntegral_one (μ := Q) {x | Cadlag.firstPassageBelow a x ≠ ⊤}
  rw [hLHS] at h0
  exact h0

/-- For a spectrally positive coordinate process and `a > 0`, the probability of passing below
`-a` is less than one exactly when the Laplace exponent of its time-one law is negative at some
positive argument. At `a = 0` the passage probability is one. -/
theorem IsSpectrallyPositive.measure_firstPassageBelow_lt_one_iff {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {a : ℝ} (ha : 0 < a) :
    Q {x | Cadlag.firstPassageBelow a x ≠ ⊤} < 1 ↔
      ∃ s, 0 < s ∧ logLaplace (Q.map fun x ↦ x 1) s < 0 := by
  rw [hQ.measure_firstPassageBelow_ne_top ha.le, ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  rw [neg_lt_zero, mul_pos_iff_of_pos_left ha]
  exact (hQ.logLaplaceRightInv_spec).2.2.2.2

end TauCeti
