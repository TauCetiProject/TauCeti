/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.CentralLimitTheorem.CharFun
import TauCeti.Probability.Moments.Variance

/-!
# Pólya's characterization of the normal law

Let `X` and `Y` be independent real random variables with the same law. If `(X + Y) / √2` also has
this law, then it is centered Gaussian. A rotation through `π / 4` in a coordinate plane gives
this identity in law for a rotation-invariant random vector with independent coordinates.

No moments are assumed. Writing `φ` for the common characteristic function, we have
`φ(t / √n) ^ n = φ(t)` for every power of two `n`. At one nonzero frequency where `φ(t) ≠ 0`,
this bounds `(1 - ‖φ(u)‖²) / u²` along `u = t / √n`. By
`TauCeti.tendsto_one_sub_norm_charFun_sq_div_sq_atTop` the second moment must be finite.
The mean is then zero by the scaling identity, and the dyadic subsequence in the central
limit theorem `TauCeti.Probability.tendsto_charFun_mul_div_sqrt_pow` identifies the law.

## References

* G. Pólya, Math. Z. 18 (1923), as cited in W. Bryc, *The Normal Distribution:
  Characterizations with Applications*, Theorem 3.1.1, p. 35.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Real Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

private theorem charFun_div_sqrt_two_pow (hind : IndepFun X Y P) (hid : IdentDistrib X Y P P)
    (hstab : IdentDistrib (fun ω ↦ (X ω + Y ω) / √2) X P P) (t : ℝ) (k : ℕ) :
    charFun (P.map X) (t / √((2 ^ k : ℕ) : ℝ)) ^ (2 ^ k : ℕ) = charFun (P.map X) t := by
  have hstep (s : ℝ) : charFun (P.map X) (s / √2) ^ 2 = charFun (P.map X) s := by
    have hsum := hid.aemeasurable_fst.fun_add hid.aemeasurable_snd
    simpa only [div_eq_inv_mul, charFun_map_mul_comp hsum,
      hind.charFun_map_fun_add_eq_mul hid.aemeasurable_fst hid.aemeasurable_snd,
      Pi.mul_apply, ← hid.map_eq, ← sq] using congrArg (fun μ ↦ charFun μ s) hstab.map_eq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul', Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity),
      ← div_div, hstep, ih]

private theorem memLp_two_of_charFun_div_sqrt_two_pow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ (t : ℝ) (k : ℕ), charFun μ (t / √((2 ^ k : ℕ) : ℝ)) ^ (2 ^ k : ℕ) = charFun μ t) :
    MemLp id 2 μ := by
  by_contra hμ
  obtain ⟨t, ht, hφ⟩ : ∃ t : ℝ, t ≠ 0 ∧ charFun μ t ≠ 0 :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
      (continuous_charFun.continuousWithinAt.eventually_ne (by simp : charFun μ 0 ≠ 0))).exists
  have hlim : Tendsto (fun k : ℕ ↦ t / √((2 ^ k : ℕ) : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))), ?_⟩
    exact Eventually.of_forall fun k ↦ div_ne_zero ht (by positivity)
  obtain ⟨k, hk⟩ := ((TauCeti.tendsto_one_sub_norm_charFun_sq_div_sq_atTop hμ).comp
    hlim |>.eventually_gt_atTop (-Real.log (‖charFun μ t‖ ^ 2) / t ^ 2)).exists
  set n := 2 ^ k
  set u := t / √(n : ℝ)
  have hpow : (‖charFun μ u‖ ^ 2) ^ n = ‖charFun μ t‖ ^ 2 := by
    rw [pow_right_comm, ← norm_pow, h t k]
  have hu : 0 < ‖charFun μ u‖ ^ 2 := by
    have hne : charFun μ u ≠ 0 := ne_zero_pow (n := n) (by positivity) ((h t k).trans_ne hφ)
    positivity
  -- With a = ‖φ(u)‖², we have n (1 - a) ≤ -n log a = -log ‖φ(t)‖².
  have hu2 : u ^ 2 = t ^ 2 / n := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  apply hk.not_ge
  rw [Function.comp_apply, hu2, div_div_eq_mul_div, ← hpow, Real.log_pow]
  gcongr
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu)
    (Nat.cast_nonneg (α := ℝ) n)]

/-- **Pólya's theorem.** If the normalized sum of two independent identically distributed
real random variables has their common law, that law is centered Gaussian. This includes
the point mass at zero and requires no moment assumption. -/
public theorem ProbabilityTheory.IndepFun.hasLaw_gaussianReal_of_identDistrib_add_div_sqrt_two
    (hind : IndepFun X Y P) (hid : IdentDistrib X Y P P)
    (hstab : IdentDistrib (fun ω ↦ (X ω + Y ω) / √2) X P P) :
    HasLaw X (gaussianReal 0 Var[X; P].toNNReal) P := by
  have hpow := charFun_div_sqrt_two_pow hind hid hstab
  have hX : MemLp X 2 P := (memLp_map_measure_iff aestronglyMeasurable_id
    hid.aemeasurable_fst).1 (memLp_two_of_charFun_div_sqrt_two_pow hpow)
  have hInt := hX.integrable one_le_two
  have h0 : P[X] = 0 := by
    have h := hstab.integral_eq
    rw [integral_div, integral_add hInt (hid.integrable_iff.1 hInt), ← hid.integral_eq,
      div_eq_iff (by positivity)] at h
    exact (mul_eq_zero.mp (by linarith : P[X] * (2 - √2) = 0)).resolve_right
      (by linarith [Real.sqrt_two_lt_three_halves])
  refine ⟨hid.aemeasurable_fst, ?_⟩
  by_cases hv : Var[X; P] = 0
  · rw [Measure.map_congr (ae_eq_integral_of_variance_eq_zero hX hv), h0, hv]
    simp [Measure.map_const]
  let σ := √Var[X; P]
  have hσsq : σ ^ 2 = Var[X; P] := Real.sq_sqrt (variance_nonneg _ _)
  let Z := fun ω ↦ (X ω - P[X]) / σ
  have hZ : AEMeasurable Z P := by fun_prop
  have hscale (s : ℝ) : charFun (P.map Z) (σ * s) = charFun (P.map X) s := by
    rw [← charFun_map_mul_comp hZ]
    have hσ : σ ≠ 0 := ne_zero_pow two_ne_zero (hσsq.trans_ne hv)
    simp only [Z, h0, sub_zero, mul_div_cancel₀ _ hσ]
  apply Measure.ext_of_charFun
  funext t
  have hlim := TauCeti.Probability.tendsto_charFun_mul_div_sqrt_pow hZ
    (TauCeti.integral_sub_integral_div_sqrt_variance hInt)
    (TauCeti.integral_sub_integral_div_sqrt_variance_sq hid.aemeasurable_fst hv) σ t
  simp_rw [hscale, hσsq] at hlim
  have hdyadic := hlim.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  simp only [Function.comp_def, hpow] at hdyadic
  exact tendsto_nhds_unique tendsto_const_nhds hdyadic
