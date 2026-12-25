/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.Moments.Variance

/-!
# Taylor bounds for characteristic functions

Let `X` be a real random variable with mean `0` and second moment `1`, and `φ` the characteristic
function of its law. Mathlib's second-order Taylor expansion `taylor_charFun_two` says that
`φ(t) = 1 - t² / 2 + o(t²)` as `t → 0`. Absorbing the error into half of the quadratic term
gives `‖φ(t)‖ ≤ 1 - t² / 4 ≤ exp (-t² / 4)` for all `t` near `0`.

This bound dominates the powers `φ(u / √n)ⁿ` by the integrable function `exp (-u² / 4)` on the
window `|u| ≤ δ √n`, which is how the Fourier-analytic proofs of local limit theorems control
the frequencies between a fixed bound and a small multiple of `√n`.

For any centred law with finite second moment, the difference between its characteristic function
and `1 - t² E[X²] / 2` is also written exactly as the integral of the quadratic Taylor remainder.
This identity isolates the expectation calculation from pointwise bounds on that remainder.

For a centred law with finite third moment, integrating the pointwise cubic Taylor bound against
this identity gives `‖φ(t) - (1 - t² E[X²] / 2)‖ ≤ |t|³ E|X|³ / 6` for every real `t`. For a
general law with finite third moment, removing the mean phase gives the same error bound with
`1 - t² Var[X] / 2` and the third absolute central moment. Thus a uniform bound on the rows'
third absolute central moments makes this expansion uniform over the rows of a triangular array.

## Main results

* `MeasureTheory.eventually_norm_charFun_le_exp_neg_sq_div_four`: for `X` with `P[X] = 0` and
  `P[X ^ 2] = 1`, eventually near `0`, `‖φ(t)‖ ≤ exp (-(t² / 4))`.
* `MeasureTheory.exists_norm_charFun_mul_le_exp`: the same bound for the rescaled function
  `t ↦ φ(σ t)`, on an explicit window: `‖φ(σ t)‖ ≤ exp (-(σ² / 4) t²)` for `|t| ≤ δ`.
* `MeasureTheory.exists_norm_charFun_le_exp_neg_variance`: for `X` not necessarily centred,
  `‖φ(t)‖ ≤ exp (-(Var[X] / 4) t²)` near `0`.
* `MeasureTheory.MemLp.charFun_sub_one_sub_eq_integral`: the characteristic function of a
  centred law with finite second moment minus its quadratic approximation is the integral of the
  quadratic Taylor remainder.
* `MeasureTheory.MemLp.norm_charFun_sub_le_cube`: for a centred probability law with a finite
  third moment, `‖φ(t) - (1 - t² E[X²] / 2)‖ ≤ |t|³ E|X|³ / 6` for every real `t`.
* `MeasureTheory.MemLp.norm_charFun_mul_exp_neg_sub_le_cube`: for a probability law with a
  finite third moment, removing the mean phase leaves `1 - t² Var[X] / 2` with error at most
  `|t|³ E|X - E[X]|³ / 6` for every real `t`.
* `MeasureTheory.MemLp.norm_charFun_le_exp_neg_mul_sq`: for a probability law with a finite third
  moment, `‖φ(t)‖ ≤ exp (-Var[X] t² / 4)` on an explicit window around `0` that depends only on
  the variance and the third absolute central moment.
* `MeasureTheory.exists_eventually_forall_norm_charFun_le_exp`: for a family of probability laws
  with variances converging to `V > 0` and bounded third absolute central moments, eventually
  `‖φᵢ(t)‖ ≤ exp (-V t² / 8)` on a common window `|t| ≤ δ`.
* `MeasureTheory.hasDerivAt_charFun_zero`: for a law on `ℝ` with a first moment, `φ'(0)` is `I`
  times the mean.
* `MeasureTheory.deriv_charFun`: for a law on `ℝ` with a first moment,
  `φ'(t) = I * ∫ x, x * exp (t x i) ∂μ`.
* `MeasureTheory.deriv_deriv_charFun`: for a law on `ℝ` with a second moment,
  `φ''(t) = -∫ x, x ^ 2 * exp (t x i) ∂μ`.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 26, (26.5) with
  n = 2, p. 343.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), 103–252, the expansion (14.3) in the proof of
  Lemma 14.1, p. 158.
-/

public section

open Complex Filter
open scoped ProbabilityTheory Topology

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

/-- If `a ≤ 1` and `z` is within `a / 2` of `1 - a`, then `‖z‖ ≤ 1 - a / 2 ≤ exp (-a / 2)`. -/
private theorem norm_le_exp_neg_half_of_norm_sub_one_sub_le {z : ℂ} {a : ℝ} (ha : a ≤ 1)
    (h : ‖z - (1 - a)‖ ≤ a / 2) : ‖z‖ ≤ Real.exp (-(a / 2)) := by
  have hnorm : ‖(1 - a : ℂ)‖ = 1 - a := by
    exact_mod_cast Complex.norm_of_nonneg (sub_nonneg.2 ha)
  linarith [norm_le_norm_add_norm_sub' z (1 - a), Real.add_one_le_exp (-(a / 2))]

/-- The characteristic function of a real random variable with mean `0` and second moment `1`
satisfies `‖φ(t)‖ ≤ exp (-(t² / 4))` for all `t` near `0`. -/
theorem eventually_norm_charFun_le_exp_neg_sq_div_four (hX : AEMeasurable X P) (h0 : P[X] = 0)
    (h1 : P[X ^ 2] = 1) :
    ∀ᶠ t in 𝓝 0, ‖charFun (P.map X) t‖ ≤ Real.exp (-(t ^ 2 / 4)) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 ≤ 2 :=
    ((continuous_pow 2).tendsto' 0 0 (by simp)).eventually_le_const (by norm_num)
  filter_upwards [(taylor_charFun_two hX h0 h1).def (show (0 : ℝ) < 1 / 4 by norm_num), hsmall]
    with t ht ht2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at ht
  refine (norm_le_exp_neg_half_of_norm_sub_one_sub_le (a := t ^ 2 / 2) (by linarith) ?_).trans_eq
    (by ring_nf)
  push_cast
  linarith

/-- For a real random variable with mean `0` and second moment `1` and any `σ : ℝ`, the rescaled
characteristic function `t ↦ φ(σ t)` satisfies `‖φ(σ t)‖ ≤ exp (-(σ² / 4) t²)` on a window
`|t| ≤ δ` around the origin. -/
theorem exists_norm_charFun_mul_le_exp (hX : AEMeasurable X P) (h0 : P[X] = 0)
    (h1 : P[X ^ 2] = 1) (σ : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ t, |t| ≤ δ →
      ‖charFun (P.map X) (σ * t)‖ ≤ Real.exp (-(σ ^ 2 / 4) * t ^ 2) := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_norm_charFun_le_exp_neg_sq_div_four hX h0 h1)
  refine ⟨ε / (2 * (|σ| + 1)), by positivity, fun t ht ↦ (hball ?_).trans_eq (by ring_nf)⟩
  rw [Real.dist_0_eq_abs, abs_mul]
  calc |σ| * |t| ≤ (|σ| + 1) * (ε / (2 * (|σ| + 1))) := by
        gcongr
        linarith
    _ < ε := by field_simp; linarith

/-- For a real random variable `X`, the characteristic function `φ` of its law satisfies
`‖φ(t)‖ ≤ exp (-(Var[X] / 4) t²)` on a window `|t| ≤ δ` around the origin. No centring is needed,
since the modulus does not depend on the mean. If `X` is not square integrable, then `Var[X] = 0`
by Mathlib's convention and the bound is trivial. -/
theorem exists_norm_charFun_le_exp_neg_variance (hX : AEMeasurable X P) :
    ∃ δ > 0, ∀ t, |t| ≤ δ →
      ‖charFun (P.map X) t‖ ≤ Real.exp (-(Var[X; P] / 4) * t ^ 2) := by
  set V := Var[X; P]
  rcases (ProbabilityTheory.variance_nonneg X P).eq_or_lt with hV | hV
  · exact ⟨1, one_pos, fun t _ ↦ by simpa [V, ← hV] using norm_charFun_le_one t⟩
  have hX₂ := ProbabilityTheory.memLp_two_of_variance_ne_zero hX.aestronglyMeasurable hV.ne'
  have hsq : √V ^ 2 = V := Real.sq_sqrt hV.le
  -- `Z = (X - m) / √V` is standardized, and `‖φ(t)‖ = ‖ψ(√V t)‖` for its characteristic
  -- function `ψ`.
  set Z := fun ω ↦ (X ω - P[X]) / √V
  obtain ⟨δ, hδ, h⟩ := exists_norm_charFun_mul_le_exp (X := Z) (by fun_prop)
    (TauCeti.integral_sub_integral_div_sqrt_variance (hX₂.integrable one_le_two))
    (TauCeti.integral_sub_integral_div_sqrt_variance_sq hX hV.ne') √V
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hZ : (fun ω ↦ √V * Z ω) = fun ω ↦ X ω - P[X] := by
    ext ω
    have : √V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
    simp only [Z]
    field_simp
  rw [← Measure.norm_charFun_map_sub_const P X P[X], ← hZ, charFun_map_mul_comp (by fun_prop)]
  simpa only [hsq] using h t ht

/-- For a centred law with finite second moment, the error in the quadratic approximation of
its characteristic function is the integral of the quadratic Taylor remainder. -/
theorem MemLp.charFun_sub_one_sub_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (h0 : ∫ x, x ∂μ = 0) (t : ℝ) :
    charFun μ t - (1 - t ^ 2 * (∫ x, x ^ 2 ∂μ) / 2) =
      ∫ x, (cexp (↑(t * x) * I) - (1 + ↑(t * x) * I - ↑(t * x) ^ 2 / 2)) ∂μ := by
  have h1 : Integrable (fun x : ℝ ↦ (x : ℂ)) μ := (hμ.integrable one_le_two).ofReal
  have h2 : Integrable (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) μ := hμ.integrable_sq.ofReal
  have hexp : Integrable (fun x : ℝ ↦ cexp ((t : ℂ) * (x : ℂ) * I)) μ :=
    (TauCeti.integrable_exp_inner_mul_I (μ := μ) t).congr
      (ae_of_all _ fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  have hP1 : Integrable (fun x : ℝ ↦ 1 + (t * I) * x) μ :=
    (integrable_const _).add (h1.const_mul _)
  have hP2 : Integrable (fun x : ℝ ↦ (t ^ 2 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ)) μ :=
    h2.const_mul _
  have hP : Integrable (fun x : ℝ ↦ 1 + (t * I) * x - (t ^ 2 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ)) μ :=
    hP1.sub hP2
  have hE : ∫ x, (1 + (t * I) * x - (t ^ 2 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ)) ∂μ =
      1 - t ^ 2 * (∫ x, x ^ 2 ∂μ) / 2 := by
    rw [integral_sub hP1 hP2, integral_add (integrable_const _) (h1.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, h0]
    simp
    ring
  rw [charFun_apply_real, ← hE, ← integral_sub hexp hP]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; ring)

/-- For a centred probability law `μ` on `ℝ` with a finite third moment, the characteristic
function agrees with `1 - t² ∫ x² ∂μ / 2` up to `|t|³ ∫ |x|³ ∂μ / 6`. -/
theorem MemLp.norm_charFun_sub_le_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (h0 : ∫ x, x ∂μ = 0) (t : ℝ) :
    ‖charFun μ t - (1 - t ^ 2 * (∫ x, x ^ 2 ∂μ) / 2)‖ ≤
      |t| ^ 3 * (∫ x, |x| ^ 3 ∂μ) / 6 := by
  have h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ := by
    simpa only [id_eq, Real.norm_eq_abs] using hμ.integrable_norm_pow' (p := 3)
  rw [(hμ.mono_exponent (by norm_num)).charFun_sub_one_sub_eq_integral h0 t,
    mul_div_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h3.const_mul _) (ae_of_all _ fun x ↦ ?_)
  have h := TauCeti.norm_exp_ofReal_mul_I_sub_le_cube (t * x)
  rwa [abs_mul, mul_pow, mul_div_right_comm] at h

/-- For a probability law `μ` on `ℝ` with a finite third moment, removing its mean phase from the
characteristic function leaves the quadratic approximation `1 - t² Var[id; μ] / 2`, with error at
most `|t|³` times its third absolute central moment divided by `6`. The phase-adjusted function
`charFun μ t * cexp (-(t * ∫ x, x ∂μ) * I)` is the characteristic function of the pushforward
`μ.map (fun x ↦ x - ∫ y, y ∂μ)`, the law of `X - E[X]` for a random variable `X` with law `μ`. -/
theorem MemLp.norm_charFun_mul_exp_neg_sub_le_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (t : ℝ) :
    ‖charFun μ t * cexp (-(t * ∫ x, x ∂μ) * I) - (1 - t ^ 2 * Var[id; μ] / 2)‖ ≤
      |t| ^ 3 * (∫ x, |x - ∫ y, y ∂μ| ^ 3 ∂μ) / 6 := by
  set m : ℝ := ∫ x, x ∂μ with hm_def
  have hm : AEMeasurable (fun x : ℝ ↦ x - m) μ := by fun_prop
  have hν : MemLp id 3 (μ.map (fun x ↦ x - m)) := (hμ.sub (memLp_const m)).id_map
  have hmean : ∫ x, x ∂μ.map (fun x ↦ x - m) = 0 := by
    rw [integral_map hm (by fun_prop)]
    simpa only [average_eq_integral, id_eq, ← hm_def] using integral_sub_average μ id
  have hchar : charFun (μ.map (fun x ↦ x - m)) t = charFun μ t * cexp (-(t * m) * I) := by
    simp only [μ.charFun_mul_exp_neg_eq_charFun_map_add_const, sub_eq_add_neg]
  have hvar : (∫ x, x ^ 2 ∂μ.map (fun x ↦ x - m)) = Var[id; μ] := by
    rw [integral_map hm (by fun_prop), ProbabilityTheory.variance_eq_integral (by fun_prop)]
    simp only [id_eq, ← hm_def]
  have hthird : (∫ x, |x| ^ 3 ∂μ.map (fun x ↦ x - m)) =
      ∫ x, |x - m| ^ 3 ∂μ := by
    rw [integral_map hm (by fun_prop)]
  rw [← hchar, ← hvar, ← hthird]
  exact hν.norm_charFun_sub_le_cube hmean t

/-- **An explicit Gaussian bound near `0`.** For a probability law `μ` on `ℝ` with a finite third
moment and variance `σ²`, the characteristic function satisfies `‖φ(t)‖ ≤ exp (-σ² t² / 4)`
as soon as `σ² t² ≤ 2` and `|t|` times the third absolute central moment is at most `3 σ² / 2`.
The window depends on `μ` only through these two moments. -/
theorem MemLp.norm_charFun_le_exp_neg_mul_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) {t : ℝ} (ht : t ^ 2 * Var[id; μ] ≤ 2)
    (ht' : |t| * ∫ x, |x - ∫ y, y ∂μ| ^ 3 ∂μ ≤ 3 / 2 * Var[id; μ]) :
    ‖charFun μ t‖ ≤ Real.exp (-(Var[id; μ] / 4) * t ^ 2) := by
  set V := Var[id; μ]
  set M := ∫ x, |x - ∫ y, y ∂μ| ^ 3 ∂μ
  have hcube : |t| ^ 3 * M / 6 ≤ t ^ 2 * V / 4 := by
    rw [← sq_abs t]
    nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg |t|)]
  have h := (hμ.norm_charFun_mul_exp_neg_sub_le_cube t).trans hcube
  rw [μ.charFun_mul_exp_neg_eq_charFun_map_add_const] at h
  rw [← Measure.norm_charFun_map_add_const μ (-∫ x, x ∂μ)]
  refine (norm_le_exp_neg_half_of_norm_sub_one_sub_le (a := t ^ 2 * V / 2)
    (by linarith) ?_).trans_eq (by ring_nf)
  push_cast
  linarith

/-- **A Gaussian bound near `0`, uniform along a family of laws.** If the variances of probability
laws `ρ i` on `ℝ` tend to `V > 0` and their third absolute central moments are eventually finite
and at most `B`, then there is a window `|t| ≤ δ`, `δ > 0`, on which eventually
`‖charFun (ρ i) t‖ ≤ exp (-V t² / 8)`. -/
theorem exists_eventually_forall_norm_charFun_le_exp {ι : Type*} {l : Filter ι} {ρ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ρ i)] {V B : ℝ} (hV : 0 < V)
    (hvar : Tendsto (fun i ↦ Var[id; ρ i]) l (𝓝 V))
    (hB : ∀ᶠ i in l, MemLp id 3 (ρ i) ∧ ∫ x, |x - ∫ y, y ∂ρ i| ^ 3 ∂ρ i ≤ B) :
    ∃ δ, 0 < δ ∧
      ∀ᶠ i in l, ∀ t, |t| ≤ δ → ‖charFun (ρ i) t‖ ≤ Real.exp (-(V / 8) * t ^ 2) := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ^ 2 * (2 * V) < 2 := nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun δ : ℝ ↦ δ ^ 2 * (2 * V)).tendsto' 0 0 (by simp) |>.eventually
      (gt_mem_nhds two_pos))
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * B < 3 / 2 * (V / 2) := nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun δ : ℝ ↦ δ * B).tendsto' 0 0 (by simp) |>.eventually
      (gt_mem_nhds (by positivity)))
  obtain ⟨δ, hδ, hδV, hδB⟩ := (eventually_mem_nhdsWithin.and (h₁.and h₂)).exists
  have hδ : 0 < δ := Set.mem_Ioi.1 hδ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hB, hvar.eventually (lt_mem_nhds (half_lt_self hV)),
    hvar.eventually (gt_mem_nhds (by linarith : V < 2 * V))] with i hi hlow hup t ht
  have ht2 : t ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
  refine (hi.1.norm_charFun_le_exp_neg_mul_sq ?_ ?_).trans ?_
  · exact (mul_le_mul ht2 hup.le (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg δ)).trans
      hδV.le
  · exact (mul_le_mul ht hi.2 (integral_nonneg fun _ ↦ by positivity) hδ.le).trans
      (hδB.le.trans (by linarith))
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))

/-- The characteristic function of a finite measure `μ` on `ℝ` with integrable identity has
derivative `I * ∫ x, x ∂μ` at `0`. -/
theorem hasDerivAt_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    HasDerivAt (charFun μ) (I * ∫ x, x ∂μ) 0 := by
  have hmem : MemLp id ((1 : ℕ) : ENNReal) μ := by
    rwa [Nat.cast_one, memLp_one_iff_integrable]
  have hd := ((contDiff_charFun hmem).differentiable (by norm_num) 0).hasDerivAt
  rw [← iteratedDeriv_one, iteratedDeriv_charFun_zero hmem] at hd
  simpa only [pow_one] using hd

/-- The characteristic function of a finite measure `μ` on `ℝ` with integrable identity has
derivative `I * ∫ x, x * exp (t x i) ∂μ` at `t`. -/
theorem deriv_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    deriv (charFun μ) t = I * ∫ x, x * cexp (t * x * I) ∂μ := by
  rw [← iteratedDeriv_one,
    iteratedDeriv_charFun (by simpa using memLp_one_iff_integrable.2 hμ : MemLp id (1 : ℕ) μ)]
  simp only [pow_one]

/-- The characteristic function of a finite measure `μ` on `ℝ` with a second moment has second
derivative `-∫ x, x ^ 2 * exp (t x i) ∂μ` at `t`. -/
theorem deriv_deriv_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (t : ℝ) :
    deriv (deriv (charFun μ)) t = -∫ x, (x : ℂ) ^ 2 * cexp (t * x * I) ∂μ := by
  rw [← iteratedDeriv_one (f := charFun μ), ← iteratedDeriv_succ,
    iteratedDeriv_charFun (by simpa using hμ : MemLp id ((2 : ℕ) : ENNReal) μ)]
  simp [I_sq]

end MeasureTheory
