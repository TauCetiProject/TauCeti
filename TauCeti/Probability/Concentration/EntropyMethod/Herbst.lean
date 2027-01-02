/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Exp
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Herbst's argument for a single random variable

If the entropy of `exp (t Z)` is at most `(t² v / 2) E exp (t Z)` for every `t > 0`, then
`Z - E Z` is sub-Gaussian on the right with variance proxy `v`, that is
`E exp (t (Z - E Z)) ≤ exp (v t² / 2)` for every `t ≥ 0`. This is the step from an entropy
bound to a moment generating function bound through which logarithmic Sobolev inequalities,
and the modified logarithmic Sobolev inequalities on product spaces, yield concentration.

Writing `ψ(t) = log E exp (t (Z - E Z))`, the entropy bound is the differential inequality
`t ψ'(t) - ψ(t) ≤ v t² / 2`, and `ψ(t) / t → 0` as `t → 0⁺` because the right derivative of the
cumulant generating function at `0` is the mean (`TauCeti.tendsto_cgf_div_nhdsGT_zero`). The
comparison lemma `TauCeti.le_mul_integral_of_differential_ineq` with `f(t) = t` and constant
right side `v / 2` then gives `ψ(t) ≤ v t² / 2`.

## Main results

* `TauCeti.entropy_exp_mul_div_mgf_eq`: at interior rates, dividing the entropy of `exp (t X)` by
  `E exp (t X)` gives `t K′(t) - K(t)` for the cumulant generating function `K`;
* `TauCeti.integrable_of_entropy_le`: the entropy bound makes `X` integrable;
* `TauCeti.cgf_le_of_entropy_le`: Herbst's argument in the form `cgf X μ t ≤ t E X + v t² / 2`;
* `TauCeti.cgf_le_of_entropy_le_integral_mul`: the same with a random variance proxy `V`. If the
  entropy of `exp (s X)` is at most `s² E[V exp (s X)]` for `0 < s < t`, then
  `cgf X μ t ≤ t E X + t² / (a - t²) cgf V μ a` for `a > t²`;
* `TauCeti.hasSubgammaMGF_zero_of_entropy_le`: Herbst's argument in the form
  `HasSubgammaMGF (Z - E Z) v 0`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), Proposition 6.1 (p. 169) and (6.2).
* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University (2016),
  Lemma 3.13 (p. 56).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- At an interior point of the exponential-integrability domain, the entropy of `exp (t X)`
divided by its expectation is `t K′(t) - K(t)`, where `K` is the cumulant generating function
of `X` (BLM (6.2)). This also holds for the zero measure, when both sides vanish. -/
theorem entropy_exp_mul_div_mgf_eq {t : ℝ} (ht : t ∈ interior (integrableExpSet X μ)) :
    μ.entropy (fun ω ↦ exp (t * X ω)) / mgf X μ t =
      t * deriv (cgf X μ) t - cgf X μ t := by
  rw [entropy_exp_mul_eq, deriv_cgf ht, cgf]
  by_cases h : mgf X μ t = 0
  · simp only [h, div_zero, mul_zero, log_zero, sub_zero]
  field_simp

-- This is the integrability under which the entropy of `exp (t X)` is meaningful.
private theorem integrable_exp_mul_mul_log {t : ℝ} (ht : t ∈ interior (integrableExpSet X μ)) :
    Integrable (fun ω ↦ exp (t * X ω) * log (exp (t * X ω))) μ := by
  refine ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1).const_mul t).congr
    (.of_forall fun ω ↦ ?_)
  simp only [log_exp, pow_one]
  ring

/-- At an interior point of the exponential-integrability domain, the entropy of `exp (t X)` under
a probability measure is nonnegative. -/
theorem entropy_exp_mul_nonneg [IsProbabilityMeasure μ] {t : ℝ}
    (ht : t ∈ interior (integrableExpSet X μ)) : 0 ≤ μ.entropy (fun ω ↦ exp (t * X ω)) :=
  μ.entropy_nonneg (.of_forall fun _ ↦ (exp_pos _).le) (interior_subset ht)
    (integrable_exp_mul_mul_log ht)

/-- If `exp (t X)` is integrable for some `t > 0` and `Ent(exp (s X)) ≤ (s² v / 2) E exp (s X)` for
`0 < s < t`, then `X` is integrable. The exponential moment controls only the positive part of `X`;
the entropy bound controls the negative part. -/
theorem integrable_of_entropy_le [IsProbabilityMeasure μ] {v t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hent : ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * X ω)) ≤ s ^ 2 * v / 2 * mgf X μ s) :
    Integrable X μ := by
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ interior (integrableExpSet X μ) :=
    Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint hs
  have hM (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < mgf X μ s := mgf_pos (interior_subset (hi s hs))
  -- The entropy bound says that `cgf X μ s / s - v / 2 * s` is nonincreasing.
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r ↦ cgf X μ r / r - v / 2 * r)
      ((deriv (cgf X μ) s * s - cgf X μ s * 1) / s ^ 2 - v / 2 * 1) s :=
    ((analyticAt_cgf (hi s hs)).differentiableAt.hasDerivAt.div (hasDerivAt_id' s) hs.1.ne').sub
      ((hasDerivAt_id' s).const_mul _)
  have hanti : AntitoneOn (fun r ↦ cgf X μ r / r - v / 2 * r) (Ioo 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 t)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
    · exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      have h := hent s hs
      rw [← div_le_iff₀ (hM s hs), entropy_exp_mul_div_mgf_eq (hi s hs)] at h
      rw [(hd s hs).deriv, sub_nonpos, div_le_iff₀ (pow_pos hs.1 2)]
      linarith
  -- Hence `cgf X μ s / s` is bounded below near zero, and nonnegativity of entropy carries this
  -- over to the derivative of the moment generating function.
  have hr : t / 2 ∈ Ioo 0 t := ⟨half_pos ht, half_lt_self ht⟩
  set c := cgf X μ (t / 2) / (t / 2) - v / 2 * (t / 2) - |v / 2| * t
  have hM₀ : Tendsto (mgf X μ) (𝓝[>] 0) (𝓝 1) := by
    rw [← mgf_zero (X := X) (μ := μ)]
    exact ((continuousOn_mgf_Icc (by simp) hint 0 ⟨le_rfl, ht.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self)).tendsto
  refine Frequently.integrable_of_le_deriv_mgf (b := c - 1) (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT hr.1, (hM₀.const_mul c).eventually
    (eventually_gt_nhds (by linarith : c - 1 < c * 1))] with s hs hb
  have hs' : s ∈ Ioo 0 t := ⟨hs.1, hs.2.trans hr.2⟩
  refine ⟨interior_subset (hi s hs'), hb.le.trans ?_⟩
  have hv : -(|v / 2| * t) ≤ v / 2 * s :=
    (neg_le_neg (mul_le_mul_of_nonneg_left hs'.2.le (abs_nonneg _))).trans
      ((neg_mul _ _).symm.trans_le (mul_le_mul_of_nonneg_right (neg_abs_le _) hs.1.le))
  have hc : c ≤ cgf X μ s / s := by
    have h := hanti hs' hr hs.2.le
    beta_reduce at h
    simp only [c]
    linarith
  have hE := entropy_exp_mul_nonneg (hi s hs')
  rw [entropy_exp_mul_eq, ← deriv_mgf (hi s hs'), sub_nonneg] at hE
  refine (mul_le_mul_of_nonneg_right hc (hM s hs').le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hs.1, cgf]
  linarith

/-- **Herbst's argument on a finite interval.** If the exponential moment at `t ≥ 0` is finite
and `Ent(exp (s X)) ≤ (s² v / 2) E exp (s X)` for `0 < s < t`, then
`cgf X μ t ≤ t E X + v t² / 2`. No entropy estimate at the endpoint is required. For `t > 0` the
variable `X` is integrable by `TauCeti.integrable_of_entropy_le`. -/
theorem cgf_le_of_entropy_le [IsProbabilityMeasure μ] {v t : ℝ}
    (ht : 0 ≤ t) (hint : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hent : ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * X ω)) ≤ s ^ 2 * v / 2 * mgf X μ s) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + v * t ^ 2 / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hX := integrable_of_entropy_le ht hint hent
  set m := ∫ ω, X ω ∂μ
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ interior (integrableExpSet X μ) :=
    interior_mono (s := Ioo 0 t)
      (fun r hr ↦ integrable_exp_mul_of_nonneg_of_le hint hr.1.le hr.2.le)
      (by rwa [interior_Ioo])
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r ↦ cgf X μ r - r * m) (deriv (cgf X μ) s - 1 * m) s :=
    (analyticAt_cgf (hi s hs)).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' s).mul_const m)
  have hlim : Tendsto (fun s ↦ (cgf X μ s - s * m) / s) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_cgf_div_nhdsGT_zero hX ht hint).sub_const m
    rw [sub_self] at h
    refine (tendsto_congr' ?_).1 h
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  have key := le_mul_integral_of_differential_ineq (a := 0) (b := t) (f := fun s ↦ s)
    (G := fun s ↦ cgf X μ s - s * m) (g := fun _ ↦ v / 2) differentiableOn_id
    (fun s hs ↦ hs.1) (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ ?_)
  · -- Continuity from the left holds even at the boundary of the moment domain.
    have hm := (continuousOn_mgf_Icc (a := 0) (by simp) hint t ⟨ht.le, le_rfl⟩)
      |>.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self)
    have hc : Tendsto (cgf X μ) (𝓝[<] t) (𝓝 (cgf X μ t)) :=
      hm.tendsto.log (mgf_pos hint).ne'
    refine le_of_tendsto_of_tendsto hc
      (Continuous.continuousWithinAt (f := fun s : ℝ ↦ s * m + v * s ^ 2 / 2) (by fun_prop)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have h := key s hs
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    linarith
  · have hM := mgf_pos (integrable_exp_mul_of_nonneg_of_le hint hs.1.le hs.2.le)
    have h := hent s hs
    rw [← div_le_iff₀ hM, entropy_exp_mul_div_mgf_eq (hi s hs)] at h
    rw [(hd s hs).deriv, deriv_id'']
    linarith

/-- **Herbst's argument with a random variance proxy.** Let `exp (t X)` be integrable under a
probability measure for some `t ≥ 0`, and let `V` be an integrable random variable with
`Ent(exp (s X)) ≤ s² E[V exp (s X)]` for `0 < s < t`. If `exp (a V)` is integrable for some
`a > t²`, then `log E exp (t X) ≤ t E X + t² / (a - t²) log E exp (a V)`.

The proof is adapted from LML (https://github.com/anhhuyalex/LML at commit
6c037057513cac7e76bc8429ae9788262618ae17, Apache 2.0),
`LeanMachineLearning/ForMathlib/Probability/Moments/EntropyExpBounds.lean`, where `X` is assumed
integrable and `V` nonnegative. -/
theorem cgf_le_of_entropy_le_integral_mul [IsProbabilityMeasure μ] {a t : ℝ}
    (ht : 0 ≤ t) (hint : Integrable (fun ω ↦ exp (t * X ω)) μ) (ha : t ^ 2 < a) {V : Ω → ℝ}
    (hV : Integrable V μ) (hVa : Integrable (fun ω ↦ exp (a * V ω)) μ)
    (hent : ∀ s ∈ Ioo 0 t,
      μ.entropy (fun ω ↦ exp (s * X ω)) ≤ s ^ 2 * ∫ ω, V ω * exp (s * X ω) ∂μ) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + t ^ 2 / (a - t ^ 2) * cgf V μ a := by
  refine (cgf_le_of_entropy_le (v := 2 * (cgf V μ a / (a - t ^ 2))) ht hint
    fun s hs ↦ ?_).trans_eq (by ring)
  have hsi : s ∈ interior (integrableExpSet X μ) :=
    Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint hs
  have hes : Integrable (fun ω ↦ exp (s * X ω)) μ := interior_subset hsi
  have hlog := integrable_exp_mul_mul_log hsi
  have hpos : 0 ≤ᵐ[μ] fun ω ↦ exp (s * X ω) := .of_forall fun ω ↦ (exp_pos _).le
  have hE := entropy_exp_mul_nonneg hsi
  -- If `V exp (s X)` were not integrable, the entropy would vanish and `exp (s X)` be constant.
  have hVe : Integrable (fun ω ↦ V ω * exp (s * X ω)) μ := by
    by_contra hn
    have h := hent s hs
    rw [integral_undef hn, mul_zero] at h
    refine hn ((hV.mul_const (∫ ω, exp (s * X ω) ∂μ)).congr ?_)
    filter_upwards [(μ.entropy_eq_zero_iff hpos hes hlog).1 (h.antisymm hE)] with ω hω
    rw [hω]
  -- Entropy duality with the test function `a V` absorbs the entropy.
  have hdual := μ.integral_mul_le_entropy_add_mul_log_integral_exp hpos hes hlog hVa
    (by simpa only [mul_assoc] using hVe.const_mul a)
  simp only [mul_assoc a, integral_const_mul] at hdual
  have hn := nonneg_of_mul_nonneg_right (hE.trans (hent s hs)) (pow_pos hs.1 2)
  have hkey : ∫ ω, V ω * exp (s * X ω) ∂μ ≤ mgf X μ s * cgf V μ a / (a - t ^ 2) := by
    rw [le_div_iff₀ (sub_pos.2 ha), mgf, cgf, mgf]
    linarith [hent s hs, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1.le hs.2.le 2) hn]
  exact (hent s hs).trans
    ((mul_le_mul_of_nonneg_left hkey (sq_nonneg s)).trans_eq (by ring))

/-- **Herbst's argument.** Let `μ` be a probability measure and `Z` a random variable such that
`exp (t Z)` is integrable and `Ent(exp (t Z)) ≤ (t² v / 2) E exp (t Z)` for every `t > 0`.
Then `Z - E Z` is sub-Gaussian on the right with variance proxy `v`:
`E exp (t (Z - E Z)) ≤ exp (v t² / 2)` for every `t ≥ 0`.

The integrability of `Z exp (t Z)`, which makes the entropy meaningful, follows from that of
`exp (s Z)` for all `s > 0`, and `Z` is integrable by `TauCeti.integrable_of_entropy_le`, so
neither is assumed. -/
theorem hasSubgammaMGF_zero_of_entropy_le [IsProbabilityMeasure μ] {Z : Ω → ℝ} {v : ℝ≥0}
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ exp (t * Z ω)) μ)
    (hent : ∀ t : ℝ, 0 < t →
      μ.entropy (fun ω ↦ exp (t * Z ω)) ≤ t ^ 2 * v / 2 * ∫ ω, exp (t * Z ω) ∂μ) :
    HasSubgammaMGF (fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) v 0 μ := by
  set m := ∫ ω, Z ω ∂μ
  refine ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact integrable_exp_mul_sub_const_iff.2 (hint t ht)
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    -- `mgf (Z - m) t = exp (cgf Z t - t m)`, and Herbst's argument bounds the exponent.
    rw [mgf_sub_const, ← exp_cgf (hint t ht), ← exp_add]
    refine exp_le_exp.2 ?_
    have h := cgf_le_of_entropy_le ht.le (hint t ht) (fun s hs ↦ hent s hs.1)
    have hrhs : (v : ℝ) * t ^ 2 / (2 * (1 - ((0 : ℝ≥0) : ℝ) * t)) = v * t ^ 2 / 2 := by simp
    rw [hrhs]
    linarith

end TauCeti
