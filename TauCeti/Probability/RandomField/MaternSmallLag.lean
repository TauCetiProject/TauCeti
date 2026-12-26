/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import TauCeti.Analysis.SpecialFunctions.Matern
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Probability.RandomField.MaternSpectral

/-!
# The small-lag order of the Matérn correlation

For a smoothness `ν > 0` and a scale `θ > 0`, the deficit `1 - φ_{ν,θ}(t)` of the Matérn
correlation is, as `t ↓ 0`, of exact order `t ^ (2 ν)` for `ν < 1`, `t² log (1/t)` for `ν = 1`,
and `t²` for `ν > 1` (`TauCeti.one_sub_maternCorrelation_isTheta`).

The proof uses the gamma mixture `φ_{ν,θ}(t) = E exp (-s / V)`, `s = t² / (4 θ²)`, with `V` of law
`Γ(ν, 1)` (`TauCeti.maternCorrelation_eq_integral_gammaMeasure`), so that
`Γ(ν) (1 - φ_{ν,θ}(t)) = ∫₀^∞ u^{ν-1} e^{-u} (1 - e^{-s/u}) du`, and bounds the integrand by
`min (1, s / u)` up to the gamma density: the part `u ≤ s` contributes of order `s^ν`, and the
part `u > s` of order `s^ν` for `ν < 1`, `s log (1/s)` for `ν = 1` and `s` for `ν > 1`.

## Main results

* `TauCeti.one_sub_maternCorrelation_isTheta`: the exact small-lag order of `1 - φ_{ν,θ}`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  (15)–(16), p. 32.
* T. Gneiting and P. Guttorp, Continuous parameter stochastic process theory, in *Handbook of
  Spatial Statistics* (A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp, eds.), CRC Press,
  2010, (2.12), p. 23.
* T. Gneiting, Strictly and non-strictly positive definite functions on spheres, *Bernoulli* 19
  (2013), Table 2 and (6), p. 1330.

The upper bounds, and the lower bounds for `ν ≠ 1`, are adapted from
`one_sub_maternCorrelation_isBigO` and `one_sub_maternCorrelation_not_isLittleO` of B. Braams,
`lean-MSSS`, file `MSSS/RandomFields/Matern.lean` (<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics Real
open TauCeti.Probability
open scoped Topology

namespace TauCeti

/-- The gamma density without its normalizing factor, times the deficit `1 - e^{-s/u}`. -/
private def maternDeficitKernel (ν s u : ℝ) : ℝ :=
  u ^ (ν - 1) * exp (-u) * (1 - exp (-(s / u)))

private lemma maternDeficitKernel_nonneg {ν s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    0 ≤ maternDeficitKernel ν s u :=
  mul_nonneg (by positivity)
    (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hs hu.le))))

private lemma integrableOn_maternDeficitKernel {ν s : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) :
    IntegrableOn (maternDeficitKernel ν s) (Ioi 0) := by
  refine ((GammaIntegral_convergent hν).mono' (by unfold maternDeficitKernel; fun_prop) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_of_nonneg (maternDeficitKernel_nonneg hs hu), maternDeficitKernel, mul_comm (exp _)]
  exact mul_le_of_le_one_right (by positivity) (by linarith [exp_pos (-(s / u))])

/-- The Matérn deficit as an integral of the deficit kernel. -/
private lemma one_sub_maternCorrelation_eq_integral {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ)
    (t : ℝ) :
    1 - maternCorrelation ν θ t =
      (∫ u in Ioi 0, maternDeficitKernel ν (t ^ 2 / (4 * θ ^ 2)) u) / Gamma ν := by
  have hG := Gamma_pos_of_pos hν
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (ν - 1) * exp (-u) * exp (-(t ^ 2 / (4 * θ ^ 2) / u)))
      (Ioi 0) :=
    ((GammaIntegral_convergent hν).mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [norm_of_nonneg (by positivity), mul_comm (exp (-u))]
      exact mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))))
  have hrep : ∫ u in Ioi 0, (1 ^ ν / Gamma ν * u ^ (ν - 1) * exp (-(1 * u))) •
      exp (-(t ^ 2 / (4 * θ ^ 2 * u))) =
      (∫ u in Ioi 0, u ^ (ν - 1) * exp (-u) * exp (-(t ^ 2 / (4 * θ ^ 2) / u))) / Gamma ν := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [one_rpow, one_mul, smul_eq_mul, div_div]
    ring
  rw [maternCorrelation_eq_integral_gammaMeasure hν hθ, integral_gammaMeasure_eq_integral_Ioi hν
    one_pos, hrep, eq_div_iff hG.ne', sub_mul, one_mul, div_mul_cancel₀ _ hG.ne',
    Gamma_eq_integral hν, ← integral_sub (GammaIntegral_convergent hν) hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [maternDeficitKernel]
  ring

/-- On `(0, s]` the deficit kernel is at most `u^{ν-1}`, so this part contributes at most
`s^ν / ν`. -/
private lemma integral_Ioc_maternDeficitKernel_le {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    ∫ u in Ioc 0 s, maternDeficitKernel ν s u ≤ s ^ ν / ν := by
  calc _ ≤ ∫ u in Ioc 0 s, u ^ (ν - 1) := by
        refine setIntegral_mono_on ((integrableOn_maternDeficitKernel hν hs.le).mono_set
          Ioc_subset_Ioi_self) (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
          measurableSet_Ioc fun u hu ↦ ?_
        have h₁ : exp (-u) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hu.1.le)
        have h₂ : 1 - exp (-(s / u)) ≤ 1 := by linarith [exp_pos (-(s / u))]
        exact (mul_le_of_le_one_right (by have := hu.1; positivity) h₂).trans
          (mul_le_of_le_one_right (by have := hu.1; positivity) h₁)
    _ = s ^ ν / ν := by
        rw [← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel, zero_rpow hν.ne', sub_zero]

/-- The linear bound `1 - e^{-x} ≤ x` gives `k(u) ≤ s u^{ν-2} e^{-u}`. -/
private lemma maternDeficitKernel_le {ν s u : ℝ} (hu : 0 < u) :
    maternDeficitKernel ν s u ≤ s * (exp (-u) * u ^ (ν - 1 - 1)) := by
  have h : 1 - exp (-(s / u)) ≤ s / u := by linarith [add_one_le_exp (-(s / u))]
  calc maternDeficitKernel ν s u ≤ u ^ (ν - 1) * exp (-u) * (s / u) := by
        unfold maternDeficitKernel
        gcongr
    _ = s * (exp (-u) * u ^ (ν - 1 - 1)) := by
        rw [rpow_sub_one hu.ne' (ν - 1)]
        ring

/-- The deficit integral for `ν < 1` is at most `(ν⁻¹ + (1 - ν)⁻¹) s^ν`. -/
private lemma integral_maternDeficitKernel_le_of_lt_one {ν s : ℝ} (hν : 0 < ν) (hν₁ : ν < 1)
    (hs : 0 < s) :
    ∫ u in Ioi 0, maternDeficitKernel ν s u ≤ (ν⁻¹ + (1 - ν)⁻¹) * s ^ ν := by
  have hf := integrableOn_maternDeficitKernel hν hs.le
  have hg := (integrableOn_Ioi_rpow_of_lt (a := ν - 1 - 1) (by linarith) hs).const_mul s
  rw [← intervalIntegral.integral_interval_add_Ioi hf (hf.mono_set (Ioi_subset_Ioi hs.le)),
    intervalIntegral.integral_of_le hs.le]
  calc _ ≤ s ^ ν / ν + ∫ u in Ioi s, s * u ^ (ν - 1 - 1) := by
        refine add_le_add (integral_Ioc_maternDeficitKernel_le hν hs)
          (setIntegral_mono_on (hf.mono_set (Ioi_subset_Ioi hs.le)) hg measurableSet_Ioi
            fun u hu ↦ ?_)
        have hu₀ : 0 < u := hs.trans hu
        refine (maternDeficitKernel_le hu₀).trans ?_
        gcongr
        exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 hu₀.le))
    _ = (ν⁻¹ + (1 - ν)⁻¹) * s ^ ν := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs, sub_add_cancel,
          rpow_sub_one hs.ne']
        field_simp [(sub_pos.2 hν₁).ne', (sub_neg.2 hν₁).ne]
        ring

/-- The deficit integral for `ν > 1` is at most `Γ(ν - 1) s`. -/
private lemma integral_maternDeficitKernel_le_of_one_lt {ν s : ℝ} (hν : 1 < ν) (hs : 0 ≤ s) :
    ∫ u in Ioi 0, maternDeficitKernel ν s u ≤ Gamma (ν - 1) * s := by
  rw [Gamma_eq_integral (by linarith), mul_comm, ← integral_const_mul]
  exact setIntegral_mono_on (integrableOn_maternDeficitKernel (by linarith) hs)
    ((GammaIntegral_convergent (by linarith)).const_mul s) measurableSet_Ioi
    fun u hu ↦ maternDeficitKernel_le hu

/-- The deficit integral for `ν = 1` is at most `s (2 + log (1/s))`, for `0 < s ≤ 1`. -/
private lemma integral_maternDeficitKernel_one_le {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    ∫ u in Ioi 0, maternDeficitKernel 1 s u ≤ s * (2 + log s⁻¹) := by
  have hf := integrableOn_maternDeficitKernel one_pos hs.le
  have hf' := hf.mono_set (Ioi_subset_Ioi hs.le)
  have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc s 1) :=
    ((continuousOn_inv₀.mono fun u (hu : u ∈ Icc s 1) ↦ (hs.trans_le hu.1).ne'
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← intervalIntegral.integral_interval_add_Ioi hf hf',
    ← intervalIntegral.integral_interval_add_Ioi hf' (hf'.mono_set (Ioi_subset_Ioi hs₁)),
    intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_of_le hs₁]
  have hsmall := integral_Ioc_maternDeficitKernel_le one_pos hs
  rw [rpow_one, div_one] at hsmall
  have hmid : ∫ u in Ioc s 1, maternDeficitKernel 1 s u ≤ ∫ u in Ioc s 1, s * u⁻¹ :=
    setIntegral_mono_on (hf'.mono_set fun _ h ↦ h.1) (hinv.const_mul s) measurableSet_Ioc
      fun u hu ↦ by
        have hu₀ : 0 < u := hs.trans hu.1
        refine (maternDeficitKernel_le hu₀).trans ?_
        rw [show (1 : ℝ) - 1 - 1 = -1 by norm_num, rpow_neg_one]
        gcongr
        exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 hu₀.le))
  have htail : ∫ u in Ioi 1, maternDeficitKernel 1 s u ≤ ∫ u in Ioi 1, s * exp (-u) :=
    setIntegral_mono_on (hf'.mono_set (Ioi_subset_Ioi hs₁))
      ((integrableOn_exp_neg_Ioi 1).const_mul s) measurableSet_Ioi fun u (hu : 1 < u) ↦ by
        refine (maternDeficitKernel_le (zero_lt_one.trans hu)).trans ?_
        rw [show (1 : ℝ) - 1 - 1 = -1 by norm_num, rpow_neg_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (exp_pos _).le (inv_le_one_of_one_le₀ hu.le)) hs.le
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hs₁ (f := fun u ↦ u⁻¹),
    integral_inv_of_pos hs one_pos, one_div] at hmid
  rw [integral_const_mul, integral_exp_neg_Ioi] at htail
  have he : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left he hs.le]

/-- For `0 < s ≤ 1` the deficit integral is at least `e^{-1} s^ν / (2 ν)` (trivially for
`ν ≤ 0`): on `(0, s]` the deficit kernel is at least `e^{-1} u^{ν-1} / 2`. -/
private lemma le_integral_maternDeficitKernel {ν s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    exp (-1) / (2 * ν) * s ^ ν ≤ ∫ u in Ioi 0, maternDeficitKernel ν s u := by
  rcases le_or_gt ν 0 with hν | hν
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by linarith)) (rpow_nonneg hs.le _)).trans (setIntegral_nonneg measurableSet_Ioi
      fun u hu ↦ maternDeficitKernel_nonneg hs.le hu)
  have hInt := integrableOn_maternDeficitKernel hν hs.le
  calc _ = ∫ u in Ioc 0 s, exp (-1) / 2 * u ^ (ν - 1) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hs.le,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hν.ne', sub_zero]
        field_simp
    _ ≤ ∫ u in Ioc 0 s, maternDeficitKernel ν s u := by
        refine setIntegral_mono_on
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul _)
          (hInt.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
        have h₁ : exp (-1) ≤ exp (-u) := exp_le_exp.2 (neg_le_neg (hu.2.trans hs₁))
        have h₂ : 1 / 2 ≤ 1 - exp (-(s / u)) := by
          have h := min_one_div_two_le_one_sub_exp_neg (div_nonneg hs.le hu.1.le)
          rwa [min_eq_left ((one_le_div hu.1).2 hu.2)] at h
        have := hu.1
        calc exp (-1) / 2 * u ^ (ν - 1) = u ^ (ν - 1) * exp (-1) * (1 / 2) := by ring
          _ ≤ maternDeficitKernel ν s u := by unfold maternDeficitKernel; gcongr
    _ ≤ _ := setIntegral_mono_set hInt ((ae_restrict_mem measurableSet_Ioi).mono
        fun u hu ↦ maternDeficitKernel_nonneg hs.le hu) (ae_of_all _ fun _ hu ↦ hu.1)

/-- For `ν = 1` and `s > 0` the deficit integral is at least `e^{-1} s log (1/s) / 2` (trivially
for `s > 1`): for `s ≤ 1`, on `(s, 1]` the deficit kernel is at least `e^{-1} s / (2 u)`. -/
private lemma le_integral_maternDeficitKernel_one {s : ℝ} (hs : 0 < s) :
    exp (-1) / 2 * (s * log s⁻¹) ≤ ∫ u in Ioi 0, maternDeficitKernel 1 s u := by
  rcases lt_or_ge 1 s with hs₁ | hs₁
  · refine (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hs.le
      ?_)).trans (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        maternDeficitKernel_nonneg hs.le hu)
    rw [log_inv]
    exact neg_nonpos.2 (log_nonneg hs₁.le)
  have hInt := integrableOn_maternDeficitKernel one_pos hs.le
  have hsub : Ioc s 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs.le)
  have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc s 1) :=
    ((continuousOn_inv₀.mono fun u (hu : u ∈ Icc s 1) ↦ (hs.trans_le hu.1).ne'
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  calc _ = ∫ u in Ioc s 1, exp (-1) / 2 * s * u⁻¹ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hs₁,
          integral_inv_of_pos hs one_pos, one_div]
        ring
    _ ≤ ∫ u in Ioc s 1, maternDeficitKernel 1 s u := by
        refine setIntegral_mono_on (hinv.const_mul _) (hInt.mono_set hsub) measurableSet_Ioc
          fun u hu ↦ ?_
        have hu₀ : 0 < u := hs.trans hu.1
        have h₁ : exp (-1) ≤ exp (-u) := exp_le_exp.2 (neg_le_neg hu.2)
        have h₂ : s / u / 2 ≤ 1 - exp (-(s / u)) := by
          have h := min_one_div_two_le_one_sub_exp_neg (div_nonneg hs.le hu₀.le)
          rwa [min_eq_right ((div_le_one hu₀).2 hu.1.le)] at h
        calc exp (-1) / 2 * s * u⁻¹ = 1 * exp (-1) * (s / u / 2) := by field_simp
          _ ≤ maternDeficitKernel 1 s u := by
              unfold maternDeficitKernel
              rw [sub_self, rpow_zero]
              gcongr
    _ ≤ _ := setIntegral_mono_set hInt ((ae_restrict_mem measurableSet_Ioi).mono
        fun u hu ↦ maternDeficitKernel_nonneg hs.le hu) (ae_of_all _ fun _ hu ↦ hsub hu)

/-- The deficit bounds for `ν < 1` at a lag `t > 0` with `t² / B ≤ 1`, as multiples of
`t ^ (2 ν)`. -/
private lemma maternDeficit_bounds_of_lt_one {ν B t : ℝ} (hν : 0 < ν) (h : ν < 1) (hB : 0 < B)
    (ht : 0 < t) (hs₁ : t ^ 2 / B ≤ 1) :
    exp (-1) / (2 * ν) * B⁻¹ ^ ν / Gamma ν * t ^ (2 * ν) ≤
        (∫ u in Ioi 0, maternDeficitKernel ν (t ^ 2 / B) u) / Gamma ν ∧
      (∫ u in Ioi 0, maternDeficitKernel ν (t ^ 2 / B) u) / Gamma ν ≤
        (ν⁻¹ + (1 - ν)⁻¹) * B⁻¹ ^ ν / Gamma ν * t ^ (2 * ν) := by
  have hG := Gamma_pos_of_pos hν
  have hs : 0 < t ^ 2 / B := by positivity
  have hrpow : (t ^ 2 / B) ^ ν = B⁻¹ ^ ν * t ^ (2 * ν) := by
    rw [div_rpow (sq_nonneg _) hB.le, inv_rpow hB.le, ← rpow_natCast t 2, ← rpow_mul ht.le]
    push_cast
    ring
  have hlow := le_integral_maternDeficitKernel (ν := ν) hs hs₁
  have hup := integral_maternDeficitKernel_le_of_lt_one hν h hs
  rw [hrpow] at hlow hup
  constructor
  · rw [le_div_iff₀ hG]
    calc exp (-1) / (2 * ν) * B⁻¹ ^ ν / Gamma ν * t ^ (2 * ν) * Gamma ν =
        exp (-1) / (2 * ν) * (B⁻¹ ^ ν * t ^ (2 * ν)) := by field_simp
      _ ≤ _ := hlow
  · rw [div_le_iff₀ hG]
    calc _ ≤ (ν⁻¹ + (1 - ν)⁻¹) * (B⁻¹ ^ ν * t ^ (2 * ν)) := hup
      _ = (ν⁻¹ + (1 - ν)⁻¹) * B⁻¹ ^ ν / Gamma ν * t ^ (2 * ν) * Gamma ν := by field_simp

/-- The deficit bounds for `ν = 1` at a lag `t` with `log (1/t) ≥ max 1 (-log B)` (so that
`t ≠ 0` and `t² ≤ B`), as multiples of `t² log (1/t)`. -/
private lemma maternDeficit_bounds_one {B t : ℝ} (hB : 0 < B) (hl : max 1 (-log B) ≤ log t⁻¹) :
    exp (-1) / 2 / B * (t ^ 2 * log t⁻¹) ≤ ∫ u in Ioi 0, maternDeficitKernel 1 (t ^ 2 / B) u ∧
      ∫ u in Ioi 0, maternDeficitKernel 1 (t ^ 2 / B) u ≤
        (4 + |log B|) / B * (t ^ 2 * log t⁻¹) := by
  have hl₁ := (le_max_left _ _).trans hl
  have hl₂ := (le_max_right _ _).trans hl
  have ht : t ≠ 0 := by
    rintro rfl
    norm_num at hl₁
  -- `log (1/|t|) ≥ max 1 (-log B)` gives `|t| ≤ min 1 B`, so `t² ≤ B`.
  have hlt : log t⁻¹ = -log |t| := by rw [log_inv, log_abs]
  have hta : |t| ≤ B := (log_le_log_iff (abs_pos.2 ht) hB).1 (by linarith)
  have ht1 : |t| ≤ 1 := by
    by_contra hc
    linarith [log_pos (not_le.1 hc)]
  have hs₁ : t ^ 2 / B ≤ 1 := by
    rw [div_le_one hB, ← sq_abs]
    nlinarith [abs_nonneg t]
  have hs : 0 < t ^ 2 / B := by positivity
  have hlog : log (t ^ 2 / B)⁻¹ = log B + 2 * log t⁻¹ := by
    rw [inv_div, log_div hB.ne' (by positivity), log_pow, log_inv]
    push_cast
    ring
  have hlow := le_integral_maternDeficitKernel_one hs
  have hup := integral_maternDeficitKernel_one_le hs hs₁
  rw [hlog] at hlow hup
  constructor
  · refine le_trans ?_ hlow
    calc exp (-1) / 2 / B * (t ^ 2 * log t⁻¹)
        ≤ exp (-1) / 2 / B * (t ^ 2 * (log B + 2 * log t⁻¹)) := by
          gcongr
          linarith
      _ = exp (-1) / 2 * (t ^ 2 / B * (log B + 2 * log t⁻¹)) := by ring
  · refine hup.trans ?_
    have hL : 2 + (log B + 2 * log t⁻¹) ≤ (4 + |log B|) * log t⁻¹ := by
      nlinarith [le_abs_self (log B), mul_le_mul_of_nonneg_left hl₁ (abs_nonneg (log B))]
    calc t ^ 2 / B * (2 + (log B + 2 * log t⁻¹))
        ≤ t ^ 2 / B * ((4 + |log B|) * log t⁻¹) := by gcongr
      _ = (4 + |log B|) / B * (t ^ 2 * log t⁻¹) := by ring

/-- The deficit bounds for `ν > 1` at a lag `t` with `t² / B ≤ 1`, as multiples of `t²`. -/
private lemma maternDeficit_bounds_of_one_lt {ν B t : ℝ} (h : 1 < ν) (hB : 0 < B)
    (hs₁ : t ^ 2 / B ≤ 1) :
    exp (-2) / 4 / B / Gamma ν * t ^ 2 ≤
        (∫ u in Ioi 0, maternDeficitKernel ν (t ^ 2 / B) u) / Gamma ν ∧
      (∫ u in Ioi 0, maternDeficitKernel ν (t ^ 2 / B) u) / Gamma ν ≤
        Gamma (ν - 1) / B / Gamma ν * t ^ 2 := by
  have hG := Gamma_pos_of_pos (zero_lt_one.trans h)
  -- On `(1, 2]` the kernel is at least `e⁻² s / 4`.
  have hlow (s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
      exp (-2) / 4 * s ≤ ∫ u in Ioi 0, maternDeficitKernel ν s u := by
    have hInt := integrableOn_maternDeficitKernel (zero_lt_one.trans h) hs
    have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)
    calc _ = ∫ _ in Ioc (1 : ℝ) 2, exp (-2) / 4 * s := by
          rw [← intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_const]
          norm_num
      _ ≤ ∫ u in Ioc (1 : ℝ) 2, maternDeficitKernel ν s u := by
          refine setIntegral_mono_on (integrableOn_const (by simp [volume_Ioc]))
            (hInt.mono_set hsub) measurableSet_Ioc fun u hu ↦ ?_
          have hu₀ : 0 < u := zero_lt_one.trans hu.1
          have h₁ : 1 ≤ u ^ (ν - 1) := one_le_rpow hu.1.le (sub_nonneg.2 h.le)
          have h₂ : exp (-2) ≤ exp (-u) := exp_le_exp.2 (neg_le_neg hu.2)
          have h₃ : s / 4 ≤ 1 - exp (-(s / u)) := by
            have hm := min_one_div_two_le_one_sub_exp_neg (div_nonneg hs hu₀.le)
            rw [min_eq_right ((div_le_one hu₀).2 (hs₁.trans hu.1.le))] at hm
            refine le_trans ?_ hm
            rw [div_div]
            exact div_le_div_of_nonneg_left hs (by positivity) (by linarith [hu.2])
          calc exp (-2) / 4 * s = 1 * exp (-2) * (s / 4) := by ring
            _ ≤ maternDeficitKernel ν s u := by unfold maternDeficitKernel; gcongr
      _ ≤ _ := setIntegral_mono_set hInt ((ae_restrict_mem measurableSet_Ioi).mono
          fun u hu ↦ maternDeficitKernel_nonneg hs hu) (ae_of_all _ fun _ hu ↦ hsub hu)
  have hs : 0 ≤ t ^ 2 / B := by positivity
  have hup := integral_maternDeficitKernel_le_of_one_lt h hs
  constructor
  · rw [le_div_iff₀ hG]
    calc exp (-2) / 4 / B / Gamma ν * t ^ 2 * Gamma ν = exp (-2) / 4 * (t ^ 2 / B) := by
          field_simp
      _ ≤ _ := hlow _ hs hs₁
  · rw [div_le_iff₀ hG]
    calc _ ≤ Gamma (ν - 1) * (t ^ 2 / B) := hup
      _ = Gamma (ν - 1) / B / Gamma ν * t ^ 2 * Gamma ν := by field_simp

/-- **The small-lag order of the Matérn correlation**: for `ν, θ > 0`, as `t ↓ 0`, `1 - φ_{ν,θ}(t)`
is of exact order `t ^ (2 ν)` for `ν < 1`, `t² log (1/t)` for `ν = 1` and `t²` for `ν > 1`. -/
theorem one_sub_maternCorrelation_isTheta {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) :
    (fun t ↦ 1 - maternCorrelation ν θ t) =Θ[𝓝[>] 0]
      fun t ↦ if ν = 1 then t ^ 2 * Real.log t⁻¹ else t ^ min (2 * ν) 2 := by
  set g : ℝ → ℝ := fun t ↦ if ν = 1 then t ^ 2 * Real.log t⁻¹ else t ^ min (2 * ν) 2
  -- Two-sided bounds `c g ≤ 1 - φ ≤ C g` with `c > 0` and `g ≥ 0` give the claim.
  suffices key : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] 0,
      0 ≤ g t ∧ c * g t ≤ 1 - maternCorrelation ν θ t ∧ 1 - maternCorrelation ν θ t ≤ C * g t by
    obtain ⟨c, C, hc, h⟩ := key
    refine ⟨IsBigO.of_bound C ?_, IsBigO.of_bound c⁻¹ ?_⟩ <;>
      filter_upwards [h] with t ⟨hg, h₁, h₂⟩
    · rwa [norm_of_nonneg ((mul_nonneg hc.le hg).trans h₁), norm_of_nonneg hg]
    · rwa [norm_of_nonneg hg, norm_of_nonneg ((mul_nonneg hc.le hg).trans h₁), ← div_eq_inv_mul,
        le_div_iff₀ hc, mul_comm]
  have hG := Gamma_pos_of_pos hν
  set B : ℝ := 4 * θ ^ 2
  have hB : 0 < B := by positivity
  -- Eventually `t > 0`, `t² / B ≤ 1` and `log (1/t) ≥ max 1 (-log B)`.
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ^ 2 / B ≤ 1 ∧ max 1 (-log B) ≤ log t⁻¹ := by
    refine (eventually_mem_nhdsWithin.and (.and ?_ ?_)).mono fun t ⟨ht, h⟩ ↦ ⟨ht, h⟩
    · exact ((continuous_pow 2).div_const B |>.tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds |>.eventually (eventually_le_nhds zero_lt_one)
    · simp_rw [log_inv]
      exact (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).eventually_ge_atTop _
  rcases lt_trichotomy ν 1 with h | rfl | h
  · refine ⟨exp (-1) / (2 * ν) * B⁻¹ ^ ν / Gamma ν, (ν⁻¹ + (1 - ν)⁻¹) * B⁻¹ ^ ν / Gamma ν,
      by positivity, hev.mono fun t ⟨ht, hs₁, _⟩ ↦ ?_⟩
    simp only [g, h.ne, ite_false, min_eq_left (by linarith : 2 * ν ≤ 2),
      one_sub_maternCorrelation_eq_integral hν hθ]
    exact ⟨by positivity, maternDeficit_bounds_of_lt_one hν h hB ht hs₁⟩
  · refine ⟨exp (-1) / 2 / B, (4 + |log B|) / B, by positivity,
      hev.mono fun t ⟨_, _, hl⟩ ↦ ?_⟩
    simp only [g, ite_true, one_sub_maternCorrelation_eq_integral hν hθ, Gamma_one, div_one]
    exact ⟨mul_nonneg (sq_nonneg t) ((zero_le_one.trans (le_max_left _ _)).trans hl),
      maternDeficit_bounds_one hB hl⟩
  · refine ⟨exp (-2) / 4 / B / Gamma ν, Gamma (ν - 1) / B / Gamma ν, by positivity,
      hev.mono fun t ⟨_, hs₁, _⟩ ↦ ?_⟩
    simp only [g, h.ne', ite_false, min_eq_right (by linarith : 2 ≤ 2 * ν), rpow_two,
      one_sub_maternCorrelation_eq_integral hν hθ]
    exact ⟨sq_nonneg t, maternDeficit_bounds_of_one_lt h hB hs₁⟩

end TauCeti
