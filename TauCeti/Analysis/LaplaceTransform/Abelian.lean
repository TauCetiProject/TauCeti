/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Abelian theorem for the Laplace transform at the origin

Let `f : ℝ → E` be locally integrable on `[0, ∞)`, with values in a complex Banach space, and let
`F(s) = ∫₀^∞ e^{-st} f(t) dt`. If `t^{-ν} f(t) → A` as `t → ∞` for a complex `ν` with
`Re ν > -1`, then the integral converges absolutely for `Re s > 0`, and

`s^{ν + 1} F(s) → Γ(ν + 1) A` as `s → 0`

in every sector `δ |s| ≤ Re s` with `δ > 0`, that is `|arg s| ≤ arccos δ`. Powers are principal.
For `f(t) = t^ν` the identity `s^{ν + 1} F(s) = Γ(ν + 1)` holds exactly on the right half-plane;
the theorem says that only the behaviour of `f` at infinity matters for the behaviour of `F` at
the origin. The case `ν = 0` reads `s F(s) → lim_{t → ∞} f(t)`.

Some restriction to a sector is needed: for `f = 1` the integral `∫₀^∞ e^{-iyt} dt` diverges for
every real `y`, so the imaginary axis must be avoided. The hypothesis `Re ν > -1` cannot be
dropped either: `f(t) = (1 + t)⁻¹` has `t f(t) → 1`, but `F(s) → ∞` as `s → 0+`, while
`Γ(0) = 0` in Mathlib.

## Main results

* `TauCeti.integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul`: if `t^{-ν} f(t)` converges
  at infinity, the Laplace integral of `f` converges absolutely on the open right half-plane.
* `TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero`: the Abelian theorem at the
  origin, in sectors.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 34.1, pp. 231–232.
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-Valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser (2011), Proposition 4.1.4(a), p. 246, for real `s`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For `t > 0`, `‖x‖ = t^{Re ν} ‖t^{-ν} x‖`. -/
private theorem norm_eq_rpow_mul_norm_cpow_neg_smul {ν : ℂ} {t : ℝ} (ht : 0 < t) (x : E) :
    ‖x‖ = t ^ ν.re * ‖(t : ℂ) ^ (-ν) • x‖ := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re, Real.rpow_neg ht.le,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']

/-- If `f` is locally integrable on `[0, ∞)` and `t^{-ν} f(t)` converges as `t → ∞`, for any
complex `ν`, then the Laplace integrand `t ↦ e^{-st} f(t)` is integrable on `(0, ∞)` for every `s`
with `Re s > 0`. -/
theorem integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul {f : ℝ → E} {ν : ℂ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • f t) (Ioi 0) := by
  -- `f(t) = O(t^{Re ν})`, hence `f(t) = O(e^{(Re s / 2) t})`.
  have ho : f =O[atTop] fun t ↦ t ^ ν.re := by
    refine IsBigO.of_bound (‖A‖ + 1) ?_
    filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖)), eventually_gt_atTop 0]
      with t hbound ht
    rw [norm_eq_rpow_mul_norm_cpow_neg_smul (ν := ν) ht, Real.norm_of_nonneg (by positivity),
      mul_comm]
    gcongr
  have hexp := ho.trans (isLittleO_rpow_exp_pos_mul_atTop ν.re (half_pos hs)).isBigO
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-s * t) • f t‖ = ‖Real.exp (-s.re * t) • f t‖ := fun t ↦ by
    rw [norm_smul, norm_smul, neg_mul, Complex.norm_exp_neg_mul_ofReal, ← neg_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  exact IntegrableOn.mono_set ((integrableOn_exp_neg_smul_of_isBigO_exp hf hexp
    (half_lt_self hs)).norm.mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable) (ae_of_all _ fun t ↦ (hnorm t).le)) Ioi_subset_Ici_self

/-- The error estimate behind the Abelian theorem: if `‖r(t)‖ ≤ ε t^{Re ν}` for `t > T ≥ 0`, then
for `Re s > 0` the Laplace integral of `r` is at most
`∫₀^T ‖r‖ + ε Γ(Re ν + 1) (Re s)^{-(Re ν + 1)}`. -/
private theorem norm_setIntegral_cexp_neg_mul_smul_le {r : ℝ → E} {ν s : ℂ} {T ε : ℝ}
    (hν : -1 < ν.re) (hT : 0 ≤ T) (hε : 0 ≤ ε) (hr : LocallyIntegrableOn r (Ici 0))
    (hbound : ∀ t ∈ Ioi T, ‖r t‖ ≤ ε * t ^ ν.re) (hs : 0 < s.re) :
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • r t‖ ≤
      (∫ t in Ioc 0 T, ‖r t‖) + ε * (Real.Gamma (ν.re + 1) * (1 / s.re) ^ (ν.re + 1)) := by
  have hr_Ioc : IntegrableOn r (Ioc 0 T) :=
    (hr.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-s * t) := by fun_prop
  have hexp_le : ∀ t ∈ Ioc (0 : ℝ) T, ‖Complex.exp (-s * t)‖ ≤ 1 := fun t ht ↦
    Complex.norm_exp_neg_mul_ofReal_le_one hs.le ht.1.le
  have h1_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • r t) (Ioc 0 T) :=
    hr_Ioc.bdd_smul 1 hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc hexp_le)
  -- The dominating function `ε t^{Re ν} e^{-(Re s) t}`, integrable on `(0, ∞)`.
  have hdom : IntegrableOn (fun t : ℝ ↦ ε * (t ^ ν.re * Real.exp (-(s.re * t)))) (Ioi 0) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hν one_pos hs).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi).const_mul ε
    simp
  have h2_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi T),
      ‖Complex.exp (-s * t) • r t‖ ≤ ε * (t ^ ν.re * Real.exp (-(s.re * t))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_smul, neg_mul, Complex.norm_exp_neg_mul_ofReal]
    calc Real.exp (-(s.re * t)) * ‖r t‖ ≤ Real.exp (-(s.re * t)) * (ε * t ^ ν.re) := by
          gcongr; exact hbound t ht
      _ = ε * (t ^ ν.re * Real.exp (-(s.re * t))) := by ring
  have h2_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • r t) (Ioi T) :=
    (hdom.mono_set (Ioi_subset_Ioi hT)).mono'
      (hcont.aestronglyMeasurable.smul (hr.aestronglyMeasurable.mono_set (Ioi_subset_Ici hT))) h2_ae
  rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    h1_int h2_int]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_integral_le_of_norm_le hr_Ioc.norm
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hexp_le t ht)
  · refine (norm_integral_le_of_norm_le (hdom.mono_set (Ioi_subset_Ioi hT)) h2_ae).trans ?_
    have hgamma : ∫ t in Ioi (0 : ℝ), t ^ ν.re * Real.exp (-(s.re * t)) =
        (1 / s.re) ^ (ν.re + 1) * Real.Gamma (ν.re + 1) := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hs, add_sub_cancel_right]
    rw [mul_comm (Real.Gamma _), ← hgamma, ← integral_const_mul]
    exact setIntegral_mono_set hdom
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg hε (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))
      (Eventually.of_forall (Ioi_subset_Ioi hT))

/-- The estimate of `norm_setIntegral_cexp_neg_mul_smul_le` multiplied by `‖s^{ν + 1}‖`, in the
sector `δ |s| ≤ Re s`: the part from `(0, T]` is `O(|s|^{Re ν + 1})`, and the rest is `O(ε)`
uniformly in the sector. -/
private theorem norm_cpow_smul_setIntegral_cexp_neg_mul_smul_le {r : ℝ → E} {ν s : ℂ}
    {T ε δ : ℝ} (hν : -1 < ν.re) (hT : 0 ≤ T) (hε : 0 ≤ ε) (hr : LocallyIntegrableOn r (Ici 0))
    (hbound : ∀ t ∈ Ioi T, ‖r t‖ ≤ ε * t ^ ν.re) (hδ : 0 < δ) (hs0 : s ≠ 0)
    (hsδ : δ * ‖s‖ ≤ s.re) :
    ‖s ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • r t‖ ≤
      Real.exp (Real.pi * |ν.im|) * (∫ t in Ioc 0 T, ‖r t‖) * ‖s‖ ^ (ν.re + 1) +
        ε * (Real.exp (Real.pi * |ν.im|) * Real.Gamma (ν.re + 1) * (1 / δ) ^ (ν.re + 1)) := by
  have ha : 0 ≤ ν.re + 1 := by linarith
  have hsre : 0 < s.re := (mul_pos hδ (norm_pos_iff.mpr hs0)).trans_le hsδ
  have hI := norm_setIntegral_cexp_neg_mul_smul_le hν hT hε hr hbound hsre
  have hpow : ‖s ^ (ν + 1)‖ ≤ ‖s‖ ^ (ν.re + 1) * Real.exp (Real.pi * |ν.im|) := by
    simpa using Complex.norm_cpow_le_mul_exp s (ν + 1)
  -- In the sector, `|s| / Re s ≤ 1 / δ`.
  have hsec : ‖s‖ ^ (ν.re + 1) * (1 / s.re) ^ (ν.re + 1) ≤ (1 / δ) ^ (ν.re + 1) := by
    rw [← Real.mul_rpow (norm_nonneg _) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ ha
    rw [mul_one_div, div_le_div_iff₀ hsre hδ]
    linarith
  rw [norm_smul]
  calc ‖s ^ (ν + 1)‖ * ‖∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • r t‖
      ≤ (‖s‖ ^ (ν.re + 1) * Real.exp (Real.pi * |ν.im|)) *
          ((∫ t in Ioc 0 T, ‖r t‖) + ε * (Real.Gamma (ν.re + 1) * (1 / s.re) ^ (ν.re + 1))) :=
        mul_le_mul hpow hI (norm_nonneg _) (by positivity)
    _ = Real.exp (Real.pi * |ν.im|) * (∫ t in Ioc 0 T, ‖r t‖) * ‖s‖ ^ (ν.re + 1) +
          ε * (Real.exp (Real.pi * |ν.im|) * Real.Gamma (ν.re + 1) *
            (‖s‖ ^ (ν.re + 1) * (1 / s.re) ^ (ν.re + 1))) := by ring
    _ ≤ _ := by gcongr

/-- The Abelian theorem at the origin when the limit is `0`: if `t^{-ν} r(t) → 0` as `t → ∞`, then
`s^{ν + 1} ∫₀^∞ e^{-st} r(t) dt → 0` as `s → 0` in the sector `δ |s| ≤ Re s`. -/
private theorem tendsto_cpow_smul_setIntegral_of_tendsto_zero {r : ℝ → E} {ν : ℂ}
    (hr : LocallyIntegrableOn r (Ici 0)) (hν : -1 < ν.re)
    (h0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • r t) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ s ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • r t)
      (𝓝[{s : ℂ | s ≠ 0 ∧ δ * ‖s‖ ≤ s.re}] 0) (𝓝 0) := by
  have ha : 0 < ν.re + 1 := by linarith
  set M := Real.exp (Real.pi * |ν.im|)
  set C := M * Real.Gamma (ν.re + 1) * (1 / δ) ^ (ν.re + 1)
  have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose `ε` with `ε C ≤ η / 2`, and `T` beyond which `‖r(t)‖ ≤ ε t^{Re ν}`.
  obtain ⟨ε, hε0, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * C ≤ η / 2 :=
    ⟨η / (2 * (C + 1)), by positivity, by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [hC0, hη]⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h0.eventually (Metric.closedBall_mem_nhds 0 hε0))
  have hbound : ∀ t ∈ Ioi (max T₀ 0), ‖r t‖ ≤ ε * t ^ ν.re := fun t ht ↦ by
    have ht0 : 0 < t := (le_max_right T₀ 0).trans_lt ht
    rw [norm_eq_rpow_mul_norm_cpow_neg_smul (ν := ν) ht0, mul_comm]
    gcongr
    simpa [dist_eq_norm] using hT₀ t ((le_max_left T₀ 0).trans ht.le)
  set K := ∫ t in Ioc 0 (max T₀ 0), ‖r t‖
  -- The contribution `M K |s|^{Re ν + 1}` of `(0, T]` tends to `0`.
  have hlim : Tendsto (fun s : ℂ ↦ M * K * ‖s‖ ^ (ν.re + 1)) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_norm.tendsto (0 : ℂ)).rpow_const (Or.inr ha.le)).const_mul (M * K)
    simpa [Real.zero_rpow ha.ne'] using h
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds (half_pos hη))),
    self_mem_nhdsWithin] with s hsK ⟨hs0, hsδ⟩
  rw [dist_zero_right]
  calc _ ≤ M * K * ‖s‖ ^ (ν.re + 1) + ε * C :=
        norm_cpow_smul_setIntegral_cexp_neg_mul_smul_le hν (le_max_right T₀ 0) hε0.le hr hbound
          hδ hs0 hsδ
    _ < η / 2 + η / 2 := by linarith
    _ = η := add_halves η

/-- Subtracting the power `t^ν A` from `f` leaves `Γ(ν + 1) A`: for `s ≠ 0` with `Re s > 0`,
`s^{ν + 1} F(s) = Γ(ν + 1) A + s^{ν + 1} ∫₀^∞ e^{-st} (f(t) - t^ν A) dt`. -/
private theorem cpow_smul_setIntegral_cexp_neg_mul_smul_eq_add [CompleteSpace E] {f : ℝ → E}
    {ν s : ℂ} (A : E) (hν : -1 < ν.re) (hs0 : s ≠ 0) (hs : 0 < s.re)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • f t) (Ioi 0)) :
    s ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • f t =
      Complex.Gamma (ν + 1) • A +
        s ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • (f t - (t : ℂ) ^ ν • A) := by
  have hν' : 0 < (ν + 1).re := by simp; linarith
  -- The transform of `t^ν A` is `Γ(ν + 1) s^{-(ν + 1)} A`.
  have hg : HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν • A) s
      ((Complex.Gamma (ν + 1) * s ^ (-(ν + 1))) • A) := by
    simpa using ((ContinuousLinearMap.id ℂ ℂ).smulRight A).hasLaplace
      (hasLaplace_cpow_sub_one hν' hs)
  have hr := (HasLaplace.intro hf rfl).fun_sub hg
  have hcancel : s ^ (ν + 1) * s ^ (-(ν + 1)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      fun h ↦ by simp [h] at hν').mpr hs0
  rw [hr.integral_eq, smul_sub, smul_smul, mul_left_comm, hcancel, mul_one, add_sub_cancel]

/-- **The Abelian theorem for the Laplace transform at the origin** (Doetsch, Theorem 34.1). Let
`f` be locally integrable on `[0, ∞)` with values in a complex Banach space, let `Re ν > -1`, and
let `t^{-ν} f(t) → A` as `t → ∞`. Then `s^{ν + 1} ∫₀^∞ e^{-st} f(t) dt → Γ(ν + 1) A` as `s → 0` in
every sector `δ |s| ≤ Re s` with `δ > 0`. The integral converges absolutely on the open right
half-plane, by `TauCeti.integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul`. -/
theorem tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero [CompleteSpace E] {f : ℝ → E}
    {ν : ℂ} {A : E} (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ s ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • f t)
      (𝓝[{s : ℂ | s ≠ 0 ∧ δ * ‖s‖ ≤ s.re}] 0) (𝓝 (Complex.Gamma (ν + 1) • A)) := by
  -- The power `t^ν A` is locally integrable on `[0, ∞)`, as `t^ν e^{-t}` is integrable there.
  have hpow : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t)) • (t : ℂ) ^ ν) (Ioi 0) := by
    refine (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi (s := ν + 1) (w := 1)
      (by simp; linarith) (by simp)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [Complex.real_smul, mul_comm]
  -- The remainder `r(t) = f(t) - t^ν A` has `t^{-ν} r(t) → 0`.
  have hr_loc : LocallyIntegrableOn (fun t : ℝ ↦ f t - (t : ℂ) ^ ν • A) (Ici 0) :=
    hf.sub ((locallyIntegrableOn_of_integrableOn_exp_neg_mul_smul hpow).smul_continuousOn
      isClosed_Ici.isLocallyClosed continuousOn_const)
  have hr0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • (f t - (t : ℂ) ^ ν • A)) atTop (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.mpr hA).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [smul_sub, smul_smul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),
      neg_add_cancel, Complex.cpow_zero, one_smul]
  have hlim := (tendsto_cpow_smul_setIntegral_of_tendsto_zero hr_loc hν hr0 hδ).const_add
    (Complex.Gamma (ν + 1) • A)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, hsδ⟩
  have hs : 0 < s.re := (mul_pos hδ (norm_pos_iff.mpr hs0)).trans_le hsδ
  exact (cpow_smul_setIntegral_cexp_neg_mul_smul_eq_add A hν hs0 hs
    (integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul hf hA hs)).symm

end TauCeti
