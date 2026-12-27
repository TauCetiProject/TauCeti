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
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.Complex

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

The limit is stated in sectors, as in Doetsch's Theorem 34.1: the proof bounds the tail of the
integral through `|s| ≤ Re s / δ`. The variable `s` must in any case stay in the open right
half-plane, since for `f = 1` the integral `∫₀^∞ e^{-iyt} dt` diverges for every real `y`. The
hypothesis `Re ν > -1` cannot be dropped: `f(t) = (1 + t)⁻¹` has `t f(t) → 1`, but `F(s) → ∞` as
`s → 0+`, while `Γ(0) = 0` in Mathlib.

## Main results

* `TauCeti.integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul`: if `t^{-ν} f(t)` converges
  at infinity, the Laplace integral of `f` converges absolutely on the open right half-plane.
* `TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero`: the Abelian theorem at the
  origin, in sectors.
* `TauCeti.tendsto_sub_cpow_smul_setIntegral_cexp_neg_mul_smul_nhds`: the shifted form at a vertex
  `s₀`, for `e^{-s₀t} t^{-ν} f(t) → A` (Doetsch, Theorem 34.4).

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 34.1, pp. 231–232, and Theorem 34.4, p. 233.
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-Valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser (2011), Proposition 4.1.4(a), p. 246, for real `s`.
* The absolute convergence on `Re s > 0` is also proved in B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>, commit `33d8c89`), file `SFIT/Laplace/Abelian.lean`.
  That file was not used for the statements or the proofs here.
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace Complex

/-- For `t > 0`, `‖x‖ = t ^ Re ν * ‖t ^ (-ν) • x‖`: a vector is bounded by `C t ^ Re ν` exactly
when its product with `t ^ (-ν)` is bounded by `C`. -/
theorem norm_eq_rpow_mul_norm_ofReal_cpow_neg_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ν : ℂ} {t : ℝ} (ht : 0 < t) (x : E) :
    ‖x‖ = t ^ ν.re * ‖(t : ℂ) ^ (-ν) • x‖ := by
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, neg_re, Real.rpow_neg ht.le,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']

end Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `t^{-ν} g(t)` converges as `t → ∞`, for any complex `ν`, then `g(t) = O(t^{Re ν})`. -/
theorem isBigO_rpow_re_of_tendsto_cpow_neg_smul {g : ℝ → E} {ν : ℂ} {A : E}
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • g t) atTop (𝓝 A)) :
    g =O[atTop] fun t ↦ t ^ ν.re := by
  refine IsBigO.of_bound (‖A‖ + 1) ?_
  filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖)), eventually_gt_atTop 0]
    with t hbound ht
  rw [Complex.norm_eq_rpow_mul_norm_ofReal_cpow_neg_smul (ν := ν) ht,
    Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr

/-- If `f` is locally integrable on `[0, ∞)` and `t^{-ν} f(t)` converges as `t → ∞`, for any
complex `ν`, then the Laplace integrand `t ↦ e^{-st} f(t)` is integrable on `(0, ∞)` for every `s`
with `Re s > 0`. -/
theorem integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul {f : ℝ → E} {ν : ℂ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • f t) (Ioi 0) := by
  -- `f(t) = O(t^{Re ν})`, hence `f(t) = O(e^{(Re s / 2) t})`.
  exact (integrableOn_cexp_neg_mul_smul_of_isBigO_exp hf
    ((isBigO_rpow_re_of_tendsto_cpow_neg_smul hA).trans
      (isLittleO_rpow_exp_pos_mul_atTop ν.re (half_pos hs)).isBigO)
    (half_lt_self hs)).mono_set Ioi_subset_Ici_self

omit [NormedSpace ℂ E] in
/-- A bound `‖r(t)‖ ≤ ε t^{Re ν}` for all `t > T` forces `ε ≥ 0`. -/
private theorem nonneg_of_forall_norm_le_mul_rpow {r : ℝ → E} {ν : ℂ} {T ε : ℝ}
    (hbound : ∀ t ∈ Ioi T, ‖r t‖ ≤ ε * t ^ ν.re) : 0 ≤ ε :=
  nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hbound _ ((le_max_left T 0).trans_lt (lt_add_one _))))
    (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (le_max_right T 0) one_pos) _)

/-- The error estimate behind the Abelian theorem: if `‖r(t)‖ ≤ ε t^{Re ν}` for `t > T`, then
for `Re s > 0` the Laplace integral of `r` is at most
`∫₀^T ‖r‖ + ε Γ(Re ν + 1) (Re s)^{-(Re ν + 1)}`. -/
private theorem norm_setIntegral_cexp_neg_mul_smul_le {r : ℝ → E} {ν s : ℂ} {T ε : ℝ}
    (hν : -1 < ν.re) (hbound : ∀ t ∈ Ioi T, ‖r t‖ ≤ ε * t ^ ν.re) (hs : 0 < s.re) :
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • r t‖ ≤
      (∫ t in Ioc 0 T, ‖r t‖) + ε * (Real.Gamma (ν.re + 1) * (1 / s.re) ^ (ν.re + 1)) := by
  -- For `T < 0` the bound holds on `(0, ∞)` and `(0, T]` is empty, so take `T = 0`.
  wlog hT : 0 ≤ T generalizing T
  · have h := this (T := 0) (fun t ht ↦ hbound t ((not_le.mp hT).trans ht)) le_rfl
    rw [Ioc_self] at h
    rwa [Ioc_eq_empty (not_lt.mpr (not_le.mp hT).le)]
  have hε := nonneg_of_forall_norm_le_mul_rpow hbound
  -- A non-integrable integrand has integral `0`; an integrable one makes `r` locally integrable.
  by_cases hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) • r t) (Ioi 0)
  swap
  · rw [integral_undef hint, norm_zero]
    exact add_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      (mul_nonneg hε (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)))
  have hr : LocallyIntegrableOn r (Ici 0) :=
    (((integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).mpr hint).locallyIntegrableOn
        |>.continuousOn_smul isClosed_Ici.isLocallyClosed
        (by fun_prop : ContinuousOn (fun t : ℝ ↦ Complex.exp (s * t)) (Ici 0))).congr
      (ae_of_all _ fun t ↦ by simp [smul_smul, ← Complex.exp_add])
  have hr_Ioc : IntegrableOn r (Ioc 0 T) :=
    (hr.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hexp_le : ∀ t ∈ Ioc (0 : ℝ) T, ‖Complex.exp (-s * t)‖ ≤ 1 := fun t ht ↦
    Complex.norm_exp_neg_mul_ofReal_le_one hs.le ht.1.le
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
  rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT))]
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
    {T ε δ : ℝ} (hν : -1 < ν.re) (hbound : ∀ t ∈ Ioi T, ‖r t‖ ≤ ε * t ^ ν.re) (hδ : 0 < δ)
    (hsδ : δ * ‖s‖ ≤ s.re) :
    ‖s ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • r t‖ ≤
      Real.exp (Real.pi * |ν.im|) * (∫ t in Ioc 0 T, ‖r t‖) * ‖s‖ ^ (ν.re + 1) +
        ε * (Real.exp (Real.pi * |ν.im|) * Real.Gamma (ν.re + 1) * (1 / δ) ^ (ν.re + 1)) := by
  have ha : 0 ≤ ν.re + 1 := by linarith
  have hε := nonneg_of_forall_norm_le_mul_rpow hbound
  -- At `s = 0` the left side is `0`.
  rcases eq_or_ne s 0 with rfl | hs0
  · have hν' : 0 < (ν + 1).re := by simp; linarith
    rw [Complex.zero_cpow fun h ↦ by simp [h] at hν', zero_smul, norm_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)) (by positivity))
      (mul_nonneg hε (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)))
  have hsre : 0 < s.re := (mul_pos hδ (norm_pos_iff.mpr hs0)).trans_le hsδ
  have hI := norm_setIntegral_cexp_neg_mul_smul_le hν hbound hsre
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
    (hν : -1 < ν.re)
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
    rw [Complex.norm_eq_rpow_mul_norm_ofReal_cpow_neg_smul (ν := ν) ht0, mul_comm]
    gcongr
    simpa [dist_eq_norm] using hT₀ t ((le_max_left T₀ 0).trans ht.le)
  set K := ∫ t in Ioc 0 (max T₀ 0), ‖r t‖
  -- The contribution `M K |s|^{Re ν + 1}` of `(0, T]` tends to `0`.
  have hlim : Tendsto (fun s : ℂ ↦ M * K * ‖s‖ ^ (ν.re + 1)) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_norm.tendsto (0 : ℂ)).rpow_const (Or.inr ha.le)).const_mul (M * K)
    simpa [Real.zero_rpow ha.ne'] using h
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds (half_pos hη))),
    self_mem_nhdsWithin] with s hsK ⟨_, hsδ⟩
  rw [dist_zero_right]
  calc _ ≤ M * K * ‖s‖ ^ (ν.re + 1) + ε * C :=
        norm_cpow_smul_setIntegral_cexp_neg_mul_smul_le hν hbound hδ hsδ
    _ < η / 2 + η / 2 := by linarith
    _ = η := add_halves η

/-- Subtracting the power `t^ν A` from `f` leaves `Γ(ν + 1) A`: for `Re s > 0`,
`s^{ν + 1} F(s) = Γ(ν + 1) A + s^{ν + 1} ∫₀^∞ e^{-st} (f(t) - t^ν A) dt`. -/
private theorem cpow_smul_setIntegral_cexp_neg_mul_smul_eq_add [CompleteSpace E] {f : ℝ → E}
    {ν s : ℂ} (A : E) (hν : -1 < ν.re) (hs : 0 < s.re)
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
      fun h ↦ by simp [h] at hν').mpr fun h ↦ by simp [h] at hs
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
  -- The remainder `r(t) = f(t) - t^ν A` has `t^{-ν} r(t) → 0`.
  have hr0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • (f t - (t : ℂ) ^ ν • A)) atTop (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.mpr hA).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [smul_sub, smul_smul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),
      neg_add_cancel, Complex.cpow_zero, one_smul]
  have hlim := (tendsto_cpow_smul_setIntegral_of_tendsto_zero hν hr0 hδ).const_add
    (Complex.Gamma (ν + 1) • A)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, hsδ⟩
  have hs : 0 < s.re := (mul_pos hδ (norm_pos_iff.mpr hs0)).trans_le hsδ
  exact (cpow_smul_setIntegral_cexp_neg_mul_smul_eq_add A hν hs
    (integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul hf hA hs)).symm

/-- **The Abelian theorem at a vertex `s₀`** (Doetsch, Theorem 34.4). Let `f` be locally
integrable on `[0, ∞)` with values in a complex Banach space, let `Re ν > -1`, and let
`t^{-ν} e^{-s₀t} f(t) → A` as `t → ∞`. Then
`(s - s₀)^{ν + 1} ∫₀^∞ e^{-st} f(t) dt → Γ(ν + 1) A` as `s → s₀` in every sector
`δ |s - s₀| ≤ Re (s - s₀)` with `δ > 0`. The integral converges absolutely for `Re s > Re s₀`,
by `TauCeti.integrableOn_cexp_neg_mul_smul_of_tendsto_cpow_neg_smul` applied to `e^{-s₀t} f(t)`
at `s - s₀`. The case `s₀ = 0` is
`TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero`. -/
theorem tendsto_sub_cpow_smul_setIntegral_cexp_neg_mul_smul_nhds [CompleteSpace E] {f : ℝ → E}
    {ν s₀ : ℂ} {A : E} (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • Complex.exp (-s₀ * t) • f t) atTop (𝓝 A))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ (s - s₀) ^ (ν + 1) • ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • f t)
      (𝓝[{s : ℂ | s ≠ s₀ ∧ δ * ‖s - s₀‖ ≤ (s - s₀).re}] s₀)
      (𝓝 (Complex.Gamma (ν + 1) • A)) := by
  have hg : LocallyIntegrableOn (fun t : ℝ ↦ Complex.exp (-s₀ * t) • f t) (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  -- The translation `s ↦ s - s₀` maps the sector at `s₀` to the sector at `0`.
  have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[{s : ℂ | s ≠ s₀ ∧ δ * ‖s - s₀‖ ≤ (s - s₀).re}] s₀)
      (𝓝[{w : ℂ | w ≠ 0 ∧ δ * ‖w‖ ≤ w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
      eventually_nhdsWithin_of_forall fun s hs ↦ ⟨sub_ne_zero.mpr hs.1, hs.2⟩⟩
    simpa using (continuous_sub_right s₀).tendsto s₀
  refine ((tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero hg hν hA hδ).comp hsub).congr
    fun s ↦ ?_
  simp only [Function.comp_apply, smul_smul, ← Complex.exp_add]
  congr 2
  ext t
  ring_nf

end TauCeti
