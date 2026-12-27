/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.LaplaceTransform.Improper.Abscissa
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.LaplaceTransform.Truncated
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Holomorphy and differentiation of the improper Laplace transform

The improper Laplace transform `improperLaplace f` of a function `f : ℝ → E` with values in a
complex Banach space is holomorphic on the half-plane of convergence `Re s > σ_c(f)`, and its
`n`-th derivative there is the improper Laplace transform of `t ↦ (-t)ⁿ f(t)`. In particular the
improper Laplace integral of `(-t)ⁿ f(t)` converges wherever that of `f` converges, except possibly
on the boundary line `Re s = σ_c(f)`.

Both statements come from the locally uniform convergence of the truncated transforms
`s ↦ ∫₀^T e^{-st} f(t) dt` on the half-plane of convergence. Each truncation is entire, with
derivative the truncation of `-t f(t)`, so the limit is holomorphic and the derivatives of the
truncations converge to its derivatives (Weierstrass). The uniform convergence comes from the
representation through the bounded primitive `φ(t) = ∫₀^t e^{-s₀u} f(u) du` at a point `s₀` of
convergence: on a bounded part of a closed half-plane `Re (s - s₀) ≥ δ > 0`, the truncation at `T`
differs from the transform by `O(e^{-δT})`.

If `f` vanishes almost everywhere on a half-line `(T, ∞)`, the truncated integrals are eventually
constant, so the improper integral converges everywhere and the transform is entire.

## Main results

* `TauCeti.HasImproperLaplace.tendstoUniformlyOn`,
  `TauCeti.HasImproperLaplace.tendstoLocallyUniformlyOn`: if the improper integral converges at
  `s₀`, the truncated transforms converge to `improperLaplace f` uniformly on bounded parts of
  closed half-planes `Re s ≥ Re s₀ + δ`, and locally uniformly on `Re s > Re s₀`.
* `TauCeti.tendstoLocallyUniformlyOn_improperLaplace`: the truncated transforms converge locally
  uniformly on the half-plane of convergence `Re s > σ_c(f)`.
* `TauCeti.differentiableOn_improperLaplace`: the improper transform is holomorphic on
  `Re s > σ_c(f)`.
* `TauCeti.hasImproperLaplace_neg_pow_smul_iteratedDeriv`: for `Re s > σ_c(f)`, the improper
  Laplace integral of `(-t)ⁿ f(t)` converges at `s` to the `n`-th derivative of
  `improperLaplace f`.
* `MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_ae_eq_zero_Ioi`,
  `MeasureTheory.LocallyIntegrableOn.laplaceAbscissaOfConv_eq_bot_of_ae_eq_zero_Ioi`,
  `TauCeti.differentiable_improperLaplace_of_ae_eq_zero_Ioi`: a locally integrable function
  vanishing almost everywhere on `(T, ∞)` has a Laplace integral converging everywhere,
  `σ_c(f) = -∞`, and an entire transform.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §6, Theorems 6.1 and 6.2, pp. 26–28.
* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser (2011), §1.5, Theorem 1.5.1, p. 32.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s s₀ : ℂ} {F₀ : E}

/-! ### Uniform convergence of the truncated transforms -/

/-- The error bound behind the uniform convergence: if the improper Laplace integral of `f`
converges at `s₀`, its primitive `t ↦ ∫₀^t e^{-s₀u} f(u) du` is bounded by `C` on `[0, ∞)`,
`δ ≤ Re (s - s₀)` with `0 < δ`, and `‖s - s₀‖ ≤ R`, then the truncation at `T ≥ 0` differs from
the transform at `s` by at most `C (1 + R / δ) e^{-δT}`. -/
private theorem HasImproperLaplace.norm_improperLaplace_sub_intervalIntegral_le
    (h : HasImproperLaplace f s₀ F₀) {C δ R : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → ‖∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u‖ ≤ C) (hδ : 0 < δ)
    (hs : s₀.re + δ ≤ s.re) (hR : ‖s - s₀‖ ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    ‖improperLaplace f s - ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t‖ ≤
      C * (1 + R / δ) * Real.exp (-δ * T) := by
  set φ : ℝ → E := fun t ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hre : δ ≤ (s - s₀).re := by rw [sub_re]; linarith
  obtain ⟨G, hG, hF⟩ := h.exists_hasLaplace_primitive (by linarith : s₀.re < s.re)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi T), ‖φ t‖ ≤ C * Real.exp (0 * t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact hC t (hT.trans (le_of_lt ht))
  -- the tail `G - ∫₀^T e^{-(s-s₀)t} φ(t) dt` of the absolutely convergent transform of `φ`
  have htail : G - ∫ t in (0 : ℝ)..T, cexp (-(s - s₀) * t) • φ t =
      ∫ t in Ioi T, cexp (-(s - s₀) * t) • φ t := by
    rw [← hG.integral_eq, ← intervalIntegral.integral_interval_add_Ioi hG.integrable
      (IntegrableOn.mono_set hG.integrable (Ioi_subset_Ioi hT)), add_sub_cancel_left]
  have htail_le := norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp hb (by linarith)
  have hbdry : ‖cexp (-(s - s₀) * T) • φ T‖ ≤ C * Real.exp (-((s - s₀).re - 0) * T) :=
    norm_cexp_neg_mul_smul_le_mul_exp (by rw [zero_mul, Real.exp_zero, mul_one]; exact hC T hT)
  rw [sub_zero] at htail_le hbdry
  have hexp : Real.exp (-(s - s₀).re * T) ≤ Real.exp (-δ * T) := by gcongr
  rw [hF.improperLaplace_eq,
    h.locallyIntegrableOn.intervalIntegral_cexp_neg_mul_smul_eq_add s s₀ hT]
  calc ‖(s - s₀) • G - (cexp (-(s - s₀) * T) • φ T +
          (s - s₀) • ∫ t in (0 : ℝ)..T, cexp (-(s - s₀) * t) • φ t)‖
      = ‖(s - s₀) • (∫ t in Ioi T, cexp (-(s - s₀) * t) • φ t) - cexp (-(s - s₀) * T) • φ T‖ := by
        rw [← htail, smul_sub]
        congr 1
        abel
    _ ≤ ‖s - s₀‖ * (C * Real.exp (-(s - s₀).re * T) / (s - s₀).re) +
          C * Real.exp (-(s - s₀).re * T) := by
        refine norm_sub_le_of_le ?_ hbdry
        rw [norm_smul]
        gcongr
    _ ≤ R * (C * Real.exp (-δ * T) / δ) + C * Real.exp (-δ * T) := by
        gcongr
        exact div_nonneg (by positivity) (hδ.trans_le hre).le
    _ = C * (1 + R / δ) * Real.exp (-δ * T) := by
        field_simp
        ring

/-- **Uniform convergence of the truncated transforms.** If the improper Laplace integral of `f`
converges at `s₀` and `δ > 0`, then the truncated transforms `s ↦ ∫₀^T e^{-st} f(t) dt` converge to
`improperLaplace f` as `T → ∞`, uniformly on the bounded part `‖s - s₀‖ ≤ R` of the closed
half-plane `Re s ≥ Re s₀ + δ`. -/
theorem HasImproperLaplace.tendstoUniformlyOn (h : HasImproperLaplace f s₀ F₀) {δ : ℝ}
    (hδ : 0 < δ) (R : ℝ) :
    TendstoUniformlyOn (fun (T : ℝ) (s : ℂ) ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t)
      (improperLaplace f) atTop {s : ℂ | s₀.re + δ ≤ s.re ∧ ‖s - s₀‖ ≤ R} := by
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  have hlim : Tendsto (fun T : ℝ ↦ C * (1 + R / δ) * Real.exp (-δ * T)) atTop (𝓝 0) := by
    simpa only [neg_mul] using Real.tendsto_const_mul_exp_neg_mul_atTop (C * (1 + R / δ)) hδ
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop 0, hlim.eventually (gt_mem_nhds hε)] with T hT hTε s hs
  rw [dist_eq_norm]
  exact (h.norm_improperLaplace_sub_intervalIntegral_le hC hδ hs.1 hs.2 hT).trans_lt hTε

/-- **Locally uniform convergence of the truncated transforms.** If the improper Laplace integral
of `f` converges at `s₀`, then the truncated transforms `s ↦ ∫₀^T e^{-st} f(t) dt` converge to
`improperLaplace f` as `T → ∞`, locally uniformly on the open half-plane `Re s > Re s₀`. -/
theorem HasImproperLaplace.tendstoLocallyUniformlyOn (h : HasImproperLaplace f s₀ F₀) :
    TendstoLocallyUniformlyOn (fun (T : ℝ) (s : ℂ) ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t)
      (improperLaplace f) atTop {s : ℂ | s₀.re < s.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_lt continuous_const continuous_re)]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  -- `K` lies in a bounded part of a closed half-plane `Re s ≥ Re s₀ + δ` with `δ > 0`
  obtain ⟨k, hk, hmin⟩ := hK.exists_isMinOn hne continuous_re.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall s₀
  refine (h.tendstoUniformlyOn (sub_pos.mpr (hKU hk)) R).mono fun z hz ↦ ⟨?_, ?_⟩
  · linarith [show k.re ≤ z.re from hmin hz]
  · simpa only [Metric.mem_closedBall, dist_eq_norm] using hR hz

/-- **Locally uniform convergence on the half-plane of convergence.** The truncated transforms
`s ↦ ∫₀^T e^{-st} f(t) dt` converge to `improperLaplace f` as `T → ∞`, locally uniformly on the
half-plane of convergence `Re s > σ_c(f)`. -/
theorem tendstoLocallyUniformlyOn_improperLaplace (f : ℝ → E) :
    TendstoLocallyUniformlyOn (fun (T : ℝ) (s : ℂ) ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t)
      (improperLaplace f) atTop {s : ℂ | laplaceAbscissaOfConv f < (s.re : EReal)} := by
  have hU : {s : ℂ | laplaceAbscissaOfConv f < (s.re : EReal)} =
      ⋃ x ∈ {x : ℝ | ImproperLaplaceConvergent f x}, {s : ℂ | x < s.re} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, laplaceAbscissaOfConv_lt_iff,
      EReal.coe_lt_coe_iff]
  rw [hU]
  refine tendstoLocallyUniformlyOn_biUnion (fun _ _ ↦ isOpen_lt continuous_const continuous_re)
    fun x hx ↦ ?_
  obtain ⟨_, hx⟩ := improperLaplaceConvergent_iff.mp hx
  simpa only [ofReal_re] using hx.tendstoLocallyUniformlyOn

/-! ### Holomorphy and the derivatives -/

/-- **Holomorphy of the improper Laplace transform.** The improper Laplace transform of `f` is
holomorphic on the half-plane of convergence `Re s > σ_c(f)`. -/
theorem differentiableOn_improperLaplace (f : ℝ → E) :
    DifferentiableOn ℂ (improperLaplace f) {s : ℂ | laplaceAbscissaOfConv f < (s.re : EReal)} :=
  (tendstoLocallyUniformlyOn_improperLaplace f).differentiableOn
    (.of_forall fun _ ↦ differentiable_intervalIntegral_cexp_neg_mul_smul.differentiableOn)
    (isOpen_setOf_laplaceAbscissaOfConv_lt f)

/-- **Locally uniform convergence of the truncated derivatives.** On the half-plane of convergence
`Re s > σ_c(f)`, the truncated transforms `s ↦ ∫₀^T e^{-st} (-t)ⁿ f(t) dt` converge to the `n`-th
derivative of `improperLaplace f` as `T → ∞`, locally uniformly. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_improperLaplace (f : ℝ → E) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (T : ℝ) (s : ℂ) ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • (-(t : ℂ)) ^ n • f t)
      (iteratedDeriv n (improperLaplace f)) atTop
      {s : ℂ | laplaceAbscissaOfConv f < (s.re : EReal)} := by
  have hU := isOpen_setOf_laplaceAbscissaOfConv_lt f
  induction n with
  | zero =>
    simpa only [pow_zero, one_smul, iteratedDeriv_zero] using
      tendstoLocallyUniformlyOn_improperLaplace f
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine (ih.deriv (.of_forall fun _ ↦ differentiable_intervalIntegral_cexp_neg_mul_smul
      |>.differentiableOn) hU).congr_inseparable ?_
    filter_upwards [eventually_ge_atTop 0] with T hT z hz
    refine .of_eq ?_
    -- a point of convergence makes `f`, hence `(-t)ⁿ f(t)`, integrable on `[0, T]`
    obtain ⟨_, hF⟩ := improperLaplaceConvergent_iff.mp
      (improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt hz)
    have hfn : IntervalIntegrable (fun t : ℝ ↦ (-(t : ℂ)) ^ n • f t) volume 0 T :=
      (hF.locallyIntegrableOn.integrableOn_uIcc_of_Ici hT).intervalIntegrable.continuousOn_smul
        (by fun_prop)
    simp only [Function.comp_apply, (hasDerivAt_intervalIntegral_cexp_neg_mul_smul hfn z).deriv,
      pow_succ', mul_smul]

/-- **The derivatives of the improper Laplace transform.** For `Re s > σ_c(f)` and every `n`, the
improper Laplace integral of `t ↦ (-t)ⁿ f(t)` converges at `s` to the `n`-th derivative of
`improperLaplace f` at `s`. -/
theorem hasImproperLaplace_neg_pow_smul_iteratedDeriv
    (hs : laplaceAbscissaOfConv f < (s.re : EReal)) (n : ℕ) :
    HasImproperLaplace (fun t : ℝ ↦ (-(t : ℂ)) ^ n • f t) s
      (iteratedDeriv n (improperLaplace f) s) := by
  obtain ⟨_, hF⟩ := improperLaplaceConvergent_iff.mp
    (improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt hs)
  exact ⟨hF.locallyIntegrableOn.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop),
    (tendstoLocallyUniformlyOn_iteratedDeriv_improperLaplace f n).tendsto_at hs⟩

/-- **The derivative of the improper Laplace transform.** For `Re s > σ_c(f)`, the improper
Laplace integral of `t ↦ -t f(t)` converges at `s` to the derivative of `improperLaplace f`
at `s`. -/
theorem hasImproperLaplace_neg_smul_deriv (hs : laplaceAbscissaOfConv f < (s.re : EReal)) :
    HasImproperLaplace (fun t : ℝ ↦ -(t : ℂ) • f t) s (deriv (improperLaplace f) s) := by
  simpa only [pow_one, iteratedDeriv_one] using hasImproperLaplace_neg_pow_smul_iteratedDeriv hs 1

/-! ### Functions vanishing on a half-line -/

/-- If `f` is locally integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)`, then its
improper Laplace integral converges at every `s`, to the truncated integral
`∫₀^T e^{-st} f(t) dt`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_ae_eq_zero_Ioi
    (hf : LocallyIntegrableOn f (Ici 0)) {T : ℝ} (hfT : ∀ᵐ t ∂volume.restrict (Ioi T), f t = 0)
    (s : ℂ) : HasImproperLaplace f s (∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) := by
  -- the integrand vanishes almost everywhere on every interval to the right of `T`
  have hzero {a b : ℝ} (ha : T ≤ a) (hb : T ≤ b) :
      ∫ t in a..b, cexp (-s * t) • f t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hsub : Ι a b ⊆ Ioi T := fun t ht ↦ lt_of_le_of_lt (le_min ha hb) ht.1
    filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hfT)]
      with t ht ht'
    rw [ht ht', smul_zero]
  have hT₀ : ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t =
      ∫ t in (0 : ℝ)..max T 0, cexp (-s * t) • f t := by
    rcases le_total 0 T with hT | hT
    · rw [max_eq_left hT]
    · rw [max_eq_right hT, intervalIntegral.integral_same, intervalIntegral.integral_symm,
        hzero le_rfl hT, neg_zero]
  refine ⟨hf, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (max T 0)] with T' hT'
  have h₀ : 0 ≤ max T 0 := le_max_right T 0
  rw [hT₀, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_cexp_neg_mul_smul s h₀)
    ((hf.intervalIntegrable_cexp_neg_mul_smul s (h₀.trans hT')).mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le h₀ hT') right_mem_uIcc)),
    hzero (le_max_left T 0) ((le_max_left T 0).trans hT'), add_zero]

/-- If `f` is locally integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)`, then its
abscissa of convergence is `⊥`: the improper Laplace integral converges at every point. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.laplaceAbscissaOfConv_eq_bot_of_ae_eq_zero_Ioi
    (hf : LocallyIntegrableOn f (Ici 0)) {T : ℝ} (hfT : ∀ᵐ t ∂volume.restrict (Ioi T), f t = 0) :
    laplaceAbscissaOfConv f = ⊥ :=
  (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦
    ((hf.hasImproperLaplace_of_ae_eq_zero_Ioi hfT ((y - 1 : ℝ) : ℂ)).improperLaplaceConvergent
      |>.laplaceAbscissaOfConv_le).trans_lt
      (by rw [ofReal_re]; exact EReal.coe_lt_coe_iff.mpr (sub_one_lt y))

/-- If `f` vanishes almost everywhere on `(T, ∞)`, then its improper Laplace transform is entire.
(If `f` is not locally integrable on `[0, ∞)`, the improper integral converges nowhere and the
transform is `0`.) -/
theorem differentiable_improperLaplace_of_ae_eq_zero_Ioi {T : ℝ}
    (hfT : ∀ᵐ t ∂volume.restrict (Ioi T), f t = 0) : Differentiable ℂ (improperLaplace f) := by
  by_cases hf : LocallyIntegrableOn f (Ici 0)
  swap
  · have h0 : improperLaplace f = 0 := funext fun s ↦
      improperLaplace_of_not_improperLaplaceConvergent fun h ↦
        hf (improperLaplaceConvergent_iff.mp h).choose_spec.locallyIntegrableOn
    rw [h0]
    exact differentiable_const 0
  rw [← differentiableOn_univ]
  simpa only [hf.laplaceAbscissaOfConv_eq_bot_of_ae_eq_zero_Ioi hfT, EReal.bot_lt_coe,
    ofPred_true] using differentiableOn_improperLaplace f

end TauCeti
