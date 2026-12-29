/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Asymptotics.BoundedOscillation
import TauCeti.Analysis.LaplaceTransform.ExponentialDensity
import TauCeti.Analysis.LaplaceTransform.Real
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Tauberian theorems for Laplace integrals at the origin

Let `f : ℝ → E` take values in a real normed space and be locally integrable on `[0, ∞)`, and let
`F(x) = ∫₀^∞ e^{-xt} f(t) dt`. An Abelian theorem deduces the behaviour of `F(x)` as `x → 0+` from
that of `f(t)` or `∫₀^t f` as `t → ∞`. This file proves five Tauberian theorems. The first four go
back under a bound on `f`:

* if `f` is bounded near infinity and the Abel means `x F(x)` tend to `A`, then the Cesàro means
  `T⁻¹ ∫₀^T f` tend to `A`;
* (Hardy and Littlewood) if `t ‖f(t)‖` is bounded near infinity and `F(x) → A`, then the improper
  integral `∫₀^∞ f` converges to `A`;
* if `E` is complete, `t ‖f(u) - f(t)‖ ≤ M` whenever `τ ≤ t ≤ u ≤ t + δ`, for some `δ > 0`, and
  `x F(x) → A`, then `f(t) → A` itself;
* if `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M` for all `t ≥ τ`, for some `δ > 0`, and `F(x) → A`, then the
  improper integral `∫₀^∞ f` converges to `A`.

The fifth, Tauber's theorem, says exactly when the Abelian theorem can be reversed: if
`x F(x) → A`, then `f(t) → A` if and only if `f(t) - t⁻¹ ∫₀^t f → 0`.

All but the third theorem hold in every real normed space: in an incomplete one every Bochner
integral is `0`, and they reduce to `A = 0`. The third needs completeness, since `f` itself need
not be `0` there.

The bounds make the integrals `F(x)`, `x > 0`, absolutely convergent; in the third case because
`f` then grows at most linearly, and in the fourth because the integrals of `‖f‖` over the
intervals `[t, t + δ]` are bounded. None of the bounds can be dropped: `f(t) = t sin t` has
`x F(x) → 0` but divergent Cesàro means, and `f(t) = cos t` has `F(x) → 0` but a divergent improper
integral, while `f = sin` has `x F(x) → 0` and no limit.

The first theorem is the case `h = 1_{(0, 1]}` of a statement about all kernels `h ∈ L¹(0, ∞)`: for
bounded `f`, convergence of the Abel means to `A` gives `∫₀^∞ h(u) f(αu) du → (∫₀^∞ h) A` as
`α → ∞`. It holds for `h(u) = e^{-βu}`, and these functions span a dense subspace of `L¹(0, ∞)`.

The third theorem follows from the second, applied to the difference `f(t + δ) - f(t)`: its
Laplace integrals tend to `δ A - ∫₀^δ f` by the advance rule
`TauCeti.integral_exp_neg_mul_smul_comp_add_right`, so the means `δ⁻¹ ∫_T^{T+δ} f` tend to `A`,
and the oscillation bound puts `f(T)` within `M / T` of them. The fourth theorem is the third,
applied to the primitive `Φ(t) = ∫₀^t f`. The versions of these two for the improper Laplace
transform `TauCeti.improperLaplace` are in `TauCeti.Analysis.LaplaceTransform.Improper.Tauberian`.

For the fifth theorem, the Cesàro means `a(t) = t⁻¹ ∫₀^t f` are a primitive of
`h(t) = t⁻¹ (f(t) - a(t))`. If `f - a → 0`, then `h(t) = o(1/t)`, and the Laplace integrals of `h`
over `(1, ∞)` tend to `A - a(1)`, so the second theorem gives `a(t) → A`. Its consequences for the
improper integral `∫₀^∞ f` are also in `TauCeti.Analysis.LaplaceTransform.Improper.Tauberian`.

## Main results

* `TauCeti.tendsto_integral_smul_comp_mul_of_tendsto_smul_integral_exp_neg_mul_smul`: the statement
  for a general kernel.
* `TauCeti.tendsto_average_of_tendsto_smul_integral_exp_neg_mul_smul`: from Abel to Cesàro means
  for bounded functions.
* `TauCeti.tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul`: the Hardy–Littlewood
  theorem.
* `TauCeti.tendsto_of_tendsto_smul_integral_exp_neg_mul_smul`: the Tauberian theorem for the
  function itself under the oscillation bound.
* `tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul_of_forall_integral_mul_norm_le`:
  the Tauberian theorem for the primitive.
* `TauCeti.integrableOn_exp_neg_mul_smul_of_forall_integral_mul_norm_le`: the absolute convergence
  of `F(x)` for `x > 0` under the bound of the fourth theorem.
* `TauCeti.tendsto_iff_tendsto_sub_average_of_tendsto_smul_integral_exp_neg_mul_smul`: Tauber's
  theorem, that a function whose Abel means tend to `A` converges to `A` exactly when its difference
  from its Cesàro means tends to `0`.

The absolute convergence of `F(x)` for `x > 0` and bounded `f` is
`TauCeti.integrableOn_exp_neg_mul_smul_of_ae_norm_le`, in
`TauCeti.MeasureTheory.Integral.Exp.Decay`. The identity `F(x) = x ∫₀^∞ e^{-xt} Φ(t) dt` for the
primitive `Φ(t) = ∫₀^t f`, which reduces the second theorem to the first, is
`TauCeti.integral_exp_neg_mul_smul_eq_smul_integral_primitive`, in
`TauCeti.Analysis.LaplaceTransform.Real`. The linear growth of a function of bounded oscillation is
`TauCeti.isBigO_id_of_forall_mul_norm_sub_le`, in `TauCeti.Analysis.Asymptotics.BoundedOscillation`,
and the absolute convergence of `F(x)` for such a function is
`TauCeti.integrableOn_exp_neg_mul_smul_of_isBigO_id`.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Theorem 4.2.7 (p. 250), Theorem 4.2.9 (p. 253),
  Lemma 4.2.12 and Theorem 4.2.14 (p. 255) and Theorem 4.2.15 (p. 256), whose proofs are followed
  here.
* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter V, Theorem 3b,
  pp. 186–187, for Tauber's theorem.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {τ M : ℝ} {A : E}

/-! ### From Abel to Cesàro means -/

/-- The dilation means of `f` against the kernel `u ↦ e^{-βu}` are `β⁻¹` times its Abel means. -/
private theorem tendsto_integral_exp_neg_mul_smul_comp_mul
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A))
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α : ℝ ↦ ∫ u in Ioi 0, Real.exp (-β * u) • f (α * u)) atTop (𝓝 (β⁻¹ • A)) := by
  have hlim : Tendsto (fun α : ℝ ↦ β / α) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_id.const_div_atTop β,
      (eventually_gt_atTop 0).mono fun α hα ↦ div_pos hβ hα⟩
  refine ((hA.comp hlim).const_smul β⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  have hcomp : ∫ u in Ioi 0, Real.exp (-β * u) • f (α * u) =
      ∫ u in Ioi 0, (fun t ↦ Real.exp (-(β / α * t)) • f t) (α * u) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have : β / α * (α * u) = β * u := by field_simp
    simp only [this, neg_mul]
  rw [hcomp, integral_comp_mul_left_Ioi (fun t ↦ Real.exp (-(β / α * t)) • f t) 0 hα, mul_zero,
    Function.comp_apply, smul_smul]
  congr 1
  field_simp

/-- For bounded `f` with values in a Banach space, the dilation means of `f` against `k ∈ L¹(0, ∞)`
are given, for `α ≥ 1`, by a uniformly bounded family of operators on `L¹(0, ∞)`. -/
private theorem exists_clm_apply_eq_integral_smul_comp_mul [CompleteSpace E]
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M) :
    ∃ (T : ℝ → Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) →L[ℝ] E) (C : ℝ), (∀ α, ‖T α‖ ≤ C) ∧
      ∀ α ≥ 1, ∀ k, T α k = ∫ u in Ioi 0, k u • f (α * u) := by
  -- `max α 1` in place of `α` makes the bound hold for every member of the family.
  have hpos (α : ℝ) : 0 < max α 1 := lt_max_of_lt_right one_pos
  have hq (α : ℝ) := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (hpos α).ne').restrict (s := Ioi 0) (t := Ioi 0) fun _ hu ↦ mul_pos (hpos α) hu
  have hmem (α : ℝ) : MemLp (fun u ↦ f (max α 1 * u)) ∞ (volume.restrict (Ioi 0)) :=
    memLp_top_of_bound (hf.comp_quasiMeasurePreserving (hq α)) M ((hq α).ae hM)
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing (volume.restrict (Ioi (0 : ℝ))) 1 ∞
  refine ⟨fun α ↦ B.flip (hmem α).toLp, ‖B.flip‖ * max M 0, fun α ↦ ?_, fun α hα k ↦ ?_⟩
  · refine B.flip.le_opNorm_of_le (Lp.norm_le_of_ae_bound_top (le_max_right M 0) ?_)
    filter_upwards [(hmem α).coeFn_toLp, (hq α).ae hM] with u hu huM
    rw [hu]
    exact huM.trans (le_max_left M 0)
  · rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ((hmem α).coeFn_toLp.mono fun u hu ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, hu]
    rw [max_eq_left hα]

/-- **Abel means determine all dilation means of a bounded function.** Let `f` be bounded almost
everywhere on `(0, ∞)`, and let `x ∫₀^∞ e^{-xt} f(t) dt → A` as `x → 0+`. Then
`∫₀^∞ h(u) f(αu) du → (∫₀^∞ h) A` as `α → ∞`, for every `h` integrable on `(0, ∞)`. -/
theorem tendsto_integral_smul_comp_mul_of_tendsto_smul_integral_exp_neg_mul_smul
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A))
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0)) :
    Tendsto (fun α : ℝ ↦ ∫ u in Ioi 0, h u • f (α * u)) atTop (𝓝 ((∫ u in Ioi 0, h u) • A)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, smul_zero, tendsto_const_nhds_iff] at hA ⊢
    rw [← hA, smul_zero]
  obtain ⟨T, C, hC, hT⟩ := exists_clm_apply_eq_integral_smul_comp_mul hf hM
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2
    topologicalClosure_span_exp_neg_mul_eq_top
  -- On the exponentials the operators converge to `k ↦ (∫ k) • A`.
  have hexp : ∀ k ∈ {g : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) | ∃ β : ℝ, 0 < β ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun u ↦ Real.exp (-β * u)},
      Tendsto (fun α ↦ T α k) atTop (𝓝 (L1.integralCLM.smulRight A k)) := by
    rintro k ⟨β, hβ, hk⟩
    have hval : L1.integralCLM k = β⁻¹ := by
      rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae hk,
        integral_Ioi_exp_neg_mul hβ.le]
    rw [ContinuousLinearMap.smulRight_apply, hval]
    refine (tendsto_integral_exp_neg_mul_smul_comp_mul hA hβ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with α hα
    rw [hT α hα]
    exact integral_congr_ae (hk.mono fun u hu ↦ by simp only [hu])
  obtain ⟨S, hS⟩ := ContinuousLinearMap.exists_tendsto_apply_of_dense_span hdense (.of_forall hC)
    fun k hk ↦ ⟨_, hexp k hk⟩
  have hSA : S = L1.integralCLM.smulRight A :=
    ContinuousLinearMap.ext_on hdense fun k hk ↦ tendsto_nhds_unique (hS k) (hexp k hk)
  have h := hS (hh.toL1 h)
  rw [hSA, ContinuousLinearMap.smulRight_apply, ← L1.integral_eq, L1.integral_eq_integral,
    integral_congr_ae hh.coeFn_toL1] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with α hα
  rw [hT α hα]
  exact integral_congr_ae (hh.coeFn_toL1.mono fun u hu ↦ by simp only [hu])

/-- From Abel to Cesàro means, for a function bounded on all of `(0, ∞)`: the kernel is the
indicator function of `(0, 1]`. -/
private theorem tendsto_average_of_ae_norm_le
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 A) := by
  have hone : ∫ u in Ioi (0 : ℝ), (Ioc 0 1).indicator (fun _ ↦ (1 : ℝ)) u = 1 := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
    simp
  have hker := tendsto_integral_smul_comp_mul_of_tendsto_smul_integral_exp_neg_mul_smul hf hM hA
    (Integrable.of_integral_ne_zero (hone.trans_ne one_ne_zero))
  rw [hone, one_smul] at hker
  refine hker.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [integral_indicator_one_smul measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left _ hT.ne', mul_zero, mul_one]

/-- **From Abel to Cesàro means.** Let `f` be locally integrable on `[0, ∞)` and bounded almost
everywhere on `[τ, ∞)`. If `x ∫₀^∞ e^{-xt} f(t) dt → A` as `x → 0+`, then `T⁻¹ ∫₀^T f → A` as
`T → ∞`. -/
theorem tendsto_average_of_tendsto_smul_integral_exp_neg_mul_smul
    (hf : LocallyIntegrableOn f (Ici 0)) (hM : ∀ᵐ t ∂volume.restrict (Ici τ), ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 A) := by
  -- Replace `f` by the bounded function `1_{(a, ∞)} f`; this changes neither limit.
  set a : ℝ := max τ 0
  have ha : 0 ≤ a := le_max_right _ _
  have haI : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha
  have hfa : IntervalIntegrable f volume 0 a :=
    hf.intervalIntegrable (by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self)
  have hgM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖(Ioi a).indicator f t‖ ≤ max M 0 := by
    have h := ae_restrict_of_ae_restrict_of_subset
      ((Ioi_subset_Ioi (le_max_left τ 0)).trans Ioi_subset_Ici_self) hM
    refine ae_restrict_of_ae (((ae_restrict_iff' measurableSet_Ioi).1 h).mono fun t ht ↦ ?_)
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_apply_le' (fun hta ↦ (ht hta).trans (le_max_left M 0))
      fun _ ↦ le_max_right M 0
  have hgA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • (Ioi a).indicator f t)
      (𝓝[>] 0) (𝓝 A) := by
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h := hA.sub (hid.smul hfa.tendsto_intervalIntegral_exp_neg_mul_smul)
    rw [zero_smul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hi := integrableOn_exp_neg_mul_smul_of_ae_norm_le hf hM hx
    simp_rw [← indicator_smul_apply _ fun t ↦ Real.exp (-(x * t))]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 haI, ← smul_sub,
      ← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set haI), add_sub_cancel_left]
  have hsum := (tendsto_average_of_ae_norm_le ((hf.aestronglyMeasurable.mono_set
    Ioi_subset_Ici_self).indicator measurableSet_Ioi) hgM hgA).add
    (tendsto_inv_atTop_zero.smul_const (∫ t in (0 : ℝ)..a, f t))
  rw [zero_smul, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop a] with T haT
  have hfT : IntervalIntegrable f volume a T :=
    hf.intervalIntegrable (by rw [uIcc_of_le haT]; exact fun _ h ↦ ha.trans h.1)
  rw [intervalIntegral.integral_of_le (ha.trans haT), setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, max_eq_right ha, ← intervalIntegral.integral_of_le haT, ← smul_add, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hfa hfT]

/-! ### The Hardy–Littlewood theorem -/

/-- The indicator function of `[0, 1]` and `e^{-r}` differ by at most `r e^{1 - r}` for `r ≥ 0`. -/
private theorem abs_ite_sub_exp_neg_le {r : ℝ} (hr : 0 ≤ r) :
    |(if r ≤ 1 then 1 else 0) - Real.exp (-r)| ≤ r * (Real.exp 1 * Real.exp (-r)) := by
  rw [← Real.exp_add]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hr)))]
    have h1 : 1 ≤ Real.exp (1 + -r) := Real.one_le_exp (by linarith)
    nlinarith [Real.add_one_le_exp (-r)]
  · rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (by linarith)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (not_le.1 h).le)

/-- If `t ‖f(t)‖ ≤ M` for almost every `t > a`, where `a > 0`, then the partial integral
`∫₀^T f` differs from the Laplace integral of `f` at `T⁻¹` by a bounded amount. -/
private theorem norm_intervalIntegral_sub_integral_exp_le (hf : LocallyIntegrableOn f (Ici 0))
    {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ t ∂volume.restrict (Ioi a), t * ‖f t‖ ≤ M)
    (hi : IntegrableOn (fun t ↦ Real.exp (-(T⁻¹ * t)) • f t) (Ioi 0)) :
    ‖(∫ t in (0 : ℝ)..T, f t) - ∫ t in Ioi 0, Real.exp (-(T⁻¹ * t)) • f t‖ ≤
      (∫ t in Ioc 0 a, ‖f t‖) + Real.exp 1 * M := by
  have hT : 0 < T := ha.trans_le haT
  have hfI {b : ℝ} : IntegrableOn f (Ioc 0 b) :=
    (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 : IntegrableOn ((Ioc 0 T).indicator f) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hfI).integrableOn
  have h2 : IntegrableOn ((Ioc 0 a).indicator fun t ↦ ‖f t‖) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hfI.norm).integrableOn
  have h3 : IntegrableOn (fun t ↦ Real.exp 1 * M * T⁻¹ * Real.exp (-T⁻¹ * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (inv_pos.2 hT)).const_mul _
  have hsplit : (∫ t in (0 : ℝ)..T, f t) - ∫ t in Ioi 0, Real.exp (-(T⁻¹ * t)) • f t =
      ∫ t in Ioi 0, ((Ioc 0 T).indicator f t - Real.exp (-(T⁻¹ * t)) • f t) := by
    rw [integral_sub h1 hi, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self, intervalIntegral.integral_of_le hT.le]
  rw [hsplit]
  refine (norm_integral_le_of_norm_le (h2.add h3) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).1 hM)] with t (ht : 0 < t) htM
    have hle : T⁻¹ * t ≤ 1 ↔ t ≤ T := by rw [inv_mul_le_iff₀ hT, mul_one]
    have hw : (Ioc 0 T).indicator f t - Real.exp (-(T⁻¹ * t)) • f t =
        ((if T⁻¹ * t ≤ 1 then 1 else 0) - Real.exp (-(T⁻¹ * t))) • f t := by
      by_cases htT : t ≤ T <;> simp [hle, htT, ht, sub_smul]
    rw [hw, norm_smul, Real.norm_eq_abs, Pi.add_apply]
    by_cases hta : t ≤ a
    · have hexp : Real.exp (-(T⁻¹ * t)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      rw [indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht, hta⟩), ite_eq_left (hle.2 (hta.trans haT)),
        abs_of_nonneg (sub_nonneg.2 hexp)]
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (Real.exp_pos _).le)) (by positivity)
    · rw [indicator_of_notMem (show t ∉ Ioc 0 a from fun h ↦ hta h.2), zero_add]
      calc _ ≤ T⁻¹ * t * (Real.exp 1 * Real.exp (-(T⁻¹ * t))) * ‖f t‖ := by
            gcongr
            exact abs_ite_sub_exp_neg_le (by positivity)
        _ = T⁻¹ * (Real.exp 1 * Real.exp (-(T⁻¹ * t))) * (t * ‖f t‖) := by ring
        _ ≤ T⁻¹ * (Real.exp 1 * Real.exp (-(T⁻¹ * t))) * M := by
          gcongr
          exact htM (not_le.1 hta)
        _ = _ := by rw [neg_mul]; ring
  · simp only [Pi.add_apply]
    rw [integral_add h2 h3, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self, integral_const_mul,
      integral_Ioi_exp_neg_mul (inv_pos.2 hT).le]
    field_simp

/-- If `t ‖f(t)‖ ≤ M` for almost every `t > a`, where `a > 0`, then `∫₀^T f` is slowly
oscillating. -/
private theorem norm_intervalIntegral_sub_le (hf : LocallyIntegrableOn f (Ici 0)) {a t u : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (htu : t ≤ u)
    (hM : ∀ᵐ s ∂volume.restrict (Ioi a), s * ‖f s‖ ≤ M) :
    ‖(∫ s in (0 : ℝ)..u, f s) - ∫ s in (0 : ℝ)..t, f s‖ ≤ M / t * (u - t) := by
  have ht : 0 < t := ha.trans_le hat
  have hfi {b : ℝ} (hb : 0 ≤ b) : IntervalIntegrable f volume 0 b :=
    hf.intervalIntegrable (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (le_min le_rfl hb)))
  rw [intervalIntegral.integral_interval_sub_left (hfi (ht.le.trans htu)) (hfi ht.le),
    ← abs_of_nonneg (sub_nonneg.2 htu)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hM] with s hs hsI
  rw [uIoc_of_le htu] at hsI
  rw [le_div_iff₀ ht, mul_comm]
  exact (mul_le_mul_of_nonneg_right hsI.1.le (norm_nonneg _)).trans (hs (hat.trans_lt hsI.1))

/-- **The Hardy–Littlewood Tauberian theorem.** Let `f` be locally integrable on `[0, ∞)` with
`t ‖f(t)‖ ≤ M` for almost every `t ≥ τ`. If `∫₀^∞ e^{-xt} f(t) dt → A` as `x → 0+`, then
`∫₀^T f → A` as `T → ∞`: the improper integral `∫₀^∞ f` converges to `A`. -/
theorem tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul
    (hf : LocallyIntegrableOn f (Ici 0)) (hM : ∀ᵐ t ∂volume.restrict (Ici τ), t * ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 A) := by
  by_cases hE : CompleteSpace E
  swap
  · simpa only [intervalIntegral, integral_of_not_completeSpace hE, sub_self,
      tendsto_const_nhds_iff] using hA
  -- Enlarge `τ` and `M` so that `a ≥ 1` and `K ≥ 0`; then `f` is bounded by `K` on `(a, ∞)`.
  set a : ℝ := max τ 1
  set K : ℝ := max M 0
  have ha1 : 1 ≤ a := le_max_right _ _
  have ha : 0 < a := one_pos.trans_le ha1
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ᵐ t ∂volume.restrict (Ioi a), t * ‖f t‖ ≤ K :=
    (ae_restrict_of_ae_restrict_of_subset
      ((Ioi_subset_Ioi (le_max_left τ 1)).trans Ioi_subset_Ici_self) hM).mono
      fun t ht ↦ ht.trans (le_max_left M 0)
  have hbdd : ∀ᵐ t ∂volume.restrict (Ici a), ‖f t‖ ≤ K := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [hK, ae_restrict_mem measurableSet_Ioi] with t ht (hta : a < t)
    exact (le_mul_of_one_le_left (norm_nonneg _) (ha1.trans hta.le)).trans ht
  have hi {x : ℝ} (hx : 0 < x) := integrableOn_exp_neg_mul_smul_of_ae_norm_le hf hbdd hx
  have hΦ : LocallyIntegrableOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) :=
    (hf.continuousOn_primitive_of_ordConnected ordConnected_Ici 0).locallyIntegrableOn
      measurableSet_Ici
  -- The primitive of `f` is bounded, and its Abel means are the Laplace integrals of `f`.
  obtain ⟨b, hb⟩ : ∃ b, ∀ T ≥ b, ‖∫ t in (0 : ℝ)..T, f t‖ ≤
      (∫ t in Ioc 0 a, ‖f t‖) + Real.exp 1 * K + (‖A‖ + 1) := by
    refine eventually_atTop.1 ?_
    filter_upwards [eventually_ge_atTop a, (hA.comp tendsto_inv_atTop_nhdsGT_zero).norm.eventually
      (gt_mem_nhds (lt_add_one ‖A‖))] with T haT hT
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (norm_intervalIntegral_sub_integral_exp_le
      hf ha haT hK0 hK (hi (inv_pos.2 (ha.trans_le haT)))) hT.le)
  have hcesaro := tendsto_average_of_tendsto_smul_integral_exp_neg_mul_smul hΦ
    (ae_restrict_of_forall_mem measurableSet_Ici hb)
    (hA.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦
      integral_exp_neg_mul_smul_eq_smul_integral_primitive hx (hi hx)))
  refine tendsto_of_tendsto_average_of_slowlyOscillating hΦ (fun ε hε ↦ ?_) hcesaro
  refine ⟨1 + ε / (K + 1), lt_add_of_pos_right _ (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop a] with t hat u hu
  have ht : 0 < t := ha.trans_le hat
  calc _ ≤ K / t * (u - t) := norm_intervalIntegral_sub_le hf ha hat hu.1 hK
    _ ≤ K / t * (ε / (K + 1) * t) := by gcongr; linarith [hu.2]
    _ = ε * (K / (K + 1)) := by field_simp
    _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

/-! ### A Tauberian theorem for the function itself -/

/-- If the Abel means of `f` tend to `A`, then the Laplace integrals of the difference
`t ↦ f(t + δ) - f(t)` tend to `δ A - ∫₀^δ f` as `x → 0+`. -/
private theorem tendsto_integral_exp_neg_mul_smul_comp_add_right_sub {δ : ℝ} (hδ : 0 ≤ δ)
    (hi : ∀ x > 0, IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0))
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi 0, Real.exp (-(x * t)) • (f (t + δ) - f t)) (𝓝[>] 0)
      (𝓝 (δ • A - ∫ t in (0 : ℝ)..δ, f t)) := by
  have hf : LocallyIntegrableOn f (Ici 0) :=
    locallyIntegrableOn_of_integrableOn_exp_neg_mul_smul (hi 1 one_pos)
  -- `(e^{xδ} - 1) / x → δ` and `e^{xδ} → 1`
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.exp (x * δ) - 1)) (𝓝[>] 0) (𝓝 δ) :=
    ((Real.tendsto_exp_mul_sub_one_div δ).mono_left (nhdsGT_le_nhdsNE 0)).congr fun x ↦ by
      rw [div_eq_inv_mul, mul_comm δ]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (x * δ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x * δ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hI := (hf.intervalIntegrable (x := 0) (y := δ)
    (by rw [uIcc_of_le hδ]; exact Icc_subset_Ici_self)).tendsto_intervalIntegral_exp_neg_mul_smul
  have hlim := (hslope.smul hA).sub (hexp.smul hI)
  rw [one_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hshift : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f (t + δ)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_add_right_iff (f := fun t ↦ Real.exp (-(x * t)) • f t)
      (a := 0) (c := δ)).2 ((hi x hx).mono_set (Ioi_subset_Ioi (by simpa using hδ)))
    refine IntegrableOn.congr_fun (Integrable.smul (Real.exp (x * δ)) h) (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.smul_apply, smul_smul, ← Real.exp_add]
    ring_nf
  have hsc : x⁻¹ * (Real.exp (x * δ) - 1) * x = Real.exp (x * δ) - 1 := by field_simp
  simp_rw [smul_sub]
  rw [integral_sub hshift (hi x hx), integral_exp_neg_mul_smul_comp_add_right hδ (hi x hx),
    smul_smul, hsc, sub_smul, one_smul, smul_sub]
  abel

/-- **A Tauberian theorem for the function itself.** Let `f` be locally integrable on `[0, ∞)`,
with values in a real Banach space, and let `t ‖f(u) - f(t)‖ ≤ M` whenever
`τ ≤ t ≤ u ≤ t + δ`, for some `δ > 0`. If `x ∫₀^∞ e^{-xt} f(t) dt → A` as `x → 0+`, then
`f(t) → A` as `t → ∞`.

The bound makes `f` grow at most linearly, so the Laplace integrals converge absolutely for
`x > 0`. -/
theorem tendsto_of_tendsto_smul_integral_exp_neg_mul_smul [CompleteSpace E]
    (hf : LocallyIntegrableOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ t ≥ τ, ∀ u ∈ Icc t (t + δ), t * ‖f u - f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto f atTop (𝓝 A) := by
  have hfi {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : IntervalIntegrable f volume b c :=
    hf.intervalIntegrable fun t ht ↦ (le_min hb hc).trans ht.1
  -- The difference `g(t) = f(t + δ) - f(t)` satisfies `t ‖g(t)‖ ≤ M` for `t ≥ τ`.
  set g : ℝ → E := fun t ↦ f (t + δ) - f t
  have hg : LocallyIntegrableOn g (Ici 0) :=
    (hf.comp_add_right_of_mapsTo fun t (ht : t ∈ Ici 0) ↦ show t + δ ∈ Ici 0 from
      mem_Ici.2 (by linarith [mem_Ici.1 ht])).sub hf
  have hgM : ∀ t ≥ τ, t * ‖g t‖ ≤ M := fun t ht ↦ hM t ht (t + δ) ⟨by linarith, le_rfl⟩
  have hi (x : ℝ) (hx : 0 < x) := integrableOn_exp_neg_mul_smul_of_isBigO_id hf
    (isBigO_id_of_forall_mul_norm_sub_le hδ hM) hx
  -- By the Hardy–Littlewood theorem for `g`, the means `δ⁻¹ ∫_T^{T+δ} f` tend to `A`.
  have hHL := tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul hg
    (ae_restrict_of_forall_mem measurableSet_Ici hgM)
    (tendsto_integral_exp_neg_mul_smul_comp_add_right_sub hδ.le hi hA)
  have hmean : Tendsto (fun T ↦ δ⁻¹ • ∫ t in T..T + δ, f t) atTop (𝓝 A) := by
    have h := (hHL.add_const (∫ t in (0 : ℝ)..δ, f t)).const_smul δ⁻¹
    rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hsh : IntervalIntegrable (fun t ↦ f (t + δ)) volume 0 T := by
      simpa using (hfi hδ.le (by linarith : 0 ≤ T + δ)).comp_add_right δ
    simp only [g]
    rw [intervalIntegral.integral_sub hsh (hfi le_rfl hT), intervalIntegral.integral_comp_add_right,
      zero_add,
      intervalIntegral.integral_interval_sub_interval_comm' (hfi hδ.le (by linarith))
        (hfi le_rfl hT) (hfi hδ.le le_rfl), sub_add_cancel]
  -- And `f(T)` is within `M / T` of that mean.
  have hdiff : Tendsto (fun T ↦ f T - δ⁻¹ • ∫ t in T..T + δ, f t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ ↦ M / T) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (max τ 1)] with T hT
    have hT0 : 0 < T := one_pos.trans_le ((le_max_right _ _).trans hT)
    simpa only [add_sub_cancel_left] using
      TauCeti.intervalIntegral.norm_sub_inv_smul_integral_le (lt_add_of_pos_right T hδ)
        (hfi hT0.le (by linarith)) fun u hu ↦ (le_div_iff₀ hT0).2 <| by
          rw [mul_comm]
          exact hM T ((le_max_left _ _).trans hT) u ⟨hu.1.le, hu.2⟩
  simpa using hdiff.add hmean

/-! ### A Tauberian theorem for the primitive -/

omit [NormedSpace ℝ E] in
/-- If `0 ≤ t ≤ u ≤ t + δ` and `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M`, then `t ∫_t^u ‖f‖ ≤ M`. -/
private theorem mul_intervalIntegral_norm_le (hf : LocallyIntegrableOn f (Ici 0)) {δ t u : ℝ}
    (ht : 0 ≤ t) (hu : u ∈ Icc t (t + δ)) (hM : ∫ r in t..t + δ, r * ‖f r‖ ≤ M) :
    t * ∫ r in t..u, ‖f r‖ ≤ M := by
  have hfi {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : IntervalIntegrable f volume b c :=
    hf.intervalIntegrable fun r hr ↦ (le_min hb hc).trans hr.1
  have hu0 : 0 ≤ u := ht.trans hu.1
  have hr {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
      IntervalIntegrable (fun r ↦ r * ‖f r‖) volume b c :=
    (hfi hb hc).norm.continuousOn_mul continuousOn_id
  calc t * ∫ r in t..u, ‖f r‖ = ∫ r in t..u, t * ‖f r‖ :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ r in t..u, r * ‖f r‖ :=
        intervalIntegral.integral_mono_on hu.1 ((hfi ht hu0).norm.const_mul t) (hr ht hu0)
          fun r hr ↦ mul_le_mul_of_nonneg_right hr.1 (norm_nonneg _)
    _ ≤ ∫ r in t..t + δ, r * ‖f r‖ :=
        intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
            mul_nonneg (ht.trans hr.1.le) (norm_nonneg _))
          (hr ht (by linarith [hu.1, hu.2]))
    _ ≤ M := hM

/-- If `0 ≤ t ≤ u ≤ t + δ` and `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M`, then the primitive `Φ(t) = ∫₀^t f`
satisfies `t ‖Φ(u) - Φ(t)‖ ≤ M`. -/
private theorem mul_norm_intervalIntegral_sub_le (hf : LocallyIntegrableOn f (Ici 0)) {δ t u : ℝ}
    (ht : 0 ≤ t) (hu : u ∈ Icc t (t + δ)) (hM : ∫ r in t..t + δ, r * ‖f r‖ ≤ M) :
    t * ‖(∫ r in (0 : ℝ)..u, f r) - ∫ r in (0 : ℝ)..t, f r‖ ≤ M := by
  have hfi {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : IntervalIntegrable f volume b c :=
    hf.intervalIntegrable fun r hr ↦ (le_min hb hc).trans hr.1
  rw [intervalIntegral.integral_interval_sub_left (hfi le_rfl (ht.trans hu.1)) (hfi le_rfl ht)]
  exact (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hu.1) ht).trans
    (mul_intervalIntegral_norm_le hf ht hu hM)

/-- If `f` is locally integrable on `[0, ∞)` and `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M` for all `t ≥ τ`, for
some `δ > 0`, then the Laplace integral of `f` converges absolutely at every real `x > 0`. -/
theorem integrableOn_exp_neg_mul_smul_of_forall_integral_mul_norm_le
    (hf : LocallyIntegrableOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ t ≥ τ, ∫ r in t..t + δ, r * ‖f r‖ ≤ M) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0) := by
  refine integrableOn_exp_neg_mul_smul_of_forall_integral_norm_le hf hδ (a := max τ 1) (M := M)
    (fun t ht ↦ ?_) hx
  -- For `t ≥ 1`, `∫_t^{t+δ} ‖f‖ ≤ t ∫_t^{t+δ} ‖f‖ ≤ M`.
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  exact (le_mul_of_one_le_left (intervalIntegral.integral_nonneg (by linarith)
    fun _ _ ↦ norm_nonneg _) ht1).trans (mul_intervalIntegral_norm_le hf (by linarith)
      ⟨by linarith, le_rfl⟩ (hM t ((le_max_left _ _).trans ht)))

/-- **The Tauberian theorem for the primitive.** Let `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M` for all `t ≥ τ`,
for some `δ > 0`. If `∫₀^∞ e^{-xt} f(t) dt → A` as `x → 0+`, then the improper integral `∫₀^∞ f`
converges to `A`.

Neither local integrability of `f` nor completeness of `E` is assumed: if either fails,
`∫₀^T f` is `0` for large `T` and `A = 0`. -/
theorem
    tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul_of_forall_integral_mul_norm_le
    {δ : ℝ} (hδ : 0 < δ) (hM : ∀ t ≥ τ, ∫ r in t..t + δ, r * ‖f r‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 A) := by
  by_cases hE : CompleteSpace E
  swap
  · simpa only [intervalIntegral, integral_of_not_completeSpace hE, sub_self,
      tendsto_const_nhds_iff] using hA
  by_cases hf : LocallyIntegrableOn f (Ici 0)
  swap
  · have h0 (x : ℝ) : ∫ t in Ioi 0, Real.exp (-(x * t)) • f t = 0 :=
      integral_undef fun hi ↦ hf (locallyIntegrableOn_of_integrableOn_exp_neg_mul_smul hi)
    simp only [h0, tendsto_const_nhds_iff] at hA
    rw [← hA]
    exact tendsto_intervalIntegral_zero_of_not_locallyIntegrableOn_Ici hf
  have hΦ : LocallyIntegrableOn (fun t ↦ ∫ r in (0 : ℝ)..t, f r) (Ici 0) :=
    (hf.continuousOn_primitive_of_ordConnected ordConnected_Ici 0).locallyIntegrableOn
      measurableSet_Ici
  refine tendsto_of_tendsto_smul_integral_exp_neg_mul_smul hΦ hδ (τ := max τ 0)
    (fun t ht u hu ↦ mul_norm_intervalIntegral_sub_le hf ((le_max_right _ _).trans ht) hu
      (hM t ((le_max_left _ _).trans ht)))
    (hA.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦
      integral_exp_neg_mul_smul_eq_smul_integral_primitive hx
        (integrableOn_exp_neg_mul_smul_of_forall_integral_mul_norm_le hf hδ hM hx)))

/-! ### Tauber's theorem for Abel means -/

variable {φ : ℝ → E}

/-- Let `h(t) = t⁻¹ (φ(t) - a(t))` for `t > 1` and `h(t) = 0` for `t ≤ 1`, where `a` are the Cesàro
means of `φ`. Then `h` is locally integrable on `[0, ∞)`, and `∫₀^t h = a(t) - a(1)` for
`t ≥ 1`. -/
private theorem locallyIntegrableOn_and_integral_indicator_inv_smul_sub_average
    (hφ : LocallyIntegrableOn φ (Ici 0)) :
    LocallyIntegrableOn
        ((Ioi 1).indicator fun t ↦ t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)) (Ici 0) ∧
      ∀ t : ℝ, 1 ≤ t →
        ∫ s in (0 : ℝ)..t,
            (Ioi 1).indicator (fun t ↦ t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)) s =
          t⁻¹ • (∫ u in (0 : ℝ)..t, φ u) - ∫ u in (0 : ℝ)..1, φ u := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hsub : Ici (1 : ℝ) ⊆ Ici 0 := Ici_subset_Ici.2 zero_le_one
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ici 1) :=
      continuousOn_inv₀.mono fun t ht ↦ (one_pos.trans_le ht).ne'
    refine LocallyIntegrableOn.indicator_of_closure ?_ measurableSet_Ioi.nullMeasurableSet
    rw [closure_Ioi, inter_eq_right.2 hsub]
    exact ((hφ.mono_set hsub).sub ((hinv.smul ((hφ.continuousOn_primitive_of_ordConnected
      ordConnected_Ici 0).mono hsub)).locallyIntegrableOn measurableSet_Ici)).continuousOn_smul
      isClosed_Ici.isLocallyClosed hinv
  · rw [intervalIntegral.integral_of_le (zero_le_one.trans ht),
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right zero_le_one,
      ← intervalIntegral.integral_of_le ht, integral_inv_smul_sub_average (hφ.intervalIntegrable
        (by rw [uIcc_of_le (zero_le_one.trans ht)]; exact Icc_subset_Ici_self)) one_pos ht, inv_one,
      one_smul]

/-- Let the Abel means of `φ` tend to `A`, and let `φ(t) - ∫₀^t g → c` as `t → ∞`. Then the Laplace
integrals `∫₀^∞ e^{-xt} g(t) dt` tend to `A - c` as `x → 0+`. -/
private theorem tendsto_integral_exp_neg_mul_smul_of_tendsto_sub_integral [CompleteSpace E]
    {g : ℝ → E} {c : E} (hφ : LocallyIntegrableOn φ (Ici 0))
    (hφi : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) • φ t) (Ioi 0))
    (hg : LocallyIntegrableOn g (Ici 0))
    (hgi : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) • g t) (Ioi 0))
    (hc : Tendsto (fun t : ℝ ↦ φ t - ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 c))
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • φ t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi 0, Real.exp (-(x * t)) • g t) (𝓝[>] 0) (𝓝 (A - c)) := by
  -- The remainder `r = φ - ∫₀ g` tends to `c`, so its Abel means do as well.
  set r : ℝ → E := fun t ↦ φ t - ∫ s in (0 : ℝ)..t, g s
  have hr : LocallyIntegrableOn r (Ici 0) := hφ.sub ((hg.continuousOn_primitive_of_ordConnected
    ordConnected_Ici 0).locallyIntegrableOn measurableSet_Ici)
  obtain ⟨τ, hτ⟩ := eventually_atTop.1 (hc.norm.eventually (ge_mem_nhds (lt_add_one ‖c‖)))
  have hrA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • r t) (𝓝[>] 0)
      (𝓝 c) := by
    simpa using tendsto_pow_succ_smul_integral_exp_neg_mul_mul_pow_smul_nhdsGT_zero hr hc 0
  refine (hA.sub hrA).congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  refine Eq.trans ?_ (integral_exp_neg_mul_smul_eq_smul_integral_primitive hx (hgi hx)).symm
  rw [← smul_sub, ← integral_sub (hφi hx) (integrableOn_exp_neg_mul_smul_of_ae_norm_le hr
    (ae_restrict_of_forall_mem measurableSet_Ici hτ) hx)]
  simp only [r, ← smul_sub, sub_sub_cancel]

/-- **Tauber's theorem for Abel means.** Let `φ` be locally integrable on `[0, ∞)`, and let its
Abel means `x ∫₀^∞ e^{-xt} φ(t) dt` tend to `A` as `x → 0+`. Then `φ(t) → A` as `t → ∞` if and only
if the difference `φ(t) - t⁻¹ ∫₀^t φ` of `φ` and its Cesàro means tends to `0`. -/
theorem tendsto_iff_tendsto_sub_average_of_tendsto_smul_integral_exp_neg_mul_smul
    (hφ : LocallyIntegrableOn φ (Ici 0))
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • φ t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto φ atTop (𝓝 A) ↔
      Tendsto (fun t : ℝ ↦ φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u) atTop (𝓝 0) := by
  by_cases hE : CompleteSpace E
  swap
  · -- Every Bochner integral is `0`, so `A = 0` and the two sides agree.
    simp only [intervalIntegral, integral_of_not_completeSpace hE, smul_zero, sub_self, sub_zero,
      tendsto_const_nhds_iff] at hA ⊢
    rw [← hA]
  refine ⟨fun h ↦ by simpa using h.sub (tendsto_average_of_tendsto hφ h), fun h ↦ ?_⟩
  obtain ⟨hh, hP⟩ := locallyIntegrableOn_and_integral_indicator_inv_smul_sub_average hφ
  set g : ℝ → E := (Ioi 1).indicator fun t ↦ t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)
  set a₁ : E := ∫ u in (0 : ℝ)..1, φ u
  -- `t ‖g(t)‖ = ‖φ(t) - a(t)‖` is at most `1` near infinity.
  obtain ⟨τ, hτ⟩ := eventually_atTop.1
    (h.norm.eventually (ge_mem_nhds (norm_zero.trans_lt one_pos)))
  have hg : ∀ t ∈ Ici (max τ 1), t * ‖g t‖ ≤ 1 := fun t ht ↦ by
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 < t := one_pos.trans_le ht1
    refine (mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) ht0.le).trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, mul_inv_cancel_left₀ ht0.ne']
    exact hτ t ((le_max_left _ _).trans ht)
  have hgi {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • g t) (Ioi 0) :=
    integrableOn_exp_neg_mul_smul_of_ae_norm_le hh
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ (le_mul_of_one_le_left
        (norm_nonneg _) ((le_max_right τ 1).trans ht)).trans (hg t ht)) hx
  have hr : Tendsto (fun t ↦ φ t - ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 a₁) := by
    have h' := h.add_const a₁
    rw [zero_add] at h'
    refine h'.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    simp only [hP t ht]
    abel
  -- The Hardy–Littlewood theorem gives `∫₀^t g → A - a(1)`.
  have hlim := (tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul hh
    (ae_restrict_of_forall_mem measurableSet_Ici hg)
    (tendsto_integral_exp_neg_mul_smul_of_tendsto_sub_integral hφ
      (integrableOn_exp_neg_mul_smul_of_isBigO_id hφ ((isLittleO_log_of_tendsto_sub_average hφ
        h).trans Real.isLittleO_log_id_atTop).isBigO) hh hgi hr hA)).add hr
  simpa using hlim

end Real

end TauCeti
