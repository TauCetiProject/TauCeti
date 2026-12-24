/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.LaplaceTransform.ExponentialDensity
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Tauberian theorems for Laplace integrals at the origin

Let `f : ℝ → E` take values in a real normed space and be locally integrable on `[0, ∞)`, and let
`F(x) = ∫₀^∞ e^{-xt} f(t) dt`. An Abelian theorem deduces the behaviour of `F(x)` as `x → 0+` from
that of `f(t)` or `∫₀^t f` as `t → ∞`. This file proves two Tauberian theorems, which go back under
a bound on `f`:

* if `f` is bounded near infinity and the Abel means `x F(x)` tend to `A`, then the Cesàro means
  `T⁻¹ ∫₀^T f` tend to `A`;
* (Hardy and Littlewood) if `t ‖f(t)‖` is bounded near infinity and `F(x) → A`, then the improper
  integral `∫₀^∞ f` converges to `A`.

The bounds make the integrals `F(x)`, `x > 0`, absolutely convergent. Neither bound can be dropped:
`f(t) = t sin t` has `x F(x) → 0` but divergent Cesàro means, and `f(t) = cos t` has `F(x) → 0` but
a divergent improper integral.

The first theorem is the case `h = 1_{(0, 1]}` of a statement about all kernels `h ∈ L¹(0, ∞)`: for
bounded `f`, convergence of the Abel means to `A` gives `∫₀^∞ h(u) f(αu) du → (∫₀^∞ h) A` as
`α → ∞`. It holds for `h(u) = e^{-βu}`, and these functions span a dense subspace of `L¹(0, ∞)`.

## Main results

* `TauCeti.integrableOn_exp_neg_mul_smul_of_ae_norm_le`: the absolute convergence of `F(x)`.
* `TauCeti.tendsto_integral_smul_comp_mul_of_tendsto_smul_integral_exp_neg_mul_smul`: the statement
  for a general kernel.
* `TauCeti.tendsto_average_of_tendsto_smul_integral_exp_neg_mul_smul`: from Abel to Cesàro means
  for bounded functions.
* `TauCeti.integral_exp_neg_mul_smul_eq_smul_integral_primitive`: `F(x) = x ∫₀^∞ e^{-xt} Φ(t) dt`
  for the primitive `Φ(t) = ∫₀^t f`.
* `TauCeti.tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul`: the Hardy–Littlewood
  theorem.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Theorem 4.2.7 (p. 250) and Theorem 4.2.9 (p. 253), whose
  proofs are followed here.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {τ M x : ℝ} {A : E}

/-! ### Absolute convergence -/

/-- If `f` is locally integrable on `[0, ∞)` and bounded almost everywhere on `[τ, ∞)`, then its
Laplace integral converges absolutely at every real `x > 0`. -/
theorem integrableOn_exp_neg_mul_smul_of_ae_norm_le (hf : LocallyIntegrableOn f (Ici 0))
    (hM : ∀ᵐ t ∂volume.restrict (Ici τ), ‖f t‖ ≤ M) (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0) := by
  have hc : Continuous fun t ↦ Real.exp (-(x * t)) := by fun_prop
  have ha : 0 ≤ max τ 0 := le_max_right _ _
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).continuousOn_smul
      hc.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
  · refine Integrable.mono' ((exp_neg_integrableOn_Ioi (max τ 0) hx).const_mul M)
      (hc.aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.mono_set ((Ioi_subset_Ioi ha).trans Ioi_subset_Ici_self))) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      ((Ioi_subset_Ioi (le_max_left τ 0)).trans Ioi_subset_Ici_self) hM] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, neg_mul]
    gcongr

/-! ### From Abel to Cesàro means -/

/-- Dilation by `c > 0` preserves null sets of `(0, ∞)`. -/
private theorem quasiMeasurePreserving_mul_left_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (c * ·) (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi 0)) :=
  (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne').restrict
    fun _ hu ↦ mul_pos hc hu

/-- The integrals defining the dilation means of a bounded function converge absolutely. -/
private theorem integrable_smul_comp_mul (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M) {c : ℝ} (hc : 0 < c) {k : ℝ → ℝ}
    (hk : IntegrableOn k (Ioi 0)) : IntegrableOn (fun u ↦ k u • f (c * u)) (Ioi 0) :=
  hk.smul_bdd M (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left_Ioi hc))
    ((quasiMeasurePreserving_mul_left_Ioi hc).ae hM)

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

/-- For bounded `f`, the kernels in `L¹(0, ∞)` whose dilation means converge to their integral
times `A` form a closed set. -/
private theorem isClosed_setOf_tendsto_integral_smul_comp_mul
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M) (A : E) :
    IsClosed {k : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) |
      Tendsto (fun α : ℝ ↦ ∫ u in Ioi 0, k u • f (α * u)) atTop
        (𝓝 ((∫ u in Ioi 0, k u) • A))} := by
  -- `max α 1` in place of `α` makes the bound hold for every member of the family.
  have hpos (α : ℝ) : 0 < max α 1 := lt_max_of_lt_right one_pos
  let T : ℝ → Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) → E :=
    fun α k ↦ ∫ u in Ioi 0, k u • f (max α 1 * u)
  have hT : Equicontinuous T := by
    refine (LipschitzWith.uniformEquicontinuous T M.toNNReal fun α ↦
      LipschitzWith.of_dist_le_mul fun k l ↦ ?_).equicontinuous
    rw [dist_eq_norm, dist_eq_norm, L1.norm_eq_integral_norm,
      ← integral_sub (integrable_smul_comp_mul hf hM (hpos α) (L1.integrable_coeFn k))
        (integrable_smul_comp_mul hf hM (hpos α) (L1.integrable_coeFn l)),
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn (k - l)).norm.const_mul _) ?_
    filter_upwards [(quasiMeasurePreserving_mul_left_Ioi (hpos α)).ae hM, Lp.coeFn_sub k l]
      with u hu hkl
    rw [← sub_smul, norm_smul, hkl, Pi.sub_apply, mul_comm]
    gcongr
    exact hu.trans (Real.le_coe_toNNReal M)
  convert hT.isClosed_setOfPred_tendsto (l := atTop)
    (continuous_integral.smul (continuous_const (y := A))) using 3 with k
  refine tendsto_congr' ((eventually_ge_atTop 1).mono fun α hα ↦ ?_)
  simp only [T, max_eq_left hα]

/-- For bounded `f`, the dilation means of `f` converge for every kernel in the span of the
exponentials. -/
private theorem tendsto_integral_smul_comp_mul_of_mem_span
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A))
    {k : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ)))}
    (hk : k ∈ Submodule.span ℝ {g : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) | ∃ β : ℝ, 0 < β ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun u ↦ Real.exp (-β * u)}) :
    Tendsto (fun α : ℝ ↦ ∫ u in Ioi 0, k u • f (α * u)) atTop
      (𝓝 ((∫ u in Ioi 0, k u) • A)) := by
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨β, hβ, hk⟩ := hk
    have hval : ∫ u in Ioi 0, k u = β⁻¹ := by
      rw [integral_congr_ae hk, integral_exp_mul_Ioi (neg_lt_zero.2 hβ)]
      simp
    rw [hval]
    refine (tendsto_integral_exp_neg_mul_smul_comp_mul hA hβ).congr fun α ↦ ?_
    exact integral_congr_ae (hk.mono fun u hu ↦ by simp only [hu])
  | zero =>
    have h0 := Lp.coeFn_zero ℝ 1 (volume.restrict (Ioi (0 : ℝ)))
    have hT0 (α : ℝ) : ∫ u in Ioi 0,
        (0 : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ)))) u • f (α * u) = 0 :=
      integral_eq_zero_of_ae (h0.mono fun u hu ↦ by simp only [hu, Pi.zero_apply, zero_smul])
    simp only [hT0, integral_congr_ae h0, Pi.zero_apply, integral_zero, zero_smul,
      tendsto_const_nhds]
  | add k l _ _ hk hl =>
    simp only [integral_congr_ae (Lp.coeFn_add k l), Pi.add_apply,
      integral_add (L1.integrable_coeFn k) (L1.integrable_coeFn l), add_smul]
    refine (Tendsto.add hk hl).congr' ((eventually_gt_atTop 0).mono fun α hα ↦ ?_)
    rw [← integral_add (integrable_smul_comp_mul hf hM hα (L1.integrable_coeFn k))
      (integrable_smul_comp_mul hf hM hα (L1.integrable_coeFn l))]
    exact integral_congr_ae ((Lp.coeFn_add k l).mono fun u hu ↦ by
      simp only [hu, Pi.add_apply, add_smul])
  | smul c k _ hk =>
    simp only [integral_congr_ae (Lp.coeFn_smul c k), Pi.smul_apply, integral_smul, smul_assoc]
    refine (Tendsto.const_smul hk c).congr fun α ↦ ?_
    rw [← integral_smul]
    exact integral_congr_ae ((Lp.coeFn_smul c k).mono fun u hu ↦ by
      simp only [hu, Pi.smul_apply, smul_assoc])

/-- **Abel means determine all dilation means of a bounded function.** Let `f` be bounded almost
everywhere on `(0, ∞)`, and let `x ∫₀^∞ e^{-xt} f(t) dt → A` as `x → 0+`. Then
`∫₀^∞ h(u) f(αu) du → (∫₀^∞ h) A` as `α → ∞`, for every `h` integrable on `(0, ∞)`. -/
theorem tendsto_integral_smul_comp_mul_of_tendsto_smul_integral_exp_neg_mul_smul
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A))
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0)) :
    Tendsto (fun α : ℝ ↦ ∫ u in Ioi 0, h u • f (α * u)) atTop (𝓝 ((∫ u in Ioi 0, h u) • A)) := by
  have hall : Tendsto (fun α : ℝ ↦ ∫ u in Ioi 0, hh.toL1 h u • f (α * u)) atTop
      (𝓝 ((∫ u in Ioi 0, hh.toL1 h u) • A)) := by
    refine closure_minimal
      (fun k hk ↦ tendsto_integral_smul_comp_mul_of_mem_span hf hM hA (SetLike.mem_coe.1 hk))
      (isClosed_setOf_tendsto_integral_smul_comp_mul hf hM A) ?_
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_exp_neg_mul_eq_top]
    exact Submodule.mem_top
  rw [integral_congr_ae hh.coeFn_toL1] at hall
  exact hall.congr fun α ↦ integral_congr_ae (hh.coeFn_toL1.mono fun u hu ↦ by simp only [hu])

/-- The Laplace integral of `f` over a bounded interval is continuous from the right at the
origin. -/
private theorem tendsto_intervalIntegral_exp_neg_mul_smul {a : ℝ} (ha : 0 ≤ a)
    (hf : IntervalIntegrable f volume 0 a) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..a, Real.exp (-(x * t)) • f t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..a, f t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (.of_forall fun x ↦ ?_) ?_ hf.norm (.of_forall fun t _ ↦ ?_)
  · exact (by fun_prop : Continuous fun t ↦ Real.exp (-(x * t))).aestronglyMeasurable.smul
      hf.def'.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    refine .of_forall fun t ht ↦ ?_
    rw [uIoc_of_le ha] at ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hx ht.1).le))
  · have h : Continuous fun x : ℝ ↦ Real.exp (-(x * t)) • f t := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- From Abel to Cesàro means, for a function bounded on all of `(0, ∞)`: the kernel is the
indicator function of `(0, 1]`. -/
private theorem tendsto_average_of_ae_norm_le
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 A) := by
  have hone : ∫ u in Ioi (0 : ℝ), (Ioc 0 1).indicator (1 : ℝ → ℝ) u = 1 := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
    simp
  have hker := tendsto_integral_smul_comp_mul_of_tendsto_smul_integral_exp_neg_mul_smul hf hM hA
    (Integrable.of_integral_ne_zero (hone.trans_ne one_ne_zero))
  rw [hone, one_smul] at hker
  refine hker.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hind (u : ℝ) : (Ioc 0 1).indicator (1 : ℝ → ℝ) u • f (T * u) =
      (Ioc 0 1).indicator (fun u ↦ f (T * u)) u := by
    by_cases hu : u ∈ Ioc (0 : ℝ) 1 <;> simp [hu]
  simp_rw [hind]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_left _ hT.ne',
    mul_zero, mul_one]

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
    have h := hA.sub (hid.smul (tendsto_intervalIntegral_exp_neg_mul_smul ha hfa))
    rw [zero_smul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hi := integrableOn_exp_neg_mul_smul_of_ae_norm_le hf hM hx
    have hind (t : ℝ) : Real.exp (-(x * t)) • (Ioi a).indicator f t =
        (Ioi a).indicator (fun t ↦ Real.exp (-(x * t)) • f t) t := by
      by_cases ht : t ∈ Ioi a <;> simp [ht]
    simp_rw [hind]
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
  have hset : Ioc 0 T ∩ Ioi a = Ioc a T := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ha.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [intervalIntegral.integral_of_le (ha.trans haT), setIntegral_indicator measurableSet_Ioi, hset,
    ← intervalIntegral.integral_of_le haT, ← smul_add, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hfa hfT]

/-! ### The Hardy–Littlewood theorem -/

/-- If `e^{-xt} f(t)` is integrable on `(0, ∞)` for a real `x > 0`, then the primitive
`Φ(t) = ∫₀^t f` satisfies `∫₀^∞ e^{-xt} f(t) dt = x ∫₀^∞ e^{-xt} Φ(t) dt`. -/
theorem integral_exp_neg_mul_smul_eq_smul_integral_primitive (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0)) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) • f t =
      x • ∫ t in Ioi 0, Real.exp (-(x * t)) • ∫ u in (0 : ℝ)..t, f u := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hg : IntegrableOn (fun t ↦ Real.exp (-(x * t))) (Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hx
  have hconv := integral_posConvolution hf hg (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hval : ∫ t in Ioi 0, Real.exp (-(x * t)) = x⁻¹ := by
    simpa only [neg_mul, neg_div_neg_eq, mul_zero, Real.exp_zero, one_div] using
      integral_exp_mul_Ioi (neg_lt_zero.2 hx) 0
  have hint (t : ℝ) : ∫ u in (0 : ℝ)..t, (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (Real.exp (-(x * u)) • f u) (Real.exp (-(x * (t - u)))) =
      Real.exp (-(x * t)) • ∫ u in (0 : ℝ)..t, f u := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hint] at hconv
  rw [hconv, hval, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_smul,
    mul_inv_cancel₀ hx.ne', one_smul]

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
      integral_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hT))]
    simp only [mul_zero, Real.exp_zero]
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

end TauCeti
