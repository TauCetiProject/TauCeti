/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# `L¹` continuity of kernel potentials

An integrable kernel translated by a measurable family of shifts can be integrated against
integrable weights. Almost everywhere convergence of the shifts and `L¹` convergence of the
weights imply `L¹` convergence of these potentials. For a kernel `p t x` in time and space the
integrability over the times in a set `s` follows from that of the masses `∫ ‖p t x‖ dx` over `s`
(`MeasureTheory.integrable_prod_indicator_comp_sub_mul`). A quantitative estimate
separates the weight error from the kernel translation error. The convergence results hold along
any filter with a countable basis; the quantitative estimates need no topology on the shift group.

A kernel `G x y` on a bounded set `s` that is dominated by a translation kernel, `|G x y| ≤
|K (x - y)| + C` with `K` only locally integrable, has row integrals `∫_s |G(x, y)| dx` bounded
uniformly in `y ∈ s` (`MeasureTheory.setLIntegral_enorm_le_of_abs_le`), so it
still integrates against integrable weights: `(x, y) ↦ G x y * g y` is integrable on `s × s`
(`MeasureTheory.LocallyIntegrable.integrable_uncurry_mul_of_abs_le`), and the integral operator
`g ↦ ∫_s G(·, y) g(y) dy` is bounded on `L¹(s)`
(`MeasureTheory.LocallyIntegrable.exists_eLpNorm_setIntegral_mul_le_of_abs_le`). Green kernels
of bounded domains are dominated in this way by the fundamental solution, which is locally
integrable but not integrable. If such a kernel is also continuous in its second variable off the
diagonal, its potentials `y ↦ ∫_s G x y g(x) dx` of bounded weights `g` are continuous
(`MeasureTheory.LocallyIntegrable.continuousOn_setIntegral_mul_of_abs_le`): they are uniform
limits of the potentials of the kernels clamped to `[-N, N]`. This is how a Green potential of a
bounded density is continuous up to the boundary.

For a symmetric kernel `G`, Fubini's theorem moves `G` from a bounded weight `ψ` supported in `s`
onto `f`:
`∫_s f(x) ∫ G(x, y) ψ(y) dy dx = ∫_s ψ(y) ∫_s G(y, x) f(x) dx dy`
(`MeasureTheory.Integrable.setIntegral_mul_integral_mul_comm`).

A kernel `k` continuous off the origin, against an integrable weight and a measure carried by a
compact set `K`, gives an integrable integrand `y ↦ k (x - y) g(y)` at every point `x` off `K`
(`MeasureTheory.Integrable.integrable_comp_sub_mul_of_continuousAt`).

A kernel nonnegative off the diagonal has nonnegative integrals against a measure `ν` finite on
`s` at almost every point of `s`, for a measure without point masses: the exceptions are the
countably many atoms of `ν` (`MeasureTheory.ae_setIntegral_nonneg_of_nonneg_of_ne`).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory
namespace Integrable

variable {G : Type*} [AddGroup G] [MeasurableSpace G] {ν : Measure G} [ν.IsAddRightInvariant]

section Measurable
variable [MeasurableAdd G]

section Translation
variable {K : Type*}

/-- The `L¹` distance between two translates is at most twice the kernel's `L¹` norm. -/
theorem integral_norm_kernel_translation_sub_le [NormedAddCommGroup K] {k : G → K}
    (hk : Integrable k ν) (a b : G) :
    (∫ z : G, ‖k (z - a) - k (z - b)‖ ∂ν) ≤ 2 * ∫ z : G, ‖k z‖ ∂ν := by
  have hi (c : G) : Integrable (fun z ↦ k (z - c)) ν := hk.comp_sub_right c
  calc
    (∫ z : G, ‖k (z - a) - k (z - b)‖ ∂ν) ≤ ∫ z : G, ‖k (z - a)‖ + ‖k (z - b)‖ ∂ν :=
      integral_mono ((hi a).sub (hi b)).norm ((hi a).norm.add (hi b).norm)
        (fun z ↦ norm_sub_le _ _)
    _ = 2 * ∫ z : G, ‖k z‖ ∂ν := by
      rw [integral_add (hi a).norm (hi b).norm]
      rw [integral_sub_right_eq_self (fun z : G ↦ ‖k z‖),
        integral_sub_right_eq_self (fun z : G ↦ ‖k z‖)]
      ring

private theorem norm_weighted_kernel_translation_sub_le [NormedAddCommGroup K] {V : Type*}
    [SeminormedAddGroup V] {k : G → K} (hk : Integrable k ν) (a b : G) (v : V) :
    ‖(∫ z : G, ‖k (z - a) - k (z - b)‖ ∂ν) * ‖v‖‖ ≤
      (2 * ∫ z : G, ‖k z‖ ∂ν) * ‖v‖ := by
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hk.integral_norm_kernel_translation_sub_le a b)
    (norm_nonneg _)

/-- For fixed shifts and weights, split the product difference into a weight error and a
translation error, retaining the exact `L¹` constants. -/
theorem integral_norm_translated_kernel_mul_sub_le [NormedRing K] {k : G → K}
    (hk : Integrable k ν) (a b : G) (u v : K) :
    (∫ z : G, ‖k (z - a) * u - k (z - b) * v‖ ∂ν) ≤
      (∫ z : G, ‖k z‖ ∂ν) * ‖u - v‖ +
        (∫ z : G, ‖k (z - a) - k (z - b)‖ ∂ν) * ‖v‖ := by
  have hi (c : G) : Integrable (fun z ↦ k (z - c)) ν := hk.comp_sub_right c
  have hu : Integrable (fun z ↦ ‖k (z - a)‖ * ‖u - v‖) ν :=
    (hi a).norm.mul_const ‖u - v‖
  have hv : Integrable (fun z ↦ ‖k (z - a) - k (z - b)‖ * ‖v‖) ν := by
    simpa only [Pi.sub_apply] using ((hi a).sub (hi b)).norm.mul_const ‖v‖
  calc
    _ ≤ ∫ z : G, ‖k (z - a)‖ * ‖u - v‖ + ‖k (z - a) - k (z - b)‖ * ‖v‖ ∂ν := by
      apply integral_mono (((hi a).mul_const u).sub ((hi b).mul_const v)).norm (hu.add hv)
      intro z
      have he : k (z - a) * u - k (z - b) * v =
          k (z - a) * (u - v) + (k (z - a) - k (z - b)) * v := by
        rw [mul_sub, sub_mul]
        abel
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by
      rw [integral_add hu hv]
      simp_rw [integral_mul_const]
      rw [integral_sub_right_eq_self (fun z : G ↦ ‖k z‖)]

end Translation

section Product
omit [MeasurableAdd G]
variable [MeasurableSub₂ G] [SFinite ν]
variable {K : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An integrable kernel with integrable weights and a.e.-measurable shifts gives a jointly
integrable function `(t, z) ↦ k (z - c t) * v t` for the product measure. -/
theorem integrable_prod_comp_sub_mul [NormedRing K] {k : G → K}
    (hk : Integrable k ν)
    {c : α → G} {v : α → K} (hc : AEMeasurable c μ)
    (hv : Integrable v μ) :
    Integrable (fun p : α × G ↦ k (p.2 - c p.1) * v p.1) (μ.prod ν) := by
  have := TauCeti.measurableAdd_of_measurableSub (G := G)
  have hm : AEStronglyMeasurable (fun p : α × G ↦ k (p.2 - c p.1) * v p.1)
      (μ.prod ν) :=
    (hk.aestronglyMeasurable.comp_prod_sub hc).mul hv.aestronglyMeasurable.comp_fst
  have hi (t : α) : Integrable (fun z ↦ k (z - c t)) ν := hk.comp_sub_right (c t)
  apply (integrable_prod_iff hm).2
  constructor
  · exact Filter.Eventually.of_forall fun t ↦ (hi t).mul_const (v t)
  · apply (hv.norm.const_mul (∫ z : G, ‖k z‖ ∂ν)).mono' hm.norm.integral_prod_right'
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc
      _ ≤ ∫ z : G, ‖k (z - c t)‖ * ‖v t‖ ∂ν :=
        integral_mono ((hi t).mul_const (v t)).norm ((hi t).norm.mul_const ‖v t‖)
          (fun z ↦ norm_mul_le _ _)
      _ = (∫ z : G, ‖k z‖ ∂ν) * ‖v t‖ := by
        rw [integral_mul_const, integral_sub_right_eq_self (fun z : G ↦ ‖k z‖)]

/-- An integrable kernel with integrable weights and measurable shifts has an integrable
weighted potential after integrating over the shifts. -/
theorem integral_comp_sub_mul [NormedRing K] [NormedSpace ℝ K] [SFinite μ] {k : G → K}
    (hk : Integrable k ν)
    {c : α → G} {v : α → K} (hc : AEMeasurable c μ) (hv : Integrable v μ) :
    Integrable (fun z ↦ ∫ t, k (z - c t) * v t ∂μ) ν :=
  (hk.integrable_prod_comp_sub_mul hc hv).integral_prod_right

/-- A kernel `p t x` in time and space, cut off to the times in `s`, is an integrable convolution
kernel when its masses `∫ ‖p t x‖ dx` are integrable over `s`: for integrable weights and
a.e.-measurable shifts in space and time, its weighted translates are jointly integrable. -/
theorem _root_.MeasureTheory.integrable_prod_indicator_comp_sub_mul {H : Type*} [AddGroup H]
    [MeasurableSpace H] [MeasurableSub₂ H] {τ : Measure H} [SFinite τ] [τ.IsAddRightInvariant]
    [NormedRing K] {p : H → G → K} {s : Set H} (hs : MeasurableSet s)
    (hp : AEStronglyMeasurable (Function.uncurry p) ((τ.restrict s).prod ν))
    (hC : ∫⁻ t in s, ∫⁻ x, ‖p t x‖ₑ ∂ν ∂τ ≠ ∞)
    {c : α → G × H} {v : α → K} (hc : AEMeasurable c μ) (hv : Integrable v μ) :
    Integrable (fun q : α × (G × H) ↦
      (univ ×ˢ s).indicator (fun z : G × H ↦ p z.2 z.1) (q.2 - c q.1) * v q.1)
      (μ.prod (ν.prod τ)) := by
  have hk : Integrable ((univ ×ˢ s).indicator fun z : G × H ↦ p z.2 z.1) (ν.prod τ) := by
    rw [integrable_indicator_iff (MeasurableSet.univ.prod hs), IntegrableOn,
      ← Measure.prod_restrict_eq_univ_prod_of_measurableSet _ _ hs]
    refine Integrable.swap (f := Function.uncurry p) ⟨hp, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hp.eNorm]
    exact hC.lt_top
  have := TauCeti.measurableAdd_of_measurableSub (G := G)
  have := TauCeti.measurableAdd_of_measurableSub (G := H)
  have : MeasurableSub₂ (G × H) :=
    ⟨(measurable_fst.fst.sub measurable_snd.fst).prodMk
      (measurable_fst.snd.sub measurable_snd.snd)⟩
  exact hk.integrable_prod_comp_sub_mul hc hv

/-- The translation error weighted by an integrable function is integrable. -/
theorem integrable_integral_norm_comp_sub_sub_mul_norm [NormedAddCommGroup K] {V : Type*}
    [NormedAddCommGroup V] {k : G → K} (hk : Integrable k ν)
    {a b : α → G} {v : α → V} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hv : Integrable v μ) :
    Integrable (fun t ↦ (∫ z : G, ‖k (z - a t) - k (z - b t)‖ ∂ν) * ‖v t‖) μ := by
  have := TauCeti.measurableAdd_of_measurableSub (G := G)
  have hm : AEStronglyMeasurable
      (fun t ↦ (∫ z : G, ‖k (z - a t) - k (z - b t)‖ ∂ν) * ‖v t‖) μ := by
    have hprod : AEStronglyMeasurable
        (fun p : α × G ↦ ‖k (p.2 - a p.1) - k (p.2 - b p.1)‖) (μ.prod ν) :=
      ((hk.aestronglyMeasurable.comp_prod_sub ha).sub
        (hk.aestronglyMeasurable.comp_prod_sub hb)).norm
    exact hprod.integral_prod_right'.mul hv.aestronglyMeasurable.norm
  apply (hv.norm.const_mul (2 * ∫ z : G, ‖k z‖ ∂ν)).mono' hm
  filter_upwards with t
  exact norm_weighted_kernel_translation_sub_le hk (a t) (b t) (v t)

/-- A kernel potential difference is bounded by the weight discrepancy and a translation error. -/
theorem integral_norm_kernel_potential_sub_le [NormedRing K] [NormedSpace ℝ K]
    [SFinite μ] {k : G → K}
    (hk : Integrable k ν)
    {a b : α → G} {u v : α → K} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ z : G, ‖(∫ t, k (z - a t) * u t ∂μ) - (∫ t, k (z - b t) * v t ∂μ)‖ ∂ν) ≤
      (∫ z : G, ‖k z‖ ∂ν) * (∫ t, ‖u t - v t‖ ∂μ) +
      ∫ t, (∫ z : G, ‖k (z - a t) - k (z - b t)‖ ∂ν) * ‖v t‖ ∂μ := by
  have := TauCeti.measurableAdd_of_measurableSub (G := G)
  have hA := integrable_prod_comp_sub_mul hk ha hu
  have hB := integrable_prod_comp_sub_mul hk hb hv
  have hD := hA.sub hB
  have hweighted := integrable_integral_norm_comp_sub_sub_mul_norm hk ha hb hv
  have hweight : Integrable (fun t ↦ (∫ z : G, ‖k z‖ ∂ν) * ‖u t - v t‖) μ := by
    simpa only [Pi.sub_apply] using (hu.sub hv).norm.const_mul (∫ z : G, ‖k z‖ ∂ν)
  calc
    -- Minkowski moves the norm inside the parameter integral.
    _ ≤ ∫ z : G, ∫ t, ‖k (z - a t) * u t - k (z - b t) * v t‖ ∂μ ∂ν := by
      apply integral_mono_ae
      · exact (hA.swap.integral_prod_left.sub hB.swap.integral_prod_left).norm
      · exact hD.integral_norm_prod_right
      · filter_upwards [hA.prod_left_ae, hB.prod_left_ae] with z hzA hzB
        rw [← integral_sub hzA hzB]
        exact norm_integral_le_integral_norm _
    -- Fubini makes the fixed-shift estimate available pointwise in the parameter.
    _ = ∫ t, (∫ z : G, ‖k (z - a t) * u t - k (z - b t) * v t‖ ∂ν) ∂μ :=
      integral_integral_swap hD.swap.norm
    -- Separate the weight discrepancy from the kernel translation error.
    _ ≤ ∫ t, (∫ z : G, ‖k z‖ ∂ν) * ‖u t - v t‖ +
        (∫ z : G, ‖k (z - a t) - k (z - b t)‖ ∂ν) * ‖v t‖ ∂μ :=
      integral_mono hD.integral_norm_prod_left (hweight.add hweighted)
        (fun t ↦ integral_norm_translated_kernel_mul_sub_le hk (a t) (b t) (u t) (v t))
    _ = _ := by rw [integral_add hweight hweighted, integral_const_mul]

end Product

end Measurable

section Convergence
variable [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] [MeasurableSub₂ G]
  [SFinite ν] [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
variable {K : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- Almost everywhere convergence of shifts gives weighted `L¹` translation convergence. -/
theorem tendsto_integral_weighted_kernel_translation_sub [NormedAddCommGroup K] {V : Type*}
    [NormedAddCommGroup V] {k : G → K} (hk : Integrable k ν)
    {cn : ι → α → G} {c : α → G} {v : α → V} (hcn : ∀ n, AEMeasurable (cn n) μ)
    (hc : AEMeasurable c μ) (hv : Integrable v μ)
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ cn n t) l (𝓝 (c t))) :
    Tendsto (fun n ↦ ∫ t, (∫ z : G, ‖k (z - cn n t) - k (z - c t)‖ ∂ν) * ‖v t‖ ∂μ)
      l (𝓝 0) := by
  have hm (n : ι) :=
    (integrable_integral_norm_comp_sub_sub_mul_norm hk (hcn n) hc hv).aestronglyMeasurable
  have hpointwise : ∀ᵐ t ∂μ, Tendsto
      (fun n ↦ (∫ z : G, ‖k (z - cn n t) - k (z - c t)‖ ∂ν) * ‖v t‖)
      l (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with t ht
    simpa using (hk.tendsto_integral_norm_translate_sub ht).mul_const ‖v t‖
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ (2 * ∫ z : G, ‖k z‖ ∂ν) * ‖v t‖) (Eventually.of_forall hm)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦
      norm_weighted_kernel_translation_sub_le hk (cn n t) (c t) (v t))
    (hv.norm.const_mul _) hpointwise
  simpa using h

/-- Almost everywhere convergence of shifts and `L¹` convergence of weights give `L¹`
convergence of the corresponding kernel potentials. -/
theorem tendsto_integral_norm_kernel_potential_sub [NormedRing K] [NormedSpace ℝ K]
    [SFinite μ] {k : G → K}
    (hk : Integrable k ν)
    {cn : ι → α → G} {vn : ι → α → K} {c : α → G} {v : α → K}
    (hcn : ∀ n, AEMeasurable (cn n) μ) (hc : AEMeasurable c μ)
    (hvn : ∀ n, Integrable (vn n) μ) (hv : Integrable v μ)
    (hclim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ cn n t) l (𝓝 (c t)))
    (hvlim : Tendsto (fun n ↦ ∫ t, ‖vn n t - v t‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z : G,
      ‖(∫ t, k (z - cn n t) * vn n t ∂μ) - (∫ t, k (z - c t) * v t ∂μ)‖ ∂ν)
      l (𝓝 0) := by
  have hbound := (hvlim.const_mul (∫ z : G, ‖k z‖ ∂ν)).add
    (tendsto_integral_weighted_kernel_translation_sub hk hcn hc hv hclim)
  apply squeeze_zero (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    (fun n ↦ integral_norm_kernel_potential_sub_le hk (hcn n) hc (hvn n) hv)
  simpa using hbound

end Convergence

end Integrable

/-! ### Kernels dominated by a locally integrable translation kernel -/

section DominatedKernel

open Metric

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {μ : Measure E} [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ]

omit [ProperSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The row integrals over a set `s ⊆ closedBall 0 R` of a kernel dominated by `|K (x - y)| + C`
off the diagonal are bounded, uniformly in `y ∈ s`, by
`∫⁻ w in closedBall 0 (2 * R), ‖K w‖ₑ ∂μ + ‖C‖ₑ * μ s`. This bound is finite when `K` is locally
integrable, `μ` is finite on compact sets and `μ s < ∞`. -/
theorem setLIntegral_enorm_le_of_abs_le {K : E → ℝ} {s : Set E} (hs : MeasurableSet s)
    {R C : ℝ} (hsR : s ⊆ closedBall 0 R) {G : E → E → ℝ}
    (hG : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → |G x y| ≤ |K (x - y)| + C) {y : E} (hy : y ∈ s) :
    ∫⁻ x in s, ‖G x y‖ₑ ∂μ ≤ (∫⁻ w in closedBall 0 (2 * R), ‖K w‖ₑ ∂μ) + ‖C‖ₑ * μ s := by
  have hsing : ∀ᵐ x ∂μ, x ≠ y := ae_iff.2 (by simp)
  calc ∫⁻ x in s, ‖G x y‖ₑ ∂μ
      ≤ ∫⁻ x in s, ((closedBall 0 (2 * R)).indicator (fun w ↦ ‖K w‖ₑ) (x - y) + ‖C‖ₑ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hsing] with x hx hxy
        have hxR := mem_closedBall_zero_iff.1 (hsR hx)
        have hyR := mem_closedBall_zero_iff.1 (hsR hy)
        have hxy' : x - y ∈ closedBall (0 : E) (2 * R) :=
          mem_closedBall_zero_iff.2 ((norm_sub_le x y).trans (by linarith))
        rw [Set.indicator_of_mem hxy', ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Real.norm_eq_abs]
        linarith [hG x hx y hy hxy, le_abs_self C]
      _ = (∫⁻ x in s, (closedBall 0 (2 * R)).indicator (fun w ↦ ‖K w‖ₑ) (x - y) ∂μ) +
          ‖C‖ₑ * μ s := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ _ := by
        refine add_le_add_left ?_ _
        calc _ ≤ ∫⁻ x, (closedBall 0 (2 * R)).indicator (fun w ↦ ‖K w‖ₑ) (x - y) ∂μ :=
              setLIntegral_le_lintegral _ _
          _ = _ := by
            rw [lintegral_sub_right_eq_self _ y, lintegral_indicator measurableSet_closedBall]

namespace LocallyIntegrable

/-- **Integral operators with a locally integrable singularity on a bounded set.** Let `s` be a
bounded measurable set and let the kernel `G` satisfy `|G x y| ≤ |K (x - y)| + C` at distinct
points `x, y` of `s`, where `K` is locally integrable. Then `(x, y) ↦ G x y * g y` is integrable
on `s × s` for every `g` integrable on `s`. -/
theorem integrable_uncurry_mul_of_abs_le {K : E → ℝ} (hK : LocallyIntegrable K μ) {s : Set E}
    (hs : MeasurableSet s) (hsb : Bornology.IsBounded s) {C : ℝ} {G : E → E → ℝ}
    (hGm : AEStronglyMeasurable (Function.uncurry G) ((μ.restrict s).prod (μ.restrict s)))
    (hG : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → |G x y| ≤ |K (x - y)| + C) {g : E → ℝ}
    (hg : IntegrableOn g s μ) :
    Integrable (Function.uncurry fun x y ↦ G x y * g y) ((μ.restrict s).prod (μ.restrict s)) := by
  obtain ⟨R, hR⟩ := hsb.subset_closedBall 0
  set M := (∫⁻ w in closedBall 0 (2 * R), ‖K w‖ₑ ∂μ) + ‖C‖ₑ * μ s
  have hM : M < ⊤ :=
    ENNReal.add_lt_top.2 ⟨(hK.integrableOn_isCompact (isCompact_closedBall _ _)).2,
      ENNReal.mul_lt_top eNorm_lt_top hsb.measure_lt_top⟩
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ G x y * g y)
      ((μ.restrict s).prod (μ.restrict s)) :=
    hGm.mul hg.aestronglyMeasurable.comp_snd
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
  calc ∫⁻ y in s, ∫⁻ x in s, ‖G x y * g y‖ₑ ∂μ ∂μ
      = ∫⁻ y in s, (∫⁻ x in s, ‖G x y‖ₑ ∂μ) * ‖g y‖ₑ ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        simp_rw [eNorm_mul]
        exact lintegral_mul_const' _ _ eNorm_ne_top
    _ ≤ ∫⁻ y in s, M * ‖g y‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hs] with y hy
        gcongr
        exact setLIntegral_enorm_le_of_abs_le hs hR hG hy
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ hM.ne]
        exact ENNReal.mul_lt_top hM hg.2

/-- **Integral operators with a locally integrable singularity are bounded on `L¹`.** Let `s` be a
bounded measurable set and let the kernel `G` satisfy `|G x y| ≤ |K (x - y)| + C` at distinct
points `x, y` of `s`, where `K` is locally integrable. Then there is a finite `M` with
`‖x ↦ ∫_s G x y g y dy‖_{L¹(s)} ≤ M ‖g‖_{L¹(s)}` for every `g` that is a.e.-strongly measurable on
`s`. -/
theorem exists_eLpNorm_setIntegral_mul_le_of_abs_le {K : E → ℝ} (hK : LocallyIntegrable K μ)
    {s : Set E} (hs : MeasurableSet s) (hsb : Bornology.IsBounded s) {C : ℝ} {G : E → E → ℝ}
    (hGm : AEStronglyMeasurable (Function.uncurry G) ((μ.restrict s).prod (μ.restrict s)))
    (hG : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → |G x y| ≤ |K (x - y)| + C) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ g : E → ℝ, AEStronglyMeasurable g (μ.restrict s) →
      eLpNorm (fun x ↦ ∫ y in s, G x y * g y ∂μ) 1 (μ.restrict s) ≤
        M * eLpNorm g 1 (μ.restrict s) := by
  obtain ⟨R, hR⟩ := hsb.subset_closedBall 0
  set B := (∫⁻ w in closedBall 0 (2 * R), ‖K w‖ₑ ∂μ) + ‖C‖ₑ * μ s
  refine ⟨B, (ENNReal.add_lt_top.2 ⟨(hK.integrableOn_isCompact (isCompact_closedBall _ _)).2,
      ENNReal.mul_lt_top eNorm_lt_top hsb.measure_lt_top⟩).ne, fun g hg ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hsb.measure_lt_top.ne
  have hint : AEStronglyMeasurable (fun x ↦ ∫ y in s, G x y * g y ∂μ) (μ.restrict s) :=
    (hGm.mul hg.comp_snd).integral_prod_right'
  have hB : ∀ᵐ y ∂μ.restrict s, ∫⁻ x in s, ‖G x y‖ₑ ∂μ ≤ B := by
    filter_upwards [ae_restrict_mem hs] with y hy
    exact setLIntegral_enorm_le_of_abs_le hs hR hG hy
  calc eLpNorm (fun x ↦ ∫ y in s, G x y * g y ∂μ) 1 (μ.restrict s)
      ≤ eLpNorm (fun x ↦ ∫⁻ y in s, ‖G x y‖ₑ * ‖g y‖ₑ ∂μ) 1 (μ.restrict s) :=
        eLpNorm_mono_eNorm hint fun x ↦ by
          rw [eNorm_eq_self]
          simpa only [eNorm_mul] using eNorm_integral_le_lintegral_eNorm (fun y ↦ G x y * g y)
    _ ≤ ⊤ ^ (1 - (1 : ENNReal).toReal⁻¹) * B ^ (1 : ENNReal).toReal⁻¹ *
          eLpNorm (fun y ↦ ‖g y‖ₑ) 1 (μ.restrict s) :=
        TauCeti.eLpNorm_lintegral_mul_le (k := fun x y ↦ ‖G x y‖ₑ) hGm.eNorm
          hg.aemeasurable.eNorm le_rfl (ae_of_all _ fun _ ↦ le_top) hB
    _ = B * eLpNorm g 1 (μ.restrict s) := by
        simp [eLpNorm_eNorm _ hg]

/-! ### Continuity of potentials of bounded weights -/

omit [NormedAddCommGroup E] [BorelSpace E] [ProperSpace E] [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ] in
/-- The clamped kernel `max (min (G x y) N) (-N)` against a weight bounded by `B` on `s` is
a.e.-strongly measurable on `s` and bounded there by `N * B`. -/
private theorem aestronglyMeasurable_max_min_mul_and_norm_le {s : Set E} (hs : MeasurableSet s)
    {B : ℝ} {G : E → E → ℝ} {y : E} (hGm : AEStronglyMeasurable (fun x ↦ G x y) (μ.restrict s))
    {g : E → ℝ} (hgm : AEStronglyMeasurable g (μ.restrict s)) (hgB : ∀ x ∈ s, ‖g x‖ ≤ B)
    (N : ℕ) :
    AEStronglyMeasurable (fun x ↦ max (min (G x y) N) (-N) * g x) (μ.restrict s) ∧
      ∀ᵐ x ∂μ.restrict s, ‖max (min (G x y) N) (-N) * g x‖ ≤ N * B := by
  refine ⟨((hGm.inf aestronglyMeasurable_const).sup aestronglyMeasurable_const).mul hgm, ?_⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩)
    (hgB x hx) (norm_nonneg _) hN

omit [BorelSpace E] [ProperSpace E] [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] in
/-- The clamped kernels `max (min (G x y) N) (-N)` against a bounded weight give potentials that are
continuous on `t`: the clamped kernel is bounded by `N`, and continuous in `y` away from `y = x`. -/
private theorem continuousOn_setIntegral_max_min_mul {s t : Set E} (hs : MeasurableSet s)
    [IsFiniteMeasure (μ.restrict s)] {B : ℝ} {G : E → E → ℝ}
    (hGm : ∀ y ∈ t, AEStronglyMeasurable (fun x ↦ G x y) (μ.restrict s))
    (hGc : ∀ x ∈ s, ∀ y ∈ t, x ≠ y → ContinuousWithinAt (G x) t y) {g : E → ℝ}
    (hgm : AEStronglyMeasurable g (μ.restrict s)) (hgB : ∀ x ∈ s, ‖g x‖ ≤ B) (N : ℕ) :
    ContinuousOn (fun y ↦ ∫ x in s, max (min (G x y) N) (-N) * g x ∂μ) t := by
  intro y hy
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ N * B)
    (eventually_mem_nhdsWithin.mono fun y' hy' ↦
      (aestronglyMeasurable_max_min_mul_and_norm_le hs (hGm y' hy') hgm hgB N).1)
    (eventually_mem_nhdsWithin.mono fun y' hy' ↦
      (aestronglyMeasurable_max_min_mul_and_norm_le hs (hGm y' hy') hgm hgB N).2)
    (integrable_const _) ?_
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ae_iff.2 (by simp) : ∀ᵐ x ∂μ, x ≠ y)]
    with x hx hxy
  exact (((hGc x hx y hy hxy).min continuousWithinAt_const).max
    continuousWithinAt_const).mul continuousWithinAt_const

omit [ProperSpace E] [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ] in
/-- Clamping the kernel to `[-N, N]` changes its potential against a weight bounded by `B` by at
most `B ∫ max (F - N) 0`, when `|G x y| ≤ F (x - y)` almost everywhere on `s`. -/
private theorem dist_setIntegral_mul_setIntegral_max_min_mul_le {s : Set E}
    (hs : MeasurableSet s) [IsFiniteMeasure (μ.restrict s)] {B : ℝ} (hB : 0 ≤ B)
    {G : E → E → ℝ} {F : E → ℝ} (hF : Integrable F μ) {N : ℕ}
    (hψ : Integrable (fun z ↦ max (F z - N) 0) μ) {y : E}
    (hGm : AEStronglyMeasurable (fun x ↦ G x y) (μ.restrict s))
    (hGF : ∀ᵐ x ∂μ.restrict s, |G x y| ≤ F (x - y)) {g : E → ℝ}
    (hgm : AEStronglyMeasurable g (μ.restrict s)) (hgB : ∀ x ∈ s, ‖g x‖ ≤ B) :
    dist (∫ x in s, G x y * g x ∂μ) (∫ x in s, max (min (G x y) N) (-N) * g x ∂μ) ≤
      B * ∫ z, max (F z - N) 0 ∂μ := by
  -- Clamping a real number `a` to `[-N, N]` moves it by at most `max (|a| - N) 0`.
  have hclamp (a : ℝ) : |a - max (min a N) (-N)| ≤ max (|a| - N) 0 := by
    have h₁ := le_max_left (|a| - N) 0
    have h₂ := le_max_right (|a| - N) 0
    have h₃ := le_abs_self a
    have h₄ := neg_abs_le a
    rw [abs_le]
    rcases min_cases a N with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
      rcases max_cases a (-N) with ⟨hM, _⟩ | ⟨hM, _⟩ <;>
      rcases max_cases (N : ℝ) (-N) with ⟨hM', _⟩ | ⟨hM', _⟩ <;>
      simp only [hM, hM'] <;> constructor <;> linarith
  have hGi : Integrable (fun x ↦ G x y * g x) (μ.restrict s) := by
    refine ((hF.comp_sub_right y).mul_const B).integrableOn.mono' (hGm.mul hgm) ?_
    filter_upwards [hGF, ae_restrict_mem hs] with x h hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul h (hgB x hx) (norm_nonneg _) ((abs_nonneg _).trans h)
  have hTi : Integrable (fun x ↦ max (min (G x y) N) (-N) * g x) (μ.restrict s) :=
    (integrable_const ((N : ℝ) * B)).mono'
      (aestronglyMeasurable_max_min_mul_and_norm_le hs hGm hgm hgB N).1
      (aestronglyMeasurable_max_min_mul_and_norm_le hs hGm hgm hgB N).2
  rw [dist_eq_norm, ← integral_sub hGi hTi]
  calc _ ≤ ∫ x in s, B * max (F (x - y) - N) 0 ∂μ := by
        refine norm_integral_le_of_norm_le ((hψ.comp_sub_right y).const_mul B).integrableOn ?_
        filter_upwards [hGF, ae_restrict_mem hs] with x h hx
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul (hgB x hx) ((hclamp _).trans (max_le_max (by linarith) le_rfl))
          (abs_nonneg _) hB
    _ ≤ ∫ x, B * max (F (x - y) - N) 0 ∂μ :=
        setIntegral_le_integral ((hψ.comp_sub_right y).const_mul B)
          (Eventually.of_forall fun x ↦ mul_nonneg hB (le_max_right _ _))
    _ = B * ∫ z, max (F z - N) 0 ∂μ := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ max (F z - N) 0) y]

/-- **Potentials of a dominated kernel against bounded weights are continuous.** Let `s` be a
bounded measurable set and `t` a bounded set. Let the kernel `G` satisfy
`|G x y| ≤ |K (x - y)| + C` at points `x ∈ s`, `y ∈ t` with `x ≠ y`, where `K` is locally
integrable, and let `G x` be continuous on `t` at every `y ≠ x`. Then for every bounded measurable
weight `g` on `s` the potential `y ↦ ∫_s G x y g(x) dx` is continuous on `t`.

The kernel need not be bounded, so the potential is the uniform limit on `t` of the potentials of
the clamped kernels `max (min G N) (-N)`, which are continuous by dominated convergence. -/
theorem continuousOn_setIntegral_mul_of_abs_le {K : E → ℝ} (hK : LocallyIntegrable K μ)
    {s t : Set E} (hs : MeasurableSet s) (hsb : Bornology.IsBounded s)
    (htb : Bornology.IsBounded t) {C B : ℝ} {G : E → E → ℝ}
    (hGm : ∀ y ∈ t, AEStronglyMeasurable (fun x ↦ G x y) (μ.restrict s))
    (hG : ∀ x ∈ s, ∀ y ∈ t, x ≠ y → |G x y| ≤ |K (x - y)| + C)
    (hGc : ∀ x ∈ s, ∀ y ∈ t, x ≠ y → ContinuousWithinAt (G x) t y) {g : E → ℝ}
    (hgm : AEStronglyMeasurable g (μ.restrict s)) (hgB : ∀ x ∈ s, ‖g x‖ ≤ B) :
    ContinuousOn (fun y ↦ ∫ x in s, G x y * g x ∂μ) t := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hsb.measure_lt_top.ne
  have hB : ∀ x ∈ s, ‖g x‖ ≤ |B| := fun x hx ↦ (hgB x hx).trans (le_abs_self B)
  -- `F = |K| + |C|` on a ball containing every difference `x - y` dominates the kernel.
  obtain ⟨R, hR⟩ := (hsb.union htb).subset_closedBall 0
  set F : E → ℝ := (closedBall (0 : E) (2 * R)).indicator fun z ↦ |K z| + |C|
  have hF : Integrable F μ := IntegrableOn.integrable_indicator
    ((hK.integrableOn_isCompact (isCompact_closedBall _ _)).abs.add
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) measurableSet_closedBall
  have hGF : ∀ y ∈ t, ∀ᵐ x ∂μ.restrict s, |G x y| ≤ F (x - y) := fun y hy ↦ by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ae_iff.2 (by simp) : ∀ᵐ x ∂μ, x ≠ y)]
      with x hx hxy
    have hxR := mem_closedBall_zero_iff.1 (hR (Or.inl hx))
    have hyR := mem_closedBall_zero_iff.1 (hR (Or.inr hy))
    simp only [F, Set.indicator_of_mem (mem_closedBall_zero_iff.2
      ((norm_sub_le x y).trans (by linarith)) : x - y ∈ closedBall (0 : E) (2 * R))]
    linarith [hG x hx y hy hxy, le_abs_self C]
  -- The tails `max (F - N) 0` are dominated by `|F|`, so their integrals tend to zero.
  have hψm (N : ℕ) : AEStronglyMeasurable (fun z ↦ max (F z - N) 0) μ :=
    (hF.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have hψle (N : ℕ) (z : E) : ‖max (F z - N) 0‖ ≤ |F z| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (F z), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      (abs_nonneg _)
  have hlim : Tendsto (fun N : ℕ ↦ |B| * ∫ z, max (F z - N) 0 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun z ↦ |F z|)
      (F := fun (N : ℕ) z ↦ max (F z - N) 0) (f := fun _ ↦ 0) hψm hF.abs
      (fun N ↦ Eventually.of_forall (hψle N))
      (Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop ⌈F z⌉₊] with N hN
        exact (max_eq_right (sub_nonpos.2 ((Nat.le_ceil _).trans (Nat.cast_le.2 hN)))).symm))
    simpa only [integral_zero, mul_zero] using h.const_mul |B|
  refine TendstoUniformlyOn.continuousOn (p := atTop) ?_ (Frequently.of_forall
    (continuousOn_setIntegral_max_min_mul hs hGm hGc hgm hB))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with N hN y hy
  exact (dist_setIntegral_mul_setIntegral_max_min_mul_le hs (abs_nonneg B) hF
    (hF.abs.mono' (hψm N) (Eventually.of_forall (hψle N))) (hGm y hy) (hGF y hy) hgm
    hB).trans_lt hN

end LocallyIntegrable

end DominatedKernel

/-! ### Symmetric kernels -/

namespace Integrable

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- **Fubini's theorem for a symmetric kernel.** Let `G` be symmetric and let
`(x, y) ↦ G x y * f y` be integrable on `s × s`. For a bounded measurable `ψ` supported in `s`,
`∫_s f(x) ∫ G(x, y) ψ(y) dy dx = ∫_s ψ(y) ∫_s G(y, x) f(x) dx dy`. -/
theorem setIntegral_mul_integral_mul_comm {s : Set α} {G : α → α → ℝ} {f ψ : α → ℝ}
    (hGf : Integrable (Function.uncurry fun x y ↦ G x y * f y)
      ((μ.restrict s).prod (μ.restrict s)))
    (hs : MeasurableSet s) (hG : ∀ x y, G x y = G y x) (hψ : AEStronglyMeasurable ψ (μ.restrict s))
    {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) (hψs : Function.support ψ ⊆ s) :
    ∫ x in s, f x * ∫ y, G x y * ψ y ∂μ ∂μ = ∫ y in s, ψ y * ∫ x in s, G y x * f x ∂μ ∂μ := by
  have hψ0 := Function.support_subset_iff'.1 hψs
  have hprod : Integrable (Function.uncurry fun x y ↦ f x * (G x y * ψ y))
      ((μ.restrict s).prod (μ.restrict s)) := by
    refine (hGf.swap.mul_bdd (c := C) hψ.comp_snd (Eventually.of_forall fun p ↦ hC p.2)).congr
      (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair, hG x y]
    ring
  calc ∫ x in s, f x * ∫ y, G x y * ψ y ∂μ ∂μ
      = ∫ x in s, ∫ y in s, f x * (G x y * ψ y) ∂μ ∂μ := by
        refine setIntegral_congr_fun hs fun x _ ↦ ?_
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [hψ0 y hy, mul_zero]]
    _ = ∫ y in s, ∫ x in s, f x * (G x y * ψ y) ∂μ ∂μ := integral_integral_swap hprod
    _ = _ := by
        refine setIntegral_congr_fun hs fun y _ ↦ ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [hG x y]
        ring

end Integrable

/-! ### Kernels continuous off the origin -/

namespace Integrable

/-- A kernel `k (x - y)` with `k` continuous off the origin, against an integrable weight `g` and a
measure `σ` carried by a compact set `K`, is integrable at every point `x` off `K`: there
`k (x - ·)` is continuous on `K`. -/
theorem integrable_comp_sub_mul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {σ : Measure E} {K : Set E} {k g : E → ℝ}
    (hg : Integrable g σ) (hk : ∀ z ≠ 0, ContinuousAt k z) (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    {x : E} (hx : x ∈ Kᶜ) : Integrable (fun y ↦ k (x - y) * g y) σ := by
  have hcont : ContinuousOn (fun y ↦ k (x - y)) K := fun y hy ↦
    ((hk _ (sub_ne_zero.2 (ne_of_mem_of_not_mem hy hx).symm)).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have h := IntegrableOn.continuousOn_mul hcont hg.integrableOn hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hσ)] at h

end Integrable

/-! ### Kernels nonnegative off the diagonal -/

/-- Off the diagonal let a kernel `K` be nonnegative on `s`, and let `ν` be a measure finite on
`s`. Then for `μ`-almost every `x ∈ s`, where `μ` gives no mass to points, the integral
`∫_s K(x, y) dν(y)` is nonnegative: the exceptions are the atoms of `ν`, a countable set. -/
theorem ae_setIntegral_nonneg_of_nonneg_of_ne {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [NullSingletonClass μ] {s : Set X}
    (hs : MeasurableSet s) (hν : ν s ≠ ∞) {K : X → X → ℝ}
    (hK : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → 0 ≤ K x y) :
    ∀ᵐ x ∂μ, x ∈ s → 0 ≤ ∫ y in s, K x y ∂ν := by
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hν
  filter_upwards [Measure.ae_measure_singleton_eq_zero (μ := μ) (ν.restrict s)] with x hx0 hxs
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem hs, measure_eq_zero_iff_ae_notMem.1 hx0] with y hy hyx
  exact hK x hxs y hy fun h ↦ hyx (h ▸ rfl)

end MeasureTheory
