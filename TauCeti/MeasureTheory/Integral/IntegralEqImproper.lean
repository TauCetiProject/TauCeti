/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Derivatives of improper tail integrals

For an integrable function `f` on `(a, ∞)`, its tail integral `t ↦ ∫ s in Ioi t, f s`
has strict derivative `-f t` at each `t > a` where `f` is continuous. Likewise, for `f` integrable
on `(-∞, a]`, the integral `t ↦ ∫ s in Iic t, f s` has strict derivative `f t` at each `t < a` where
`f` is continuous (`MeasureTheory.IntegrableOn.hasStrictDerivAt_integral_Iic`). If `f` is continuous
on the whole ray `(a, ∞)`, the derivative identity also gives a formula for every higher iterated
derivative. These results apply to Banach-space-valued integrands and support differential closure
arguments for improper integrals.

For a real function `g` integrable on `(x, ∞)`, with tail integral
`Ψ v = ∫ u in Ioi v, g u`, and `F` differentiable with continuous derivative `f`, the product
`g * f ∘ Ψ` is integrable on `(x, ∞)` (`MeasureTheory.IntegrableOn.mul_comp_integral_Ioi`) with
integral `F (Ψ x) - F 0` (`MeasureTheory.IntegrableOn.integral_Ioi_mul_comp_integral_Ioi`). For
integrability it suffices that `f` be continuous on `[-A, A]` for `A = ∫ u in Ioi x, ‖g u‖`, since
`Ψ` takes values there on `[x, ∞)` (`MeasureTheory.IntegrableOn.integral_Ioi_mem_Icc`). In
particular the integral of `g * Ψ ^ k` is `Ψ x ^ (k + 1) / (k + 1)`
(`MeasureTheory.IntegrableOn.integral_Ioi_mul_pow_integral_Ioi`) and that of `g * exp Ψ` is
`exp (Ψ x) - 1` (`MeasureTheory.IntegrableOn.integral_Ioi_mul_exp_integral_Ioi`).
If `f` is only integrable on each `(y, ∞)` with `y > a` and continuous on `(a, ∞)`, the tail
integral still has derivative `-f x` at every `x > a`
(`MeasureTheory.hasDerivAt_integral_Ioi_of_continuousOn`). If `f` is of class `C^n` on `ℝ` and
integrable on every ray `(a, ∞)`, its tail integral is of class `C^(n + 1)`
(`MeasureTheory.contDiff_integral_Ioi`).
The tail integral of a function nonnegative on `(a, ∞)` is antitone there
(`MeasureTheory.antitoneOn_integral_Ioi`), and the tail integral of a strongly measurable function,
integrable or not, is strongly measurable (`MeasureTheory.StronglyMeasurable.integral_Ioi`).
If `f` is continuous from the right at `a` and `f` and its derivative `f'` on `(a, ∞)` are both
integrable on `(a, ∞)`, then `∫ x in Ioi a, f' x = -f a`
(`MeasureTheory.integral_Ioi_of_hasDerivAt_of_integrableOn`). If `f` only has a limit `l` from the
right at `a`, and a limit `m` at `∞`, the integral of `f'` is `m - l`
(`MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT`).
The derivative of a `C¹` function on `ℝ` which is constant, equal to `m` near `-∞` and to `n` near
`∞`, is integrable (`MeasureTheory.integrable_deriv_of_forall_le_of_forall_ge`), with integral
`n - m` (`MeasureTheory.integral_deriv_eq_sub_of_forall_le_of_forall_ge`).

For a compactly supported `C¹` map `u` on a real normed space, integrating its derivative along a
ray from `w` in a nonzero direction recovers `-u w`
(`HasCompactSupport.integral_Ioi_fderiv_apply_ray`). The integral of the norm of this derivative
on a ray from the origin is uniformly bounded over all directions
(`HasCompactSupport.exists_integral_Ioi_norm_fderiv_apply_ray_le`). For a map
`g : E × ℝ → F`, integrating its second-coordinate derivative over a half-line slice `(x₀, ∞)`
recovers `-g (t, x₀)` (`HasCompactSupport.integral_Ioi_fderiv_snd`). For a compactly
supported `C¹` function `ψ` on `ℝ`, the function `x ↦ x ψ' x` is integrable
(`HasCompactSupport.integrable_id_mul_deriv`) and integration by parts gives `∫ x ψ' x = -∫ ψ`
(`HasCompactSupport.integral_id_mul_deriv_eq_neg_integral`). Such a `ψ`, with values in a normed
space, satisfies `2 ‖ψ x‖ ≤ ∫ ‖ψ'‖` (`HasCompactSupport.two_mul_eNorm_le_lintegral_eNorm_deriv`),
by Mathlib's bound `‖ψ x‖ ≤ ∫_{(-∞, x]} ‖ψ'‖` applied to `ψ` and to `t ↦ ψ (-t)`. With values in
a real inner product space, applying this to `‖ψ‖²` gives `‖ψ x‖² ≤ ∫ ‖ψ‖ ‖ψ'‖`
(`HasCompactSupport.eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv`). For general
Banach-space-valued integrands, `TauCeti.integral_comp_add_mul_left_Ioi'` records the affine
change of variables `y = c + b * x` (`0 < b`) on `Ioi a`, and
`TauCeti.integral_comp_add_right_Ioi` and `TauCeti.integrableOn_Ioi_comp_add_right_iff` move
the integral and integrability on `Ioi a` under a translation `t ↦ t + c`. Splitting `(c, ∞)` at
two points bounds the norm of an integral over it by the integrals of majorants of its integrand
on the three pieces (`TauCeti.norm_integral_Ioi_le_of_three_pieces`).

The integrals of a function integrable on a strip `ℝ × T` over the rectangles `[a i, b i] × T`
converge to its integral over the strip as `a i → -∞` and `b i → ∞`
(`TauCeti.tendsto_setIntegral_Icc_prod`). Likewise the rectangles `[a, b i] × T` exhaust the
half-strip `[a, ∞) × T` as `b i → ∞` (`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod`),
and the rectangles `[a i, b] × T` exhaust the half-strip `(-∞, b] × T` as `a i → -∞`
(`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Iic_prod`).

If nonnegative functions `f` and `g` satisfy `∫_{φ i} f ≤ ∫_{φ i} g + e i` along an exhaustion `φ`
with errors `e i → 0`, and `g` is integrable, then `f` is integrable with `∫ f ≤ ∫ g`
(`MeasureTheory.AECover.integrable_and_integral_le_of_setIntegral_le_add`). For the truncations
`[-n, n] × T` of a strip `ℝ × T` this is
`TauCeti.integrableOn_univ_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le_add`; a nonnegative
function whose integrals over the truncations are eventually bounded is integrable on the strip
(`TauCeti.integrableOn_univ_prod_of_setIntegral_Icc_prod_le`), and one whose integrals over the
truncations `[a, n] × T` of a half-strip `[a, ∞) × T` are eventually at most `C` is integrable on
the half-strip with integral at most `C`
(`TauCeti.integrableOn_Ici_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le`).

The truncations of an integrable function to the sets of an exhaustion along a countably generated
filter converge to it in `L¹` (`MeasureTheory.AECover.tendsto_integral_norm_indicator_sub`).

The preimages of the balls `closedBall x₀ (r i)` under a continuous map exhaust the space as the
radii `r i` tend to infinity (`TauCeti.aecover_preimage_closedBall`), so the integrals of an
integrable function over them converge to its integral. A nonnegative function whose integrals over
these preimages converge as the radii `r i` tend to infinity has the limit as its integral
over the whole space (`TauCeti.lintegral_ofReal_eq_of_tendsto_setIntegral_closedBall`). For
example, the plane `ℝ × ℝ` is exhausted by the Euclidean discs `{‖w‖ ≤ r}` of `ℂ`.

For an order-connected set `s ⊆ ℝ` (an interval) and a function integrable on each tail
`(x, ∞) ∩ s` with `x ∈ s`, the tail integrals tend to `0` as `x` tends to the right end of `s`
within `s`, that is along the image `map (↑) atTop` of the filter `atTop` on the subtype `s`
(`TauCeti.tendsto_setIntegral_Ioi_inter_map_val_atTop`); dually, the integrals over
`(-∞, x) ∩ s` tend to `0` along `map (↑) atBot`
(`TauCeti.tendsto_setIntegral_Iio_inter_map_val_atBot`).

For a function integrable on a set `Δ`, excising a shrinking closed ball around a point `ξ` that
is null for `μ.restrict Δ` recovers `∫ z in Δ, h z ∂μ` as `ε → 0⁺`
(`MeasureTheory.IntegrableOn.tendsto_integral_sdiff_closedBall_nhdsGT`).

For improper interval integrals on a ray `[a, ∞)`,
`MeasureTheory.LocallyIntegrableOn.tendsto_intervalIntegral_sub` shifts the lower endpoint between
any two points of `[a, ∞)`, while
`TauCeti.tendsto_intervalIntegral_zero_of_not_locallyIntegrableOn_Ici` records the
`intervalIntegral.integral_undef` collapse when local integrability fails.

## References

* Mathlib's `intervalIntegral.integral_Ioi_sub_Ioi'`,
  `intervalIntegral.integral_hasStrictDerivAt_right`,
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and
  `HasCompactSupport.integral_Ioi_deriv_eq`.
-/

public section

open Set Filter intervalIntegral
open scoped Topology

namespace MeasureTheory.IntegrableOn

/-- If `u` and `g` are integrable on `(0, ∞)` and `g` is the derivative of `r ↦ r • u r`
there, then `r • u r` tends to zero both as `r → 0⁺` and as `r → ∞`. -/
theorem tendsto_id_smul_zero_of_hasDerivAt_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u g : ℝ → E}
    (hu : IntegrableOn u (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hd : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ ↦ t • u t) (g r) r) :
    Tendsto (fun r : ℝ ↦ r • u r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r • u r) atTop (𝓝 0) := by
  -- In logarithmic coordinates both the boundary term and its derivative are integrable.
  let F := fun r : ℝ ↦ r • u r
  have hi : Integrable (F ∘ Real.exp) := (integrable_comp_exp u).2 hu
  have hi' := (integrable_comp_exp g).2 hg
  have hd' (x : ℝ) : HasDerivAt (F ∘ Real.exp) (Real.exp x • g (Real.exp x)) x :=
    (hd _ (Real.exp_pos x)).scomp x (Real.hasDerivAt_exp x)
  have hbot : Tendsto (F ∘ Real.exp) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ ↦ hd' x)
      hi'.integrableOn hi.integrableOn
  have htop : Tendsto (F ∘ Real.exp) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ hd' x)
      hi'.integrableOn hi.integrableOn
  constructor
  · exact (hbot.comp Real.tendsto_log_nhdsGT_zero).congr'
      (eventually_mem_nhdsWithin.mono fun r hr ↦ congrArg F (Real.exp_log hr))
  · exact (htop.comp Real.tendsto_log_atTop).congr'
      ((eventually_gt_atTop 0).mono fun r hr ↦ congrArg F (Real.exp_log hr))

/-- Exponentiating the interval integrals of a real integrable function preserves convergence to
its improper integral when the upper endpoint tends to infinity. -/
theorem tendsto_exp_intervalIntegral {P : Type*} {l : Filter P} [l.IsCountablyGenerated]
    {f : ℝ → ℝ}
    {μ : Measure ℝ} {a : ℝ} (hf : IntegrableOn f (Ioi a) μ) {b : P → ℝ}
    (hb : Tendsto b l atTop) :
    Tendsto (fun p ↦ Real.exp (∫ t in a..b p, f t ∂μ)) l
      (𝓝 (Real.exp (∫ t in Ioi a, f t ∂μ))) :=
  Real.continuous_exp.continuousAt.tendsto.comp (intervalIntegral_tendsto_integral_Ioi a hf hb)

/-- The integral of a nonnegative function over a forward interval is bounded by its
integral over the full ray. -/
theorem intervalIntegral_le_integral_Ioi {f : ℝ → ℝ} {μ : Measure ℝ}
    {a b : ℝ} (hf : IntegrableOn f (Ioi a) μ) (hn : ∀ᵐ t ∂μ.restrict (Ioi a), 0 ≤ f t)
    (hab : a ≤ b) :
    (∫ t in a..b, f t ∂μ) ≤ ∫ t in Ioi a, f t ∂μ := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hf hn Ioc_subset_Ioi_self.eventuallySubset

/-- The exponential of a finite forward integral of a nonnegative function is bounded by the
exponential of its full improper integral. -/
theorem exp_intervalIntegral_le_exp_integral_Ioi {f : ℝ → ℝ} {μ : Measure ℝ}
    {a b : ℝ} (hf : IntegrableOn f (Ioi a) μ) (hn : ∀ᵐ t ∂μ.restrict (Ioi a), 0 ≤ f t)
    (hab : a ≤ b) :
    Real.exp (∫ t in a..b, f t ∂μ) ≤ Real.exp (∫ t in Ioi a, f t ∂μ) :=
  Real.exp_le_exp.mpr (hf.intervalIntegral_le_integral_Ioi hn hab)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {a t : ℝ}

/-- At a continuity point strictly inside an integrable ray, the tail integral is strictly
differentiable with derivative equal to the negated integrand. -/
theorem hasStrictDerivAt_integral_Ioi (hint : IntegrableOn f (Ioi a)) (hcont : ContinuousAt f t)
    (ht : a < t) : HasStrictDerivAt (fun u ↦ ∫ s in Ioi u, f s) (-f t) t := by
  have hfinite : HasStrictDerivAt (fun u ↦ ∫ s in t..u, f s) (f t) t :=
    integral_hasStrictDerivAt_right IntervalIntegrable.refl
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        hint.aestronglyMeasurable (Ioi_mem_nhds ht)) hcont
  have heq : (fun u ↦ (∫ s in Ioi t, f s) - ∫ s in t..u, f s) =ᶠ[𝓝 t]
      (fun u ↦ ∫ s in Ioi u, f s) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [← integral_Ioi_sub_Ioi' (hint.mono_set (Ioi_subset_Ioi ht.le))
      (hint.mono_set (Ioi_subset_Ioi hu.le)), sub_sub_cancel]
  exact (hfinite.const_sub (∫ s in Ioi t, f s)).congr_of_eventuallyEq heq

/-- At a continuity point strictly inside an integrable ray, the tail integral has derivative
equal to the negated integrand. -/
theorem hasDerivAt_integral_Ioi (hint : IntegrableOn f (Ioi a)) (hcont : ContinuousAt f t)
    (ht : a < t) : HasDerivAt (fun u ↦ ∫ s in Ioi u, f s) (-f t) t :=
  (hint.hasStrictDerivAt_integral_Ioi hcont ht).hasDerivAt

/-- The derivative of an improper tail integral is the negated integrand at each continuity
point strictly inside the integrable ray. -/
theorem deriv_integral_Ioi (hint : IntegrableOn f (Ioi a)) (hcont : ContinuousAt f t)
    (ht : a < t) : deriv (fun u ↦ ∫ s in Ioi u, f s) t = -f t :=
  (hint.hasDerivAt_integral_Ioi hcont ht).deriv

/-- At a continuity point strictly inside an integrable ray `(-∞, a]`, the integral over
`(-∞, u]` is strictly differentiable in `u` with derivative equal to the integrand. -/
theorem hasStrictDerivAt_integral_Iic (hint : IntegrableOn f (Iic a)) (hcont : ContinuousAt f t)
    (ht : t < a) : HasStrictDerivAt (fun u ↦ ∫ s in Iic u, f s) (f t) t := by
  have hfinite : HasStrictDerivAt (fun u ↦ ∫ s in t..u, f s) (f t) t :=
    integral_hasStrictDerivAt_right IntervalIntegrable.refl
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        hint.aestronglyMeasurable (Iic_mem_nhds ht)) hcont
  have heq : (fun u ↦ (∫ s in Iic t, f s) + ∫ s in t..u, f s) =ᶠ[𝓝 t]
      (fun u ↦ ∫ s in Iic u, f s) := by
    filter_upwards [Iic_mem_nhds ht] with u hu
    rw [← integral_Iic_sub_Iic (hint.mono_set (Iic_subset_Iic.2 ht.le))
      (hint.mono_set (Iic_subset_Iic.2 hu)), add_sub_cancel]
  exact (hfinite.const_add (∫ s in Iic t, f s)).congr_of_eventuallyEq heq

/-- At a continuity point strictly inside an integrable ray `(-∞, a]`, the integral over
`(-∞, u]` has derivative in `u` equal to the integrand. -/
theorem hasDerivAt_integral_Iic (hint : IntegrableOn f (Iic a)) (hcont : ContinuousAt f t)
    (ht : t < a) : HasDerivAt (fun u ↦ ∫ s in Iic u, f s) (f t) t :=
  (hint.hasStrictDerivAt_integral_Iic hcont ht).hasDerivAt

/-- For a continuous integrand on an integrable ray, the derivative of order `n + 1` of its
tail integral is the negated derivative of order `n` of the integrand at each interior point.
The identity concerns total iterated derivatives and does not assume higher smoothness. -/
theorem iteratedDeriv_integral_Ioi (hint : IntegrableOn f (Ioi a))
    (hcont : ContinuousOn f (Ioi a)) (n : ℕ) (ht : a < t) :
    iteratedDeriv (n + 1) (fun u ↦ ∫ s in Ioi u, f s) t = -iteratedDeriv n f t := by
  have heq : deriv (fun u ↦ ∫ s in Ioi u, f s) =ᶠ[𝓝 t] (fun u ↦ -f u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hint.deriv_integral_Ioi (hcont.continuousAt (isOpen_Ioi.mem_nhds hu)) hu
  rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n, iteratedDeriv_fun_neg]

section Real

variable {g : ℝ → ℝ} {x : ℝ}

/-- For `g` integrable on `(x, ∞)` and `v ≥ x`, the tail integral `∫ u in Ioi v, g u` lies in
`[-A, A]` for `A = ∫ u in Ioi x, ‖g u‖`. -/
theorem integral_Ioi_mem_Icc (hint : IntegrableOn g (Ioi x)) {v : ℝ} (hv : x ≤ v) :
    ∫ u in Ioi v, g u ∈ Icc (-∫ u in Ioi x, ‖g u‖) (∫ u in Ioi x, ‖g u‖) :=
  abs_le.1 ((norm_integral_le_integral_norm _).trans (setIntegral_mono_set hint.norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (Ioi_subset_Ioi hv).eventuallySubset))

/-- If `g` is integrable on `(x, ∞)`, with tail integral `Ψ v = ∫ u in Ioi v, g u`, and `f` is
continuous on `[-A, A]` for `A = ∫ u in Ioi x, ‖g u‖`, an interval containing the values of `Ψ`
on `(x, ∞)`, then `v ↦ g v * f (Ψ v)` is integrable on `(x, ∞)`. -/
theorem mul_comp_integral_Ioi (hint : IntegrableOn g (Ioi x)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-∫ u in Ioi x, ‖g u‖) (∫ u in Ioi x, ‖g u‖))) :
    IntegrableOn (fun v ↦ g v * f (∫ u in Ioi v, g u)) (Ioi x) := by
  have hΨ : ContinuousOn (fun v ↦ ∫ u in Ioi v, g u) (Ioi x) :=
    hint.continuousOn_Ici_primitive_Ioi.mono Ioi_subset_Ici_self
  have hmaps : MapsTo (fun v ↦ ∫ u in Ioi v, g u) (Ioi x) _ := fun v (hv : x < v) ↦
    hint.integral_Ioi_mem_Icc hv.le
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.mono' (hint.norm.mul_const M)
    (hint.aestronglyMeasurable.mul ((hf.comp hΨ hmaps).aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _ (hmaps hv)) (norm_nonneg _)

/-- For `g` integrable on `(x, ∞)`, with tail integral `Ψ v = ∫ u in Ioi v, g u`, and `F`
differentiable with continuous derivative `f`, the integral of `g * f ∘ Ψ` over `(x, ∞)` is
`F (Ψ x) - F 0`: on bounded intervals `-g * f ∘ Ψ` is the derivative of the absolutely continuous
function `F ∘ Ψ`, and `Ψ` tends to `0` at infinity. -/
theorem integral_Ioi_mul_comp_integral_Ioi (hint : IntegrableOn g (Ioi x)) {F f : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (f t) t) (hf : Continuous f) :
    ∫ v in Ioi x, g v * f (∫ u in Ioi v, g u) = F (∫ u in Ioi x, g u) - F 0 := by
  set Ψ : ℝ → ℝ := fun v ↦ ∫ u in Ioi v, g u
  -- on `[x, y]`, `Ψ` is `Ψ x` minus a primitive of `g`
  have hΨeq {y : ℝ} (hy : x ≤ y) : Ψ y = Ψ x - ∫ u in x..y, g u := by
    simp only [Ψ, ← intervalIntegral.integral_interval_add_Ioi hint
      (hint.mono_set (Ioi_subset_Ioi hy)), add_sub_cancel_left]
  -- `F` is Lipschitz on the interval containing the values of `Ψ`
  have hFC : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hF t).differentiableAt, by simpa only [funext fun t ↦ (hF t).deriv] using hf⟩
  obtain ⟨C, hC⟩ := hFC.contDiffOn.exists_lipschitzOnWith (s := Icc (-∫ u in Ioi x, ‖g u‖)
    (∫ u in Ioi x, ‖g u‖)) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hfin {y : ℝ} (hy : x ≤ y) :
      ∫ v in x..y, g v * f (Ψ v) = F (Ψ x) - F (Ψ y) := by
    have hgi : IntervalIntegrable g volume x y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2 (hint.mono_set Ioc_subset_Ioi_self)
    have hΨac : AbsolutelyContinuousOnInterval Ψ x y :=
      ((LipschitzWith.const (Ψ x)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        (hgi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
        fun v hv ↦ (hΨeq (uIcc_of_le hy ▸ hv).1).symm
    have hFac : AbsolutelyContinuousOnInterval (F ∘ Ψ) x y :=
      hC.comp_absolutelyContinuousOnInterval
        (fun v hv ↦ hint.integral_Ioi_mem_Icc (uIcc_of_le hy ▸ hv).1) hΨac
    have hderiv : ∀ᵐ v, v ∈ uIoc x y → deriv (F ∘ Ψ) v = -(g v * f (Ψ v)) := by
      filter_upwards [hgi.ae_hasDerivAt_integral, Measure.ae_ne volume y] with v hv hvy hvI
      rw [uIoc_of_le hy] at hvI
      have hvI' : v ∈ Ioo x y := ⟨hvI.1, hvI.2.lt_of_ne hvy⟩
      have hΨv : HasDerivAt Ψ (-g v) v := by
        rw [← zero_sub]
        refine ((hasDerivAt_const v (Ψ x)).sub (hv (Ioc_subset_Icc_self.trans
          (uIcc_of_le hy).symm.subset hvI) x left_mem_uIcc)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hvI'.1 hvI'.2] with w hw
        exact hΨeq hw.1.le
      rw [((hF (Ψ v)).comp v hΨv).deriv]
      ring
    have := hFac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_neg] at this
    simp only [Function.comp_apply] at this
    linarith
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x
    (hint.mul_comp_integral_Ioi hf.continuousOn) tendsto_id) ?_
  have htend : Tendsto Ψ atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  exact (((hFC.continuous.tendsto 0).comp htend).const_sub (F (Ψ x))).congr'
    ((eventually_ge_atTop x).mono fun y hy ↦ (hfin hy).symm)

/-- For `g` integrable on `(x, ∞)`, with tail integral `Ψ v = ∫ u in Ioi v, g u`, the integral
of `g * Ψ ^ k` over `(x, ∞)` is `Ψ x ^ (k + 1) / (k + 1)`. This identity is behind the factorial
decay of the Picard increments of Volterra integral equations on a half-line. -/
theorem integral_Ioi_mul_pow_integral_Ioi (hint : IntegrableOn g (Ioi x)) (k : ℕ) :
    ∫ v in Ioi x, g v * (∫ u in Ioi v, g u) ^ k = (∫ u in Ioi x, g u) ^ (k + 1) / (k + 1) := by
  have hF (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1)) (t ^ k) t := by
    convert (hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1) using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  exact (hint.integral_Ioi_mul_comp_integral_Ioi hF (continuous_pow k)).trans (by simp)

/-- For `g` integrable on `(x, ∞)`, with tail integral `Ψ v = ∫ u in Ioi v, g u`, the integral
of `g * exp Ψ` over `(x, ∞)` is `exp (Ψ x) - 1`. This gives the derivative bounds for solutions
of Volterra integral equations on a half-line. -/
theorem integral_Ioi_mul_exp_integral_Ioi (hint : IntegrableOn g (Ioi x)) :
    ∫ v in Ioi x, g v * Real.exp (∫ u in Ioi v, g u) = Real.exp (∫ u in Ioi x, g u) - 1 := by
  rw [hint.integral_Ioi_mul_comp_integral_Ioi Real.hasDerivAt_exp Real.continuous_exp,
    Real.exp_zero]

end Real

end MeasureTheory.IntegrableOn

namespace MeasureTheory

/-- If `f` is continuous on `(a, ∞)` and integrable on `(y, ∞)` for every `y > a`, then its tail
integral has derivative `-f x` at every `x > a`. Unlike `IntegrableOn.hasDerivAt_integral_Ioi`,
`f` need not be integrable on `(a, ∞)` itself. -/
theorem hasDerivAt_integral_Ioi_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a x : ℝ}
    (hint : ∀ y ∈ Ioi a, IntegrableOn f (Ioi y)) (hcont : ContinuousOn f (Ioi a))
    (hx : x ∈ Ioi a) : HasDerivAt (fun t ↦ ∫ s in Ioi t, f s) (-f x) x := by
  obtain ⟨y, hay, hyx⟩ := exists_between (mem_Ioi.1 hx)
  exact (hint y hay).hasDerivAt_integral_Ioi (hcont.continuousAt (isOpen_Ioi.mem_nhds hx)) hyx

/-- If `f` is of class `C^n` and integrable on every ray `(a, ∞)`, its tail integral is of class
`C^(n + 1)`. -/
theorem contDiff_integral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {n : ℕ∞} (hf : ContDiff ℝ n f) (hint : ∀ a, IntegrableOn f (Ioi a)) :
    ContDiff ℝ (n + 1) fun t ↦ ∫ s in Ioi t, f s := by
  by_cases hE : CompleteSpace E
  swap
  · simpa [integral_of_not_completeSpace hE] using contDiff_const
  have hd (t : ℝ) : HasDerivAt (fun t ↦ ∫ s in Ioi t, f s) (-f t) t :=
    (hint (t - 1)).hasDerivAt_integral_Ioi hf.continuous.continuousAt (sub_one_lt t)
  refine contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
  rw [funext fun t ↦ (hd t).deriv]
  exact hf.neg

/-- If `f` is nonnegative on `(a, ∞)` and integrable on `(x, ∞)` for every `x > a`, then its tail
integral `x ↦ ∫ v in Ioi x, f v` is antitone on `(a, ∞)`. -/
theorem antitoneOn_integral_Ioi {f : ℝ → ℝ} {a : ℝ} (hf : ∀ v ∈ Ioi a, 0 ≤ f v)
    (hint : ∀ x ∈ Ioi a, IntegrableOn f (Ioi x)) :
    AntitoneOn (fun x ↦ ∫ v in Ioi x, f v) (Ioi a) := fun x (hx : a < x) _ _ hxy ↦
  setIntegral_mono_set (hint x hx) ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun v hv ↦ hf v (hx.trans hv))) (Ioi_subset_Ioi hxy).eventuallySubset

/-- The tail integral `x ↦ ∫ y in Ioi x, f y ∂μ` of a strongly measurable function `f` is strongly
measurable. Integrability is not needed: where `f` is not integrable on `(x, ∞)`, the integral is
`0`. -/
theorem StronglyMeasurable.integral_Ioi {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    {f : α → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x ↦ ∫ y in Ioi x, f y ∂μ := by
  -- the integrand on `(x, ∞)` is the slice at `x` of a function on the product
  have h (x y : α) :
      (Ioi x).indicator f y = {p : α × α | p.1 < p.2}.indicator (f ∘ Prod.snd) (x, y) := by
    simp only [indicator_apply, mem_Ioi, mem_ofPred_eq, Function.comp_apply]
  simp only [← integral_indicator measurableSet_Ioi, h]
  exact ((hf.comp_measurable measurable_snd).indicator measurableSet_lt').integral_prod_right'

/-- **Fundamental theorem of calculus on a half-line, with integrable primitive.** If `f` is
continuous from the right at `a`, has derivative `f'` on `(a, ∞)`, and both `f` and `f'` are
integrable on `(a, ∞)`, then `∫ x in Ioi a, f' x = -f a`. -/
theorem integral_Ioi_of_hasDerivAt_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a : ℝ}
    (hcont : ContinuousWithinAt f (Ici a) a) (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (fint : IntegrableOn f (Ioi a)) :
    ∫ x in Ioi a, f' x = -f a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv f'int
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv f'int fint), zero_sub]

/-- **Fundamental theorem of calculus on a half-line, with one-sided limits.** If `f` has
derivative `f'` on `(a, ∞)`, `f'` is integrable there, and `f` tends to `l` at `a` from the right
and to `m` at `∞`, then `∫ x in Ioi a, f' x = m - l`. Unlike Mathlib's
`integral_Ioi_of_hasDerivAt_of_tendsto`, the value `f a` plays no role. -/
theorem integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a : ℝ} {l m : E}
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Ioi a))
    (ha : Tendsto f (𝓝[>] a) (𝓝 l)) (htop : Tendsto f atTop (𝓝 m)) :
    ∫ x in Ioi a, f' x = m - l := by
  rw [← Ici_sdiff_left] at ha
  have hderiv' (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt (Function.update f a l) (f' x) x :=
    (hderiv x hx).congr_of_eventuallyEq <| (eventually_ne_nhds (ne_of_gt hx)).mono fun _ hy ↦
      Function.update_of_ne hy l f
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto (continuousWithinAt_update_same.2 ha) hderiv'
    f'int (htop.congr' <| (eventually_ne_atTop a).mono fun _ hx ↦
      (Function.update_of_ne hx l f).symm)

/-- The derivative of a `C¹` function on `ℝ` which is constant on `(-∞, s₁]` and on `[s₂, ∞)` is
integrable. -/
theorem integrable_deriv_of_forall_le_of_forall_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → E} (hρ : ContDiff ℝ 1 ρ) {s₁ s₂ : ℝ} {m n : E}
    (h₁ : ∀ s ≤ s₁, ρ s = m) (h₂ : ∀ s, s₂ ≤ s → ρ s = n) : Integrable (deriv ρ) := by
  refine (hρ.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    (.intro (isCompact_Icc (a := s₁) (b := s₂)) fun s hs ↦ ?_)
  rcases not_and_or.1 hs with hs | hs
  · have : ρ =ᶠ[𝓝 s] fun _ ↦ m :=
      (eventually_lt_nhds (not_le.1 hs)).mono fun t ht ↦ h₁ t (le_of_lt ht)
    rw [this.deriv_eq, deriv_const]
  · have : ρ =ᶠ[𝓝 s] fun _ ↦ n :=
      (eventually_gt_nhds (not_le.1 hs)).mono fun t ht ↦ h₂ t (le_of_lt ht)
    rw [this.deriv_eq, deriv_const]

/-- **The integral of the derivative of a step.** If a `C¹` function `ρ` on `ℝ` is equal to `m` on
`(-∞, s₁]` and to `n` on `[s₂, ∞)`, then `∫ ρ' = n - m`. -/
theorem integral_deriv_eq_sub_of_forall_le_of_forall_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ → E} (hρ : ContDiff ℝ 1 ρ) {s₁ s₂ : ℝ} {m n : E}
    (h₁ : ∀ s ≤ s₁, ρ s = m) (h₂ : ∀ s, s₂ ≤ s → ρ s = n) : ∫ s, deriv ρ s = n - m :=
  integral_of_hasDerivAt_of_tendsto (fun s ↦ (hρ.differentiable one_ne_zero s).hasDerivAt)
    (integrable_deriv_of_forall_le_of_forall_ge hρ h₁ h₂)
    (tendsto_const_nhds.congr' ((eventually_le_atBot s₁).mono fun s hs ↦ (h₁ s hs).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop s₂).mono fun s hs ↦ (h₂ s hs).symm))

end MeasureTheory

section Ray

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integrating the derivative of a compactly supported `C¹` map `u` along the ray from `w` in a
nonzero direction `e` recovers `-u w`. This is the directional form of
`HasCompactSupport.integral_Ioi_deriv_eq`, for the restriction `r ↦ u (w + r • e)` of `u` to the
line through `w` in direction `e`. -/
theorem HasCompactSupport.integral_Ioi_fderiv_apply_ray {u : E → F}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) (w : E) {e : E} (he : e ≠ 0) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ u (w + r • e) e = -u w := by
  have hline : HasCompactSupport fun r : ℝ => u (w + r • e) :=
    hc.comp_isClosedEmbedding
      ((Homeomorph.addLeft w).isClosedEmbedding.comp (isClosedEmbedding_smul_left he))
  have hderiv (r : ℝ) : deriv (fun r : ℝ => u (w + r • e)) r = fderiv ℝ u (w + r • e) e := by
    simpa [Function.comp_def] using
      ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id' r).smul_const e).const_add w)).deriv
  have h := hline.integral_Ioi_deriv_eq (f := fun r : ℝ => u (w + r • e))
    (hu.comp (by fun_prop : ContDiff ℝ 1 fun r : ℝ => w + r • e)) 0
  simpa only [hderiv, zero_smul, add_zero] using h

omit [CompleteSpace F] in
/-- For a compactly supported `C¹` map, the integral of the norm of the derivative
along a ray from the origin is uniformly bounded over all directions. -/
theorem HasCompactSupport.exists_integral_Ioi_norm_fderiv_apply_ray_le {φ : E → F}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    ∃ C : ℝ, ∀ z : E,
      IntegrableOn (fun t : ℝ ↦ fderiv ℝ φ (t • z) z) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖fderiv ℝ φ (t • z) z‖) ≤ C := by
  have hd := hφ.continuous_fderiv (by decide)
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  obtain ⟨R, hR, hball⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨B * R, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    simp [mul_nonneg hB₀ hR.le]
  have hz' := norm_pos_iff.mpr hz
  let T := R / ‖z‖
  have hT : 0 ≤ T := div_nonneg hR.le hz'.le
  have hout {t : ℝ} (ht : T < t) : t • z ∉ tsupport φ := by
    intro hm
    have h := Metric.mem_closedBall.mp (hball hm)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hT.trans ht.le)] at h
    exact (not_lt_of_ge h) ((div_lt_iff₀ hz').mp ht)
  let f (t : ℝ) := fderiv ℝ φ (t • z) z
  have hF : Continuous f :=
    (hd.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  let G := (Ioc 0 T).indicator (fun _ : ℝ ↦ B * ‖z‖)
  have hG : Integrable G :=
    (integrableOn_const (measure_Ioc_lt_top (a := 0) (b := T)).ne).integrable_indicator
      measurableSet_Ioc
  have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖f t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t ≤ T
    · rw [show G t = B * ‖z‖ from indicator_of_mem (show t ∈ Ioc 0 T from ⟨ht, h⟩) _]
      exact ((fderiv ℝ φ (t • z)).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hB _) hz'.le)
    · simp [G, f, fderiv_of_notMem_tsupport ℝ (hout (lt_of_not_ge h)), h]
  have hi : IntegrableOn f (Ioi 0) := hG.integrableOn.mono' hF.aestronglyMeasurable hle
  refine ⟨hi, (integral_mono_ae hi.norm hG.integrableOn hle).trans ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, sub_zero]
  dsimp [T]
  apply le_of_eq
  field_simp

/-- Integrating the second-coordinate derivative of a compactly supported `C¹` map
`g : E × ℝ → F` over the half-line `(x₀, ∞)` recovers `-g (t, x₀)`. -/
theorem HasCompactSupport.integral_Ioi_fderiv_snd {g : E × ℝ → F}
    (hc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (t : E) (x₀ : ℝ) :
    ∫ x in Ioi x₀, fderiv ℝ g (t, x) (0, 1) = -g (t, x₀) := by
  have hderiv (x : ℝ) : deriv (fun x : ℝ ↦ g (t, x)) x = fderiv ℝ g (t, x) (0, 1) :=
    (TauCeti.hasDerivAt_slice_right (hg.differentiable one_ne_zero (t, x))).deriv
  simpa only [Function.comp_def, id_eq, hderiv] using (hc.comp_prodMk_right t).integral_Ioi_deriv_eq
    (hg.comp (contDiff_const.prodMk contDiff_id)) x₀

end Ray

section IdMulDeriv

open MeasureTheory

variable {ψ : ℝ → ℝ}

/-- For a compactly supported `C¹` function `ψ` on `ℝ`, the function `x ↦ x ψ' x` is integrable. -/
theorem HasCompactSupport.integrable_id_mul_deriv (hψc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) : Integrable fun x ↦ x * deriv ψ x :=
  (continuous_id.mul (hψ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
    (hψc.deriv.mul_left (f := fun x : ℝ ↦ x))

/-- **Integration by parts against the identity.** For a compactly supported `C¹` function `ψ`
on `ℝ`, `∫ x ψ' x = -∫ ψ`. -/
theorem HasCompactSupport.integral_id_mul_deriv_eq_neg_integral (hψc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) : ∫ x, x * deriv ψ x = -∫ x, ψ x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ ↦ x)
    (u' := fun _ ↦ 1) (v := ψ) (v' := deriv ψ) (fun x _ ↦ hasDerivAt_id x)
    (fun x _ ↦ (hψ.differentiable one_ne_zero x).hasDerivAt) (hψc.integrable_id_mul_deriv hψ)
    ((continuous_const.mul hψ.continuous).integrable_of_hasCompactSupport
      (hψc.mul_left (f := fun _ : ℝ ↦ (1 : ℝ))))
    ((continuous_id.mul hψ.continuous).integrable_of_hasCompactSupport
      (hψc.mul_left (f := fun x : ℝ ↦ x)))
  simpa using h

end IdMulDeriv

section TwoSided

open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compactly supported `C¹` function on `ℝ` is bounded by half the integral of the norm of
its derivative: `2 ‖f x‖ ≤ ∫ ‖f'‖`. -/
theorem HasCompactSupport.two_mul_eNorm_le_lintegral_eNorm_deriv {f : ℝ → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    2 * ‖f x‖ₑ ≤ ∫⁻ y, ‖deriv f y‖ₑ := by
  have hIio : ‖f x‖ₑ ≤ ∫⁻ y in Iio x, ‖deriv f y‖ₑ := by
    rw [setLIntegral_congr Iio_ae_eq_Iic]
    exact hc.eNorm_le_lintegral_Ici_deriv hf x
  -- Apply the bound on `(-∞, -x]` to the reflection `t ↦ f (-t)`.
  have hIci : ‖f x‖ₑ ≤ ∫⁻ y in Ici x, ‖deriv f y‖ₑ := by
    have h := (hc.comp_homeomorph (Homeomorph.neg ℝ)).eNorm_le_lintegral_Ici_deriv
      (hf.comp contDiff_neg) (-x)
    simp only [Function.comp_def, neg_neg, deriv_comp_neg, eNorm_neg] at h
    refine h.trans_eq ?_
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_neg_eq_self]
    congr 1
    funext y
    simp [indicator]
  calc 2 * ‖f x‖ₑ = ‖f x‖ₑ + ‖f x‖ₑ := two_mul _
    _ ≤ (∫⁻ y in Iio x, ‖deriv f y‖ₑ) + ∫⁻ y in Ici x, ‖deriv f y‖ₑ := add_le_add hIio hIci
    _ = ∫⁻ y, ‖deriv f y‖ₑ := by
      rw [← compl_Ici, add_comm, lintegral_add_compl _ measurableSet_Ici]

/-- A compactly supported `C¹` function `v : ℝ → F` with values in a real inner product space
satisfies `‖v s‖² ≤ ∫ ‖v‖ ‖v'‖` at every point. -/
theorem HasCompactSupport.eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : ℝ → F}
    (hc : HasCompactSupport v) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    ‖v s‖ₑ ^ 2 ≤ ∫⁻ r, ‖v r‖ₑ * ‖deriv v r‖ₑ := by
  have hd (r : ℝ) : HasDerivAt (fun r ↦ ‖v r‖ ^ 2) (2 * inner ℝ (v r) (deriv v r)) r :=
    ((hv.differentiable one_ne_zero r).hasDerivAt).norm_sq
  have hle (r : ℝ) : ‖deriv (fun r ↦ ‖v r‖ ^ 2) r‖ₑ ≤ 2 * (‖v r‖ₑ * ‖deriv v r‖ₑ) := by
    rw [(hd r).deriv, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul
      (norm_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Real.norm_ofNat]
    gcongr
    exact abs_real_inner_le_norm _ _
  have hc' : HasCompactSupport fun r ↦ ‖v r‖ ^ 2 :=
    hc.comp_left (g := fun y : F ↦ ‖y‖ ^ 2) (by simp)
  have hv' : ContDiff ℝ 1 fun r ↦ ‖v r‖ ^ 2 := hv.norm_sq ℝ
  have h := hc'.two_mul_eNorm_le_lintegral_eNorm_deriv hv' s
  rw [eNorm_pow, eNorm_norm] at h
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (h.trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono hle

end TwoSided

namespace MeasureTheory.AECover

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} [l.NeBot]
  [l.IsCountablyGenerated] {φ : ι → Set α}

/-- **Integral bounds from an exhaustion.** Let `φ` cover `μ`-almost everything along `l`, and
let `f` and `g` be almost everywhere nonnegative, with `g` integrable and `f` integrable on each
`φ i`. If eventually `∫_{φ i} f ≤ ∫_{φ i} g + e i` with errors `e i → 0`, then `f` is integrable
and `∫ f ≤ ∫ g`. -/
theorem integrable_and_integral_le_of_setIntegral_le_add (hφ : AECover μ l φ) {f g : α → ℝ}
    {e : ι → ℝ} (hf : 0 ≤ᵐ[μ] f) (hg : 0 ≤ᵐ[μ] g) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hgi : Integrable g μ) (he : Tendsto e l (𝓝 0))
    (hle : ∀ᶠ i in l, ∫ x in φ i, f x ∂μ ≤ ∫ x in φ i, g x ∂μ + e i) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  have hfint : Integrable f μ := by
    refine hφ.integrable_of_integral_bounded_of_nonneg_ae (∫ x, g x ∂μ + 1) hfi hf ?_
    filter_upwards [hle, he.eventually (gt_mem_nhds zero_lt_one)] with i hi hei
    exact hi.trans (add_le_add (setIntegral_le_integral hgi hg) hei.le)
  refine ⟨hfint, le_of_tendsto_of_tendsto (hφ.integral_tendsto_of_countably_generated hfint) ?_ hle⟩
  simpa using (hφ.integral_tendsto_of_countably_generated hgi).add he

omit [l.NeBot] in
/-- **Truncations converge in `L¹`.** If `φ` covers `μ`-almost everything along a countably
generated filter `l` and `f` is integrable, then the truncations of `f` to `φ i` converge to `f` in
`L¹`. -/
theorem tendsto_integral_norm_indicator_sub {E : Type*} [NormedAddCommGroup E]
    (hφ : AECover μ l φ) {f : α → E} (hf : Integrable f μ) :
    Tendsto (fun i ↦ ∫ x, ‖(φ i).indicator f x - f x‖ ∂μ) l (𝓝 0) := by
  have h (i : ι) : ∫ x, ‖(φ i).indicator f x - f x‖ ∂μ =
      ∫ x, ‖f x‖ ∂μ - ∫ x in φ i, ‖f x‖ ∂μ := by
    rw [← setIntegral_compl (hφ.measurableSet i) hf.norm,
      ← integral_indicator (hφ.measurableSet i).compl]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ φ i <;> simp [hx]
  simpa [h] using (hφ.integral_tendsto_of_countably_generated hf.norm).const_sub (∫ x, ‖f x‖ ∂μ)

end MeasureTheory.AECover

namespace TauCeti

open MeasureTheory

/-- **Integrals over a strip are limits over its truncations.** Let `T` be measurable and `f`
integrable on the strip `ℝ × T`. If `a i → -∞` and `b i → ∞` along a countably generated filter,
the integrals of `f` over the rectangles `[a i, b i] × T` converge to its integral over the
strip. -/
theorem tendsto_setIntegral_Icc_prod {ι β F : Type*} [MeasurableSpace β] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure (ℝ × β)} {l : Filter ι} [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {T : Set β}
    (hT : MeasurableSet T) {f : ℝ × β → F} (hf : IntegrableOn f (univ ×ˢ T) μ) :
    Tendsto (fun i ↦ ∫ z in Icc (a i) (b i) ×ˢ T, f z ∂μ) l (𝓝 (∫ z in univ ×ˢ T, f z ∂μ)) := by
  have hφ : AECover (μ.restrict (univ ×ˢ T)) l fun i ↦ Icc (a i) (b i) ×ˢ T :=
    aecover_restrict_of_ae_imp (MeasurableSet.univ.prod hT) (ae_of_all _ fun z hz ↦
      ((ha.eventually_le_atBot z.1).and (hb.eventually_ge_atTop z.1)).mono fun _ h ↦
        ⟨⟨h.1, h.2⟩, hz.2⟩) fun _ ↦ measurableSet_Icc.prod hT
  refine (hφ.integral_tendsto_of_countably_generated hf).congr fun i ↦ ?_
  rw [Measure.restrict_restrict (measurableSet_Icc.prod hT),
    inter_eq_left.2 (prod_mono (subset_univ _) subset_rfl)]

/-- **Integrals over a half-strip are limits over its truncations.** Let `T` be measurable and
`f` integrable on the half-strip `[a, ∞) × T`. If `b i → ∞` along a countably generated filter, the
integrals of `f` over the rectangles `[a, b i] × T` converge to its integral over the half-strip. -/
theorem tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod {ι β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure (ℝ × β)} {l : Filter ι}
    [l.IsCountablyGenerated] {a : ℝ} {b : ι → ℝ} (hb : Tendsto b l atTop) {T : Set β}
    (hT : MeasurableSet T) {f : ℝ × β → F} (hf : IntegrableOn f (Ici a ×ˢ T) μ) :
    Tendsto (fun i ↦ ∫ z in Icc a (b i) ×ˢ T, f z ∂μ) l (𝓝 (∫ z in Ici a ×ˢ T, f z ∂μ)) := by
  have hφ : AECover (μ.restrict (Ici a ×ˢ T)) l fun i ↦ Icc a (b i) ×ˢ T :=
    aecover_restrict_of_ae_imp (measurableSet_Ici.prod hT) (ae_of_all _ fun z hz ↦
      (hb.eventually_ge_atTop z.1).mono fun _ h ↦ ⟨⟨hz.1, h⟩, hz.2⟩)
      fun _ ↦ measurableSet_Icc.prod hT
  refine (hφ.integral_tendsto_of_countably_generated hf).congr fun i ↦ ?_
  rw [Measure.restrict_restrict (measurableSet_Icc.prod hT),
    inter_eq_left.2 (prod_mono Icc_subset_Ici_self subset_rfl)]

/-- **Integrals over a negative half-strip are limits over its truncations.** Let `T` be measurable
and `f` integrable on the half-strip `(-∞, b] × T`. If `a i → -∞` along a countably generated
filter, the integrals of `f` over the rectangles `[a i, b] × T` converge to its integral over the
half-strip. -/
theorem tendsto_setIntegral_Icc_prod_setIntegral_Iic_prod {ι β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure (ℝ × β)} {l : Filter ι}
    [l.IsCountablyGenerated] {a : ι → ℝ} {b : ℝ} (ha : Tendsto a l atBot) {T : Set β}
    (hT : MeasurableSet T) {f : ℝ × β → F} (hf : IntegrableOn f (Iic b ×ˢ T) μ) :
    Tendsto (fun i ↦ ∫ z in Icc (a i) b ×ˢ T, f z ∂μ) l (𝓝 (∫ z in Iic b ×ˢ T, f z ∂μ)) := by
  have hφ : AECover (μ.restrict (Iic b ×ˢ T)) l fun i ↦ Icc (a i) b ×ˢ T :=
    aecover_restrict_of_ae_imp (measurableSet_Iic.prod hT) (ae_of_all _ fun z hz ↦
      (ha.eventually_le_atBot z.1).mono fun _ h ↦ ⟨⟨h, hz.1⟩, hz.2⟩)
      fun _ ↦ measurableSet_Icc.prod hT
  refine (hφ.integral_tendsto_of_countably_generated hf).congr fun i ↦ ?_
  rw [Measure.restrict_restrict (measurableSet_Icc.prod hT),
    inter_eq_left.2 (prod_mono Icc_subset_Iic_self subset_rfl)]

/-- **Integrability over a strip from bounded truncations.** Let `T ⊆ ℝ` be measurable and `f`
nonnegative on the strip `ℝ × T` and integrable on each truncation `[-n, n] × T`. If the integrals
of `f` over the truncations are eventually at most `C`, then `f` is integrable on the strip. -/
theorem integrableOn_univ_prod_of_setIntegral_Icc_prod_le {T : Set ℝ} (hT : MeasurableSet T)
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ∀ z ∈ univ ×ˢ T, 0 ≤ f z)
    (hfi : ∀ n : ℕ, IntegrableOn f (Icc (-(n : ℝ)) n ×ˢ T))
    (hle : ∀ᶠ n : ℕ in atTop, ∫ z in Icc (-(n : ℝ)) n ×ˢ T, f z ≤ C) :
    IntegrableOn f (univ ×ˢ T) := by
  have hS : MeasurableSet (univ ×ˢ T : Set (ℝ × ℝ)) := MeasurableSet.univ.prod hT
  -- The truncations exhaust the strip.
  have hφ : AECover (volume.restrict (univ ×ˢ T)) atTop fun n : ℕ ↦ Icc (-(n : ℝ)) n ×ˢ T :=
    aecover_restrict_of_ae_imp hS (ae_of_all _ fun z hz ↦
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop |z.1|).mono fun _ hn ↦
        ⟨abs_le.1 hn, hz.2⟩) fun _ ↦ measurableSet_Icc.prod hT
  have hres (n : ℕ) : (volume.restrict (univ ×ˢ T)).restrict (Icc (-(n : ℝ)) n ×ˢ T) =
      volume.restrict (Icc (-(n : ℝ)) n ×ˢ T) := by
    rw [Measure.restrict_restrict (measurableSet_Icc.prod hT),
      inter_eq_left.2 (prod_mono (subset_univ _) subset_rfl)]
  refine hφ.integrable_of_integral_bounded_of_nonneg_ae C (fun n ↦ ?_)
    ((ae_restrict_iff' hS).2 (ae_of_all _ hf)) ?_
  · rw [IntegrableOn, hres]
    exact hfi n
  · simpa only [hres] using hle

/-- **Integrability over a half-strip from bounded truncations.** Let `T ⊆ ℝ` be measurable and
`f` nonnegative on the half-strip `[a, ∞) × T` and integrable on each truncation `[a, n] × T`. If
the integrals of `f` over the truncations are eventually at most `C`, then `f` is integrable on the
half-strip, with integral at most `C`. -/
theorem integrableOn_Ici_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le {a : ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ∀ z ∈ Ici a ×ˢ T, 0 ≤ f z)
    (hfi : ∀ n : ℕ, IntegrableOn f (Icc a n ×ˢ T))
    (hle : ∀ᶠ n : ℕ in atTop, ∫ z in Icc a n ×ˢ T, f z ≤ C) :
    IntegrableOn f (Ici a ×ˢ T) ∧ ∫ z in Ici a ×ˢ T, f z ≤ C := by
  have hS : MeasurableSet (Ici a ×ˢ T) := measurableSet_Ici.prod hT
  -- The truncations exhaust the half-strip.
  have hφ : AECover (volume.restrict (Ici a ×ˢ T)) atTop fun n : ℕ ↦ Icc a n ×ˢ T :=
    aecover_restrict_of_ae_imp hS (ae_of_all _ fun z hz ↦
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop z.1).mono fun _ hn ↦ ⟨⟨hz.1, hn⟩, hz.2⟩)
      fun _ ↦ measurableSet_Icc.prod hT
  have hres (n : ℕ) : (volume.restrict (Ici a ×ˢ T)).restrict (Icc a n ×ˢ T) =
      volume.restrict (Icc a n ×ˢ T) := by
    rw [Measure.restrict_restrict (measurableSet_Icc.prod hT),
      inter_eq_left.2 (prod_mono Icc_subset_Ici_self subset_rfl)]
  have hfint : IntegrableOn f (Ici a ×ˢ T) :=
    hφ.integrable_of_integral_bounded_of_nonneg_ae C
      (fun n ↦ by rw [IntegrableOn, hres]; exact hfi n)
      ((ae_restrict_iff' hS).2 (ae_of_all _ hf)) (by simpa only [hres] using hle)
  exact ⟨hfint, le_of_tendsto
    (tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod tendsto_natCast_atTop_atTop hT hfint) hle⟩

/-- **Integral bounds over a strip from its truncations.** Let `T ⊆ ℝ` be measurable, and let `f`
and `g` be nonnegative on the strip `ℝ × T`, with `g` integrable there and `f` integrable on each
truncation `[-n, n] × T`. If `∫_{[-n, n] × T} f ≤ ∫_{[-n, n] × T} g + e n` with errors `e n → 0`,
then `f` is integrable on the strip and `∫_{ℝ × T} f ≤ ∫_{ℝ × T} g`. -/
theorem integrableOn_univ_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le_add {T : Set ℝ}
    (hT : MeasurableSet T) {f g : ℝ × ℝ → ℝ} {e : ℕ → ℝ} (hf : ∀ z ∈ univ ×ˢ T, 0 ≤ f z)
    (hg : ∀ z ∈ univ ×ˢ T, 0 ≤ g z) (hfi : ∀ n : ℕ, IntegrableOn f (Icc (-(n : ℝ)) n ×ˢ T))
    (hgi : IntegrableOn g (univ ×ˢ T)) (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ n : ℕ, ∫ z in Icc (-(n : ℝ)) n ×ˢ T, f z ≤
      (∫ z in Icc (-(n : ℝ)) n ×ˢ T, g z) + e n) :
    IntegrableOn f (univ ×ˢ T) ∧ ∫ z in univ ×ˢ T, f z ≤ ∫ z in univ ×ˢ T, g z := by
  have hn : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  -- The integrals of `g` over the truncations are at most its integral over the strip.
  have hgle (n : ℕ) : ∫ z in Icc (-(n : ℝ)) n ×ˢ T, g z ≤ ∫ z in univ ×ˢ T, g z :=
    setIntegral_mono_set hgi ((ae_restrict_iff' (MeasurableSet.univ.prod hT)).2 (ae_of_all _ hg))
      (Eventually.of_forall (prod_mono (subset_univ _) subset_rfl))
  have hfint : IntegrableOn f (univ ×ˢ T) :=
    integrableOn_univ_prod_of_setIntegral_Icc_prod_le hT (C := (∫ z in univ ×ˢ T, g z) + 1) hf hfi
      ((he.eventually (gt_mem_nhds zero_lt_one)).mono fun n hen ↦
        (hle n).trans (add_le_add (hgle n) hen.le))
  refine ⟨hfint, le_of_tendsto_of_tendsto
    (tendsto_setIntegral_Icc_prod hn tendsto_natCast_atTop_atTop hT hfint) ?_
    (Eventually.of_forall hle)⟩
  simpa using (tendsto_setIntegral_Icc_prod hn tendsto_natCast_atTop_atTop hT hgi).add he

/-- **The preimages of growing balls exhaust the space.** If the radii `r i` tend to infinity along
`l`, the preimages of the balls `closedBall x₀ (r i)` under a continuous map `g` form an
`AECover`: every point eventually lies in them. -/
theorem aecover_preimage_closedBall {α X ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [PseudoMetricSpace X] {μ : Measure α} {l : Filter ι} {g : α → X}
    {x₀ : X} (hg : Continuous g) {r : ι → ℝ} (hr : Tendsto r l atTop) :
    AECover μ l fun i ↦ g ⁻¹' Metric.closedBall x₀ (r i) :=
  ⟨ae_of_all _ fun z ↦ hr.eventually_ge_atTop (dist (g z) x₀),
    fun _ ↦ (Metric.isClosed_closedBall.preimage hg).measurableSet⟩

/-- **Exhausting a space by balls.** If a nonnegative function is integrable on the preimages of
the balls `closedBall x₀ (r i)` under a continuous map `g`, and its integrals over them converge
to `c` as the radii `r i` tend to infinity, then its integral over the whole space is `c`. -/
theorem lintegral_ofReal_eq_of_tendsto_setIntegral_closedBall {α X ι : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [PseudoMetricSpace X]
    {μ : Measure α} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {g : α → X} {x₀ : X}
    (hg : Continuous g) {r : ι → ℝ} (hr : Tendsto r l atTop) {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f)
    (hfi : ∀ i, IntegrableOn f (g ⁻¹' Metric.closedBall x₀ (r i)) μ)
    {c : ℝ} (hc : Tendsto (fun i ↦ ∫ z in g ⁻¹' Metric.closedBall x₀ (r i), f z ∂μ) l (𝓝 c)) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂μ = ENNReal.ofReal c := by
  have hφ : AECover μ l fun i ↦ g ⁻¹' Metric.closedBall x₀ (r i) :=
    aecover_preimage_closedBall hg hr
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hφ.integrable_of_integral_tendsto_of_nonneg_ae c hfi hf hc) hf,
    hφ.integral_eq_of_tendsto_of_nonneg_ae c hf hfi hc]

/-- Affine substitution `y = c + b * x` (`0 < b`) in a Bochner integral over `Ioi a`. -/
theorem integral_comp_add_mul_left_Ioi' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    b • ∫ x in Ioi a, g (c + b * x) = ∫ y in Ioi (c + b * a), g y := by
  rw [integral_comp_mul_left_Ioi' (fun y ↦ g (c + y)) a hb,
    ← (measurePreserving_add_left volume c).setIntegral_preimage_emb (measurableEmbedding_addLeft c)
      g (Ioi (c + b * a)),
    preimage_const_add_Ioi, add_sub_cancel_left]

/-- Translating by `c` moves an integral over a ray:
`∫_{(a, ∞)} f (t + c) dt = ∫_{(a + c, ∞)} f`. -/
theorem integral_comp_add_right_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a c : ℝ) : ∫ t in Ioi a, f (t + c) = ∫ t in Ioi (a + c), f t := by
  rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (measurableEmbedding_addRight c) f (Ioi (a + c)), preimage_add_const_Ioi,
    add_sub_cancel_right]

/-- Translating by `c` moves integrability on a ray: `t ↦ f (t + c)` is integrable on `(a, ∞)`
exactly when `f` is integrable on `(a + c, ∞)`. -/
theorem integrableOn_Ioi_comp_add_right_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a c : ℝ} : IntegrableOn (fun t ↦ f (t + c)) (Ioi a) ↔ IntegrableOn f (Ioi (a + c)) := by
  simpa [preimage_add_const_Ioi, Function.comp_def] using
    (measurePreserving_add_right volume c).integrableOn_comp_preimage
      (measurableEmbedding_addRight c) (f := f) (s := Ioi (a + c))

/-- If `g` fails `LocallyIntegrableOn g (Ici x) μ` for a measure without point masses, then
`∫ t in x..R, g t ∂μ = 0` for all sufficiently large `R` by `intervalIntegral.integral_undef`,
so `fun R ↦ ∫ t in x..R, g t ∂μ` tends to `0`. -/
theorem tendsto_intervalIntegral_zero_of_not_locallyIntegrableOn_Ici {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {μ : Measure ℝ} [NullSingletonClass μ]
    {x : ℝ} (hnot : ¬ LocallyIntegrableOn g (Ici x) μ) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, g t ∂μ) atTop (𝓝 0) := by
  rw [LocallyIntegrableOn] at hnot; push Not at hnot
  obtain ⟨y, hy, hy_not⟩ := hnot
  have hnot_Icc : ¬ IntegrableOn g (Icc x (y + 1)) μ := fun hIcc ↦ hy_not ⟨Icc x (y + 1), by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one y))] with _ h1 h2 using ⟨h1, h2.le⟩, hIcc⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (y + 1)] with R hR
  exact (intervalIntegral.integral_undef fun hInt ↦ hnot_Icc
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [mem_Ici.mp hy])
      eNorm_ne_top).mp hInt).mono_set (Icc_subset_Icc_right hR))).symm

/-- **Bounding an integral over `(c, ∞)` piece by piece.** Split `(c, ∞)` at `c ≤ a ≤ δ`: if `‖φ‖`
is dominated by integrable `g₁`, `g₂`, `g₃` on `(c, a]`, `(a, δ]` and `(δ, ∞)`, then
`‖∫_c^∞ φ‖ ≤ ∫_c^a g₁ + ∫_a^δ g₂ + ∫_δ^∞ g₃`. -/
theorem norm_integral_Ioi_le_of_three_pieces {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → E} {g₁ g₂ g₃ : ℝ → ℝ} {c a δ : ℝ} (hca : c ≤ a) (haδ : a ≤ δ)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi c)))
    (hi₁ : IntegrableOn g₁ (Ioc c a)) (hi₂ : IntegrableOn g₂ (Ioc a δ))
    (hi₃ : IntegrableOn g₃ (Ioi δ)) (hb₁ : ∀ t ∈ Ioc c a, ‖φ t‖ ≤ g₁ t)
    (hb₂ : ∀ t ∈ Ioc a δ, ‖φ t‖ ≤ g₂ t) (hb₃ : ∀ t ∈ Ioi δ, ‖φ t‖ ≤ g₃ t) :
    ‖∫ t in Ioi c, φ t‖ ≤ (∫ t in Ioc c a, g₁ t) + (∫ t in Ioc a δ, g₂ t) + ∫ t in Ioi δ, g₃ t := by
  have hφi {s : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet s) (hsc : s ⊆ Ioi c)
      (hg : IntegrableOn g s volume) (hb : ∀ t ∈ s, ‖φ t‖ ≤ g t) : IntegrableOn φ s :=
    Integrable.mono' hg (hφ.mono_set hsc : AEStronglyMeasurable φ (volume.restrict s))
      ((ae_restrict_iff' hs).mpr (Eventually.of_forall hb))
  have hφ₁ := hφi measurableSet_Ioc Ioc_subset_Ioi_self hi₁ hb₁
  have hφ₂ := hφi measurableSet_Ioc (fun t ht ↦ hca.trans_lt ht.1) hi₂ hb₂
  have hφ₃ := hφi measurableSet_Ioi (Ioi_subset_Ioi (hca.trans haδ)) hi₃ hb₃
  have hn {s : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet s) (hg : IntegrableOn g s volume)
      (hb : ∀ t ∈ s, ‖φ t‖ ≤ g t) : ‖∫ t in s, φ t‖ ≤ ∫ t in s, g t :=
    norm_integral_le_of_norm_le hg ((ae_restrict_iff' hs).mpr (Eventually.of_forall hb))
  rw [← Ioc_union_Ioi_eq_Ioi hca, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hφ₁ (by rw [← Ioc_union_Ioi_eq_Ioi haδ]; exact hφ₂.union hφ₃),
    ← Ioc_union_Ioi_eq_Ioi haδ, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hφ₂ hφ₃, ← add_assoc]
  exact (norm_add₃_le).trans (add_le_add_three (hn measurableSet_Ioc hi₁ hb₁)
    (hn measurableSet_Ioc hi₂ hb₂) (hn measurableSet_Ioi hi₃ hb₃))

section Tails

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {g : ℝ → E}
  {s : Set ℝ}

/-- **Right tails of an integral vanish.** Let `s` be order-connected (an interval). If `g` is
integrable on each tail `(x, ∞) ∩ s` with `x ∈ s`, then `∫_{(x, ∞) ∩ s} g → 0` as `x` tends to
the right end of `s` within `s`. -/
theorem tendsto_setIntegral_Ioi_inter_map_val_atTop (hs : s.OrdConnected)
    (hg : ∀ x ∈ s, IntegrableOn g (Ioi x ∩ s) μ) :
    Tendsto (fun x ↦ ∫ v in Ioi x ∩ s, g v ∂μ) (map ((↑) : s → ℝ) atTop) (𝓝 0) := by
  rcases isEmpty_or_nonempty s with hs0 | hne
  · rw [filter_eq_bot_of_isEmpty (atTop : Filter s), map_bot]
    exact tendsto_bot
  obtain ⟨x₀⟩ := hne
  have h := tendsto_setIntegral_of_antitone (μ := μ) (f := g)
    (s := fun x : s ↦ Ioi (x : ℝ) ∩ s) (fun _ ↦ measurableSet_Ioi.inter hs.measurableSet)
    (fun _ _ hxy ↦ inter_subset_inter_left _ (Ioi_subset_Ioi hxy)) ⟨x₀, hg x₀ x₀.property⟩
  have h0 : ⋂ x : s, Ioi (x : ℝ) ∩ s = ∅ := eq_empty_of_forall_notMem fun v hv ↦ by
    have hv' := mem_iInter.1 hv
    exact lt_irrefl v (hv' ⟨v, (hv' x₀).2⟩).1
  rw [h0, setIntegral_empty] at h
  exact tendsto_map'_iff.2 h

/-- **Left tails of an integral vanish.** Let `s` be order-connected (an interval). If `g` is
integrable on each tail `(-∞, x) ∩ s` with `x ∈ s`, then `∫_{(-∞, x) ∩ s} g → 0` as `x` tends
to the left end of `s` within `s`. -/
theorem tendsto_setIntegral_Iio_inter_map_val_atBot (hs : s.OrdConnected)
    (hg : ∀ x ∈ s, IntegrableOn g (Iio x ∩ s) μ) :
    Tendsto (fun x ↦ ∫ v in Iio x ∩ s, g v ∂μ) (map ((↑) : s → ℝ) atBot) (𝓝 0) := by
  rcases isEmpty_or_nonempty s with hs0 | hne
  · rw [filter_eq_bot_of_isEmpty (atBot : Filter s), map_bot]
    exact tendsto_bot
  obtain ⟨x₀⟩ := hne
  -- the sets `(-∞, x) ∩ s` decrease as `x` decreases, that is along `atTop` of the order dual
  -- `sᵒᵈ`, which is `atBot` of `s` by definition (as in Mathlib's dual lemmas, e.g. `atBot_basis`)
  have h := tendsto_setIntegral_of_antitone (μ := μ) (f := g)
    (s := fun x : sᵒᵈ ↦ Iio ((OrderDual.ofDual x : s) : ℝ) ∩ s)
    (fun _ ↦ measurableSet_Iio.inter hs.measurableSet)
    (fun _ _ hxy ↦ inter_subset_inter_left _ (Iio_subset_Iio hxy))
    ⟨OrderDual.toDual x₀, hg x₀ x₀.property⟩
  have h0 : ⋂ x : sᵒᵈ, Iio ((OrderDual.ofDual x : s) : ℝ) ∩ s = ∅ :=
    eq_empty_of_forall_notMem fun v hv ↦ by
      have hv' := mem_iInter.1 hv
      exact lt_irrefl v (hv' (OrderDual.toDual ⟨v, (hv' (OrderDual.toDual x₀)).2⟩)).1
  rw [h0, setIntegral_empty] at h
  exact tendsto_map'_iff.2 h

end Tails

end TauCeti

/-- **Basepoint shifting for improper interval integrals on `[a, ∞)`.** If `g` is locally
integrable on `[a, ∞)` and its improper integral from `b ≥ a` converges to `L`, then for every
`x ≥ a` its improper integral from `x` converges to `L - ∫ t in b..x, g t ∂μ`. -/
theorem MeasureTheory.LocallyIntegrableOn.tendsto_intervalIntegral_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {μ : Measure ℝ} {a b x : ℝ} {L : E}
    (hg : LocallyIntegrableOn g (Ici a) μ) (hb : a ≤ b) (hx : a ≤ x)
    (hconv : Tendsto (fun R : ℝ ↦ ∫ t in b..R, g t ∂μ) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, g t ∂μ) atTop (𝓝 (L - ∫ t in b..x, g t ∂μ)) := by
  refine (hconv.sub_const (∫ t in b..x, g t ∂μ)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (ordConnected_Ici.uIcc_subset hb hx))
      (hg.intervalIntegrable (ordConnected_Ici.uIcc_subset hx hR)),
    add_sub_cancel_left]

open Filter MeasureTheory Topology Set Metric in
/-- Excising a shrinking closed ball around a point `ξ` with `(μ.restrict Δ) {ξ} = 0` recovers the
set integral over `Δ` as the radius tends to `0⁺`. -/
theorem MeasureTheory.IntegrableOn.tendsto_integral_sdiff_closedBall_nhdsGT {X E : Type*}
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {Δ : Set X} {h : X → E}
    (hh : IntegrableOn h Δ μ) {ξ : X} (hξ : (μ.restrict Δ) {ξ} = 0) :
    Tendsto (fun ε ↦ ∫ z in Δ \ closedBall ξ ε, h z ∂μ) (𝓝[>] 0) (𝓝 (∫ z in Δ, h z ∂μ)) := by
  have hcov : AECover (μ.restrict Δ) (𝓝[>] (0 : ℝ)) (fun ε ↦ (closedBall ξ ε)ᶜ) :=
    ⟨by filter_upwards [compl_mem_ae_iff.mpr hξ] with z hz
        filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hz)] with ε hε
        simpa [mem_closedBall] using hε.2,
     fun _ ↦ isClosed_closedBall.measurableSet.compl⟩
  simpa only [Measure.restrict_restrict isClosed_closedBall.measurableSet.compl,
    Set.inter_comm, ← Set.sdiff_eq] using hcov.integral_tendsto_of_countably_generated hh
