/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero

/-!
# Singular integral operators of weak type `(1, 1)`

Let `T` be a bounded linear operator on `L²(ℝⁿ)`. The **Calderón–Zygmund theorem** says that `T`
is of weak type `(1, 1)` as soon as it satisfies a **cancellation condition**: there is a constant
`B` such that for every closed ball `closedBall y r` and every `b ∈ L²` vanishing off
that ball with integral zero,

`∫_{ℝⁿ \ closedBall y (2r)} ‖T b‖ ≤ B ‖b‖₁`.

The conclusion is that for every `f ∈ L²` and every `t`,

`t · |{‖T f‖ > t}| ≤ (2ⁿ (4 ‖T‖² + 1) + 4 B) ‖f‖₁`
(`ContinuousLinearMap.mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le`). The theorem
is stated more generally with `closedBall y (c r)` in place of the doubled ball, for any dilation
factor `c`, and then gives the constant `4 · 2ⁿ ‖T‖² + cⁿ + 4 B`. Kernels satisfying only
Hörmander's condition in the Euclidean distance give the cancellation condition in the sup distance
with `c = 2 √n`.

The cancellation condition holds for an operator given off the support of `b` by a kernel,
`T b x = ∫ K x y (b y) dy`, satisfying **Hörmander's kernel condition**

`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`
(`TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`). Since `b` has mean zero, `K x y₀`
can be subtracted from the kernel, and for `y` in the ball and `x` outside the doubled ball the
difference `K x y - K x y₀` is controlled by Hörmander's condition. Combining the two gives the
classical form of the theorem (`ContinuousLinearMap.mul_volume_lt_enorm_le_of_hormander`). The
weak-type bound is the endpoint estimate that Marcinkiewicz interpolation against the `L²` bound
turns into `Lᵖ` bounds for `1 < p < 2`.

## The proof

Decompose `f = g + ∑_Q b_Q` at height `t` (`TauCeti.calderonZygmundGood`,
`TauCeti.calderonZygmundBad`). The good part satisfies `‖g‖₂² ≤ 2ⁿ t ‖f‖₁`, so Chebyshev's
inequality and the `L²` bound give `t · |{‖T g‖ > t / 2}| ≤ 4 · 2ⁿ ‖T‖² ‖f‖₁`. Each cube `Q` lies in
the closed sup-norm ball `B_Q` of radius half its side, and the union `Ω` of the dilated balls
`c B_Q` has `t |Ω| ≤ cⁿ ‖f‖₁`. Off `Ω`, the cancellation condition applied to each `b_Q` gives
`∫_{ℝⁿ \ Ω} ‖T b‖ ≤ ∑_Q B ‖b_Q‖₁ ≤ 2 B ‖f‖₁`, where `‖T b‖ ≤ ∑_Q ‖T b_Q‖` almost everywhere because
the `b_Q` sum to `b` in `L²` (`MeasureTheory.Lp.ae_enorm_le_tsum_enorm_of_hasSum`). A last
application of Chebyshev's inequality bounds `t · |{‖T b‖ > t / 2} \ Ω|` by `4 B ‖f‖₁`.

Points of `ℝⁿ` are functions `ι → ℝ`, so distances and balls are taken in the sup norm.

## Main declarations

* `ContinuousLinearMap.mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le`: an
  `L²`-bounded operator satisfying the cancellation condition is of weak type `(1, 1)`.
* `ContinuousLinearMap.mul_measure_half_lt_enorm_le_of_sq_eLpNorm_le`,
  `TauCeti.setLIntegral_compl_iUnion_enorm_le_tsum_of_hasSum` and
  `TauCeti.mul_measure_lt_enorm_le_of_ae_eq_add`: the steps of the proof that hold for any
  measure, Chebyshev's inequality for the image of the good part, the summation of the bounds
  on the images of the bad parts off the enlarged balls, and the split of `{‖T f‖ > t}` along
  `T f = T g + T b`. They are shared with the proof on doubling spaces.
* `TauCeti.setLIntegral_enorm_le_of_hormander`: Hörmander's kernel condition bounds `∫_t ‖h‖` by
  `B ‖b‖₁` if `b` is integrable with integral zero and vanishes off a set `s`, `h` is given by the
  kernel on `t`, and `2 dist y y₀ < dist x y₀` for `y ∈ s` and `x ∈ t`.
* `TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`: Hörmander's kernel condition
  implies the cancellation condition, for an s-finite measure on a pseudometric space and functions
  with values in a complete space.
* `ContinuousLinearMap.setLIntegral_compl_closedBall_enorm_apply_le_of_hormander`: the same for an
  operator on `L²(ℝⁿ)` given off balls by a kernel.
* `ContinuousLinearMap.mul_volume_lt_enorm_le_of_hormander`: an `L²`-bounded operator with a
  kernel satisfying Hörmander's condition is of weak type `(1, 1)`.

## References

* A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals*, Acta Math.
  **88** (1952), 85–139.
* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter II, §2.
* L. Grafakos, *Classical Fourier Analysis*, Section 5.3.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

section Kernel

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Cancellation from Hörmander's kernel condition, for general sets.** Let `μ` be s-finite and
`K` a strongly measurable kernel with values in the operators on a complete space, whose differences
satisfy `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. Let `s` and `t` be
sets with `2 dist y y₀ < dist x y₀` for all `y ∈ s` and `x ∈ t`. If `b` is integrable, vanishes
almost everywhere off `s` and has integral zero, and `h x = ∫ K x y (b y) dy` for almost every
`x ∈ t`, then the integral of `‖h‖` over `t` is at most `B ‖b‖₁`. -/
theorem setLIntegral_enorm_le_of_hormander {K : X → X → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    {b : X → E} (hb : Integrable b μ) {y₀ : X} {s t : Set X}
    (hst : ∀ y ∈ s, ∀ x ∈ t, 2 * dist y y₀ < dist x y₀)
    (hsupp : ∀ᵐ y ∂μ, y ∉ s → b y = 0) (hmean : ∫ y, b y ∂μ = 0) {h : X → F}
    (hrep : ∀ᵐ x ∂μ, x ∈ t → h x = ∫ y, K x y (b y) ∂μ) :
    ∫⁻ x in t, ‖h x‖ₑ ∂μ ≤ B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
  have hKb : AEStronglyMeasurable (fun x ↦ ∫ y, K x y (b y) ∂μ) μ :=
    aestronglyMeasurable_integral_apply hK.aestronglyMeasurable hb.1
  have hKd := hK.sub (hK.comp_measurable (measurable_fst.prodMk (measurable_const (a := y₀))))
  calc ∫⁻ x in t, ‖h x‖ₑ ∂μ ≤ ∫⁻ x in t, ‖∫ y, K x y (b y) ∂μ‖ₑ ∂μ :=
        setLIntegral_mono_ae hKb.restrict.eNorm <| hrep.mono fun x hx hxt ↦ by rw [hx hxt]
    _ ≤ B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
        refine hb.lintegral_eNorm_integral_le_mul_of_integral_eq_zero hmean (L := (K · y₀))
          hKd.aestronglyMeasurable (hsupp.mono fun y hy hby ↦ ?_)
        refine (lintegral_mono_set fun x hx ↦ ?_).trans (hB y y₀)
        exact hst y (of_not_not (mt hy hby)) x hx

/-- **Hörmander's kernel condition implies the cancellation condition.** Let `μ` be s-finite and `K`
a strongly measurable kernel with values in the operators on a complete space, whose differences
satisfy `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. If `b` is
integrable, vanishes almost everywhere off `closedBall y₀ r` and has integral zero, and
`h x = ∫ K x y (b y) dy` for almost every `x` off that ball, then the integral of `‖h‖` off
`closedBall y₀ (2 r)` is at most `B ‖b‖₁`. -/
theorem setLIntegral_compl_closedBall_enorm_le_of_hormander {K : X → X → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    {b : X → E} (hb : Integrable b μ) {y₀ : X} {r : ℝ}
    (hsupp : ∀ᵐ y ∂μ, y ∉ closedBall y₀ r → b y = 0) (hmean : ∫ y, b y ∂μ = 0) {h : X → F}
    (hrep : ∀ᵐ x ∂μ, x ∉ closedBall y₀ r → h x = ∫ y, K x y (b y) ∂μ) :
    ∫⁻ x in (closedBall y₀ (2 * r))ᶜ, ‖h x‖ₑ ∂μ ≤ B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
  refine setLIntegral_enorm_le_of_hormander hK hB hb (y₀ := y₀) (s := closedBall y₀ r)
    (t := (closedBall y₀ (2 * r))ᶜ) (fun y hy x hx ↦ ?_) hsupp hmean
    (hrep.mono fun x hx hx2 ↦ hx fun hxr ↦ hx2 ?_)
  · rw [mem_compl_iff, mem_closedBall, not_le] at hx
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) zero_le_two).trans_lt hx
  · simp only [mem_closedBall] at hxr ⊢
    linarith [dist_nonneg (x := x) (y := y₀)]

end Kernel

section Split

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]

/-- **Splitting the weak-type estimate along `u = v + w`.** If `u = v + w` almost everywhere, then
for every set `Ω` and every height `t`,

`t μ{‖u‖ > t} ≤ t μ{‖v‖ > t / 2} + t μ(Ω) + 2 ∫_{X \ Ω} ‖w‖`.

Where `‖u‖ > t`, either `‖v‖ > t / 2`, or the point lies in `Ω`, or `‖w‖ > t / 2` off `Ω`; the last
set is handled by Chebyshev's inequality. This is the last step of the proof of the
Calderón–Zygmund theorem, with `v` the image of the good part, `w` that of the bad part and `Ω`
the union of the enlarged balls about the stopping cubes. -/
theorem mul_measure_lt_enorm_le_of_ae_eq_add {u v w : X → F} (h : u =ᵐ[μ] v + w)
    (hw : AEStronglyMeasurable w μ) (Ω : Set X) (t : ℝ≥0∞) :
    t * μ {x | t < ‖u x‖ₑ} ≤
      t * μ {x | t / 2 < ‖v x‖ₑ} + t * μ Ω + 2 * ∫⁻ x in Ωᶜ, ‖w x‖ₑ ∂μ := by
  have hsub : {x | t < ‖u x‖ₑ} ≤ᵐ[μ]
      {x | t / 2 < ‖v x‖ₑ} ∪ Ω ∪ ({x | t / 2 < ‖w x‖ₑ} ∩ Ωᶜ) := by
    filter_upwards [h] with x hx hxt
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_or, not_and,
      not_not, not_lt] at hnot hxt
    obtain ⟨⟨hvx, hxΩ⟩, hwx⟩ := hnot
    refine (hxt.trans_le ?_).false
    rw [hx, Pi.add_apply, ← ENNReal.add_halves t]
    exact (eNorm_add_le _ _).trans (add_le_add hvx (not_lt.1 fun h => hxΩ (hwx h)))
  -- Chebyshev's inequality off `Ω`, at height `t / 2`.
  have hcheb : t * μ ({x | t / 2 < ‖w x‖ₑ} ∩ Ωᶜ) ≤ 2 * ∫⁻ x in Ωᶜ, ‖w x‖ₑ ∂μ := by
    have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    nth_rewrite 1 [ht2]
    rw [mul_assoc]
    exact mul_le_mul_right ((mul_le_mul_right ((Measure.le_restrict_apply _ _).trans
      (measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le))) _).trans
        (mul_meas_ge_le_lintegral₀ hw.eNorm.restrict _)) _
  calc t * μ {x | t < ‖u x‖ₑ}
      ≤ t * μ {x | t / 2 < ‖v x‖ₑ} + t * μ Ω + t * μ ({x | t / 2 < ‖w x‖ₑ} ∩ Ωᶜ) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right ((measure_mono_ae hsub).trans <| (measure_union_le _ _).trans <|
          add_le_add_left (measure_union_le _ _) _) _
    _ ≤ _ := add_le_add le_rfl hcheb

/-- **Bounds off sets add up along a sum in `Lᵖ`.** If `v = ∑ q, u q` in `Lᵖ(μ)`, `1 ≤ p`, and
`∫_{X \ S q} ‖u q‖ ≤ c q` for every `q`, then `∫_{X \ ⋃ q, S q} ‖v‖ ≤ ∑ q, c q`. In the proof of
the Calderón–Zygmund theorem, `u q` is the image of the bad part on the stopping cube `q` and
`S q` the enlarged ball about that cube. -/
theorem setLIntegral_compl_iUnion_enorm_le_tsum_of_hasSum {κ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : κ → Lp F p μ} {v : Lp F p μ} (h : HasSum u v) {S : κ → Set X} {c : κ → ℝ≥0∞}
    (hc : ∀ q, ∫⁻ x in (S q)ᶜ, ‖u q x‖ₑ ∂μ ≤ c q) :
    ∫⁻ x in (⋃ q, S q)ᶜ, ‖v x‖ₑ ∂μ ≤ ∑' q, c q := by
  -- A summable family in `Lᵖ` has countable support, so we may sum over it.
  have := h.summable.countable_support.to_subtype
  calc ∫⁻ x in (⋃ q, S q)ᶜ, ‖v x‖ₑ ∂μ
      ≤ ∫⁻ x in (⋃ q, S q)ᶜ, ∑' q : Function.support u, ‖u q x‖ₑ ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae
          (Lp.ae_enorm_le_tsum_enorm_of_hasSum (hasSum_subtype_support.2 h)))
    _ = ∑' q : Function.support u, ∫⁻ x in (⋃ q, S q)ᶜ, ‖u q x‖ₑ ∂μ :=
        lintegral_tsum fun _ => (Lp.aestronglyMeasurable _).eNorm.restrict
    _ ≤ ∑' q : Function.support u, c q := tsum_le_tsum fun q =>
        (lintegral_mono_set (compl_subset_compl.2 (subset_iUnion S q))).trans (hc q)
    _ ≤ ∑' q, c q := tsum_comp_le_tsum_of_injective Subtype.val_injective c

end Split

end TauCeti

namespace ContinuousLinearMap

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

section Chebyshev

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Chebyshev's inequality for the image of an `L²` function with controlled norm.** If
`T` is bounded on `L²(μ)` and `‖g‖₂² ≤ A t I`, then `t μ{‖T g‖ > t / 2} ≤ 4 A ‖T‖² I`. This
handles the good part of the Calderón–Zygmund decomposition at height `t`, whose `L²` norm is
controlled by `t` and `‖f‖₁`. -/
theorem mul_measure_half_lt_enorm_le_of_sq_eLpNorm_le (T : Lp E 2 μ →L[ℝ] Lp F 2 μ)
    {g : X → E} (hg : MemLp g 2 μ) {t A I : ℝ≥0∞} (hgt : eLpNorm g 2 μ ^ 2 ≤ A * t * I) :
    t * μ {x | t / 2 < ‖T (hg.toLp g) x‖ₑ} ≤ 4 * A * ‖T‖ₑ ^ 2 * I := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ∞ with rfl | ht'
  · simp [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
  set u := T (hg.toLp g)
  set V := μ {x | t / 2 < ‖u x‖ₑ}
  have hs : t / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨ht, ENNReal.ofNat_ne_top⟩
  have hs' : t / 2 ≠ ∞ := ENNReal.div_ne_top ht' two_ne_zero
  have hcheb : (t / 2) ^ 2 * V ≤ eLpNorm u 2 μ ^ 2 := by
    have h := mul_meas_ge_le_pow_eLpNorm' (μ := μ) two_ne_zero ENNReal.ofNat_ne_top
      (f := u) (t / 2)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    exact (mul_le_mul_right (measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le)) _).trans h
  have hu : eLpNorm u 2 μ ^ 2 ≤ ‖T‖ₑ ^ 2 * (A * t * I) := by
    rw [← Lp.eNorm_def]
    calc ‖u‖ₑ ^ 2 ≤ (‖T‖ₑ * ‖hg.toLp g‖ₑ) ^ 2 := pow_le_pow_left₀ zero_le (T.le_opENorm _) 2
      _ = ‖T‖ₑ ^ 2 * eLpNorm g 2 μ ^ 2 := by rw [mul_pow, Lp.eNorm_toLp]
      _ ≤ _ := mul_le_mul_right hgt _
  -- With `t = 2 s`, the two bounds read `s² V ≤ ‖T‖² A (2 s) I`; cancel one factor of `s`.
  have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  rw [← ENNReal.mul_le_mul_iff_right hs hs']
  calc t / 2 * (t * V) = 2 * ((t / 2) ^ 2 * V) := by
        nth_rewrite 2 [ht2]
        ring
    _ ≤ 2 * (‖T‖ₑ ^ 2 * (A * t * I)) := mul_le_mul_right (hcheb.trans hu) _
    _ = t / 2 * (4 * A * ‖T‖ₑ ^ 2 * I) := by
        nth_rewrite 1 [ht2]
        ring

end Chebyshev

section WeakType

variable {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
/-- **The weak-type bound on a one-point space.** For empty `ι`, the space `ι → ℝ` is a single
point carrying the Dirac measure, so `t |{‖T f‖ > t}| ≤ ‖T‖ ‖f‖₁` for any bounded operator on
`L²`. -/
theorem mul_volume_lt_enorm_le_of_isEmpty [IsEmpty ι]
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤ ‖T‖ₑ * ∫⁻ x, ‖f x‖ₑ := by
  classical
  let x0 : ι → ℝ := fun i => isEmptyElim i
  have hvol : (volume : Measure (ι → ℝ)) = Measure.dirac x0 := by
    rw [volume_pi, Measure.pi_of_empty]
  have hnormF : ‖T f‖ₑ = ‖T f x0‖ₑ := by
    rw [Lp.eNorm_def]
    have := eLpNorm_dirac ((T f : Lp F 2 volume) : (ι → ℝ) → F) x0 (p := 2) (by norm_num)
    rwa [← hvol] at this
  have hnormE : ‖f‖ₑ = ‖f x0‖ₑ := by
    rw [Lp.eNorm_def]
    have := eLpNorm_dirac ((f : Lp E 2 volume) : (ι → ℝ) → E) x0 (p := 2) (by norm_num)
    rwa [← hvol] at this
  have hint (g : (ι → ℝ) → ℝ≥0∞) : ∫⁻ x, g x = g x0 := by
    have := lintegral_dirac x0 g
    rwa [← hvol] at this
  calc t * volume {x | t < ‖T f x‖ₑ} ≤ t * volume {x | t ≤ ‖T f x‖ₑ} :=
        mul_le_mul' le_rfl (measure_mono (Set.ofPred_subset_ofPred.2 fun x hx => hx.le))
    _ ≤ ∫⁻ x, ‖T f x‖ₑ :=
        mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable (T f)).eNorm t
    _ = ‖T f‖ₑ := by rw [hint, hnormF]
    _ ≤ ‖T‖ₑ * ‖f‖ₑ := T.le_opENorm f
    _ = ‖T‖ₑ * ∫⁻ x, ‖f x‖ₑ := by rw [hint, hnormE]

omit [CompleteSpace E] in
/-- On the one-point space `(ι → ℝ)` for empty `ι`, the sharp bound `t |{‖T f‖ > t}| ≤ ‖T‖ ‖f‖₁`
(`ContinuousLinearMap.mul_volume_lt_enorm_le_of_isEmpty`) is below the weak-type constant of the
Calderón–Zygmund theorem, whatever the coefficient `c` of the kernel term. -/
private theorem mul_volume_lt_enorm_le_of_isEmpty_add [IsEmpty ι]
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (t c : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      (2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2 + 1) + c) * ∫⁻ x, ‖f x‖ₑ := by
  have h : ‖T‖ₑ ≤ 2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2 + 1) + c := by
    rw [Fintype.card_eq_zero, pow_zero, one_mul]
    refine le_trans ?_ le_self_add
    rcases le_total ‖T‖ₑ 1 with h | h
    · exact h.trans le_add_self
    · calc ‖T‖ₑ ≤ ‖T‖ₑ * ‖T‖ₑ := le_mul_of_one_le_right zero_le h
        _ = ‖T‖ₑ ^ 2 := (sq _).symm
        _ ≤ 4 * ‖T‖ₑ ^ 2 := le_mul_of_one_le_left zero_le (by norm_num)
        _ ≤ _ := le_self_add
  exact (mul_volume_lt_enorm_le_of_isEmpty T f t).trans (by gcongr)

omit [CompleteSpace E] in
/-- Off the balls `c B_Q` around the Calderón–Zygmund cubes `Q`, the cancellation condition with
dilation factor `c` bounds the image of the sum of the bad parts in `L¹` by `2 B ‖f‖₁`. -/
private theorem setLIntegral_compl_enorm_calderonZygmundBad_le
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    {B : ℝ≥0∞} {c : ℝ}
    (hT : ∀ (b : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) → ∫ x, b x = 0 →
        ∫⁻ x in (closedBall y (c * r))ᶜ, ‖T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ)
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0)
    (ht' : t ≠ ∞) :
    ∫⁻ x in (⋃ q ∈ calderonZygmundCubes (‖f ·‖ₑ) t,
        closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2)))ᶜ,
        ‖T (((Lp.memLp f).sub (memLp_two_calderonZygmundGood hf ht ht')).toLp _) x‖ₑ ≤
      2 * B * ∫⁻ x, ‖f x‖ₑ := by
  set 𝒬 := calderonZygmundCubes (‖f ·‖ₑ) t
  set Ω := ⋃ q ∈ 𝒬, closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2))
  set b : 𝒬 → Lp E 2 (volume : Measure (ι → ℝ)) := fun q =>
    (memLp_calderonZygmundBad (Lp.memLp f) q.val).toLp _
  -- Each bad part vanishes off the ball around its cube and has integral zero.
  have hb (q : 𝒬) : ∫⁻ x in (closedBall (fun i => ((q.val.2 i : ℝ) + 2⁻¹) * 2 ^ q.val.1)
      (c * (2 ^ q.val.1 / 2)))ᶜ, ‖T (b q) x‖ₑ ≤
        B * (2 * ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖f x‖ₑ) := by
    have hcoe := (memLp_calderonZygmundBad (Lp.memLp f) q.val).coeFn_toLp
    refine (hT (b q) _ _ ?_ ?_).trans (mul_le_mul_right ?_ _)
    · filter_upwards [hcoe] with x hx hxb
      rw [hx]
      exact calderonZygmundBad_of_notMem fun hxc => hxb (dyadicCube_subset_closedBall _ _ hxc)
    · rw [integral_congr_ae hcoe, integral_calderonZygmundBad]
    · rw [lintegral_congr_ae (hcoe.mono fun x hx => congrArg eNorm hx)]
      exact lintegral_enorm_calderonZygmundBad_le _ _
  rw [show Ω = _ from biUnion_eq_iUnion _ _]
  calc ∫⁻ x in (⋃ q : 𝒬, closedBall (fun i => ((q.val.2 i : ℝ) + 2⁻¹) * 2 ^ q.val.1)
        (c * (2 ^ q.val.1 / 2)))ᶜ,
        ‖T (((Lp.memLp f).sub (memLp_two_calderonZygmundGood hf ht ht')).toLp _) x‖ₑ
      ≤ ∑' q : 𝒬, B * (2 * ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖f x‖ₑ) :=
        setLIntegral_compl_iUnion_enorm_le_tsum_of_hasSum (T.hasSum <|
          hasSum_toLp_calderonZygmundBad ENNReal.ofNat_ne_top (Lp.memLp f)
            (memLp_two_calderonZygmundGood hf ht ht')) hb
    _ = 2 * B * ∫⁻ x in ⋃ q ∈ 𝒬, dyadicCube q.1 q.2, ‖f x‖ₑ := by
        rw [lintegral_biUnion (to_countable _) (fun q _ => measurableSet_dyadicCube q.1 q.2)
          pairwiseDisjoint_calderonZygmundCubes, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun q => by ring
    _ ≤ 2 * B * ∫⁻ x, ‖f x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

omit [CompleteSpace E] in
/-- **The Calderón–Zygmund theorem**, weak type `(1, 1)`. Let `T` be a bounded linear operator on
`L²(ℝⁿ)` satisfying the cancellation condition with dilation factor `c`: for every `b ∈ L²`
vanishing off a closed ball `closedBall y r` with integral zero,
`∫_{ℝⁿ \ closedBall y (c r)} ‖T b‖ ≤ B ‖b‖₁`. Then for every `f ∈ L²` and every `t`,

`t · |{‖T f‖ > t}| ≤ (4 · 2ⁿ ‖T‖² + cⁿ + 4 B) ‖f‖₁`,

where `cⁿ` is `ENNReal.ofReal c ^ n`, which is `0` for `c < 0` when `n > 0` and is always `1` when
`n = 0`. The classical factor is
`c = 2`, for which the constant is `2ⁿ (4 ‖T‖² + 1) + 4 B`. A larger factor makes the cancellation
condition weaker; it is needed when the condition comes from a kernel estimate in a distance other
than the sup distance. The bound is vacuous unless `f` is also integrable. -/
theorem mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    {B : ℝ≥0∞} {c : ℝ}
    (hT : ∀ (b : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) → ∫ x, b x = 0 →
        ∫⁻ x in (closedBall y (c * r))ᶜ, ‖T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ)
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      (2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2) + ENNReal.ofReal c ^ Fintype.card ι + 4 * B) *
        ∫⁻ x, ‖f x‖ₑ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h := mul_volume_lt_enorm_le_of_isEmpty_add T f t (4 * B)
    simpa [Fintype.card_eq_zero, add_assoc] using h
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ) ∞ with hI | hI
  · have hT0' : ‖T‖ₑ ≠ 0 := by simpa [eNorm_eq_nnNorm] using hT0
    rw [hI, ENNReal.mul_top (by simp [hT0'])]
    exact le_top
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ∞ with rfl | ht'
  · simp
  have hf : Integrable f := ⟨Lp.aestronglyMeasurable f, hasFiniteIntegral_iff_eNorm.2 hI.lt_top⟩
  have hg := memLp_two_calderonZygmundGood hf ht ht'
  set g := hg.toLp _
  set b := ((Lp.memLp f).sub hg).toLp _
  set Ω := ⋃ q ∈ calderonZygmundCubes (‖f ·‖ₑ) t,
    closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2))
  have hfgb : f = g + b := eq_add_of_sub_eq' <| by
    rw [← Lp.toLp_coeFn f (Lp.memLp f)]
    exact (MemLp.toLp_sub _ _).symm
  calc t * volume {x | t < ‖T f x‖ₑ}
      ≤ t * volume {x | t / 2 < ‖T g x‖ₑ} + t * volume Ω + 2 * ∫⁻ x in Ωᶜ, ‖T b x‖ₑ :=
        mul_measure_lt_enorm_le_of_ae_eq_add (by rw [hfgb, map_add]; exact Lp.coeFn_add _ _)
          (Lp.aestronglyMeasurable _) Ω t
    _ ≤ 4 * 2 ^ Fintype.card ι * ‖T‖ₑ ^ 2 * (∫⁻ x, ‖f x‖ₑ) +
          ENNReal.ofReal c ^ Fintype.card ι * (∫⁻ x, ‖f x‖ₑ) + 2 * (2 * B * ∫⁻ x, ‖f x‖ₑ) :=
        add_le_add (add_le_add (T.mul_measure_half_lt_enorm_le_of_sq_eLpNorm_le hg
          (sq_eLpNorm_calderonZygmundGood_le hf ht))
          (mul_volume_biUnion_closedBall_calderonZygmundCubes_le (g := fun x => ‖f x‖ₑ) c))
          (mul_le_mul_right (setLIntegral_compl_enorm_calderonZygmundBad_le T hT f hf ht ht') _)
    _ = (2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2) + ENNReal.ofReal c ^ Fintype.card ι + 4 * B) *
          ∫⁻ x, ‖f x‖ₑ := by ring

/-- An operator on `L²(ℝⁿ)` given off balls by a kernel satisfying Hörmander's condition satisfies
the cancellation condition: if `T b x = ∫ K x y (b y) dy` for almost every `x` off any closed ball
outside which `b` vanishes, and `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`,
`y'`, then `∫_{ℝⁿ \ closedBall y (2r)} ‖T b‖ ≤ B ‖b‖₁` for every `b ∈ L²` vanishing off
`closedBall y r` with integral zero. -/
theorem setLIntegral_compl_closedBall_enorm_apply_le_of_hormander
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    {K : (ι → ℝ) → (ι → ℝ) → E →L[ℝ] F} (hK : StronglyMeasurable (Function.uncurry K))
    {B : ℝ≥0∞} (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B)
    (hrep : ∀ (b : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y r → T b x = ∫ z, K x z (b z))
    (b : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ)
    (hsupp : ∀ᵐ x, x ∉ closedBall y r → b x = 0) (hmean : ∫ x, b x = 0) :
    ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ := by
  -- A function in `L²` vanishing off a ball is integrable.
  have hb : Integrable b :=
    (Lp.memLp b).integrable_of_ae_notMem_eq_zero one_le_two measure_closedBall_lt_top.ne hsupp
  exact setLIntegral_compl_closedBall_enorm_le_of_hormander hK hB hb hsupp hmean
    (hrep b y r hsupp)

/-- **The Calderón–Zygmund theorem** for an operator given by a kernel. Let `T` be a bounded linear
operator on `L²(ℝⁿ)` such that `T b x = ∫ K x y (b y) dy` for almost every `x` off any closed ball
outside which `b` vanishes, where the kernel `K` satisfies Hörmander's condition
`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. Then for every `f ∈ L²` and
every `t`,

`t · |{‖T f‖ > t}| ≤ (2ⁿ (4 ‖T‖² + 1) + 4 B) ‖f‖₁`. -/
theorem mul_volume_lt_enorm_le_of_hormander
    (T : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)))
    {K : (ι → ℝ) → (ι → ℝ) → E →L[ℝ] F} (hK : StronglyMeasurable (Function.uncurry K))
    {B : ℝ≥0∞} (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B)
    (hrep : ∀ (b : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y r → T b x = ∫ z, K x z (b z))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      (2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2 + 1) + 4 * B) * ∫⁻ x, ‖f x‖ₑ :=
  (mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le T
    (setLIntegral_compl_closedBall_enorm_apply_le_of_hormander T hK hB hrep) f t).trans_eq
      (by rw [ENNReal.ofReal_ofNat]; ring)

end WeakType

end ContinuousLinearMap
