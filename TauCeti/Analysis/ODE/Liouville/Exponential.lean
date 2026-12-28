/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.ODE.Liouville.Green
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.SecondOrder.Linear
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential asymptotics of perturbed constant-coefficient equations

Let `k ≠ 0` be complex and let `g` be continuous and integrable on the tails `(x, ∞)` of a ray
`(a, ∞)`. Then the equation `v'' = (k² + g) v` has a solution, `C²` on a ray `(b, ∞)` with
`b ≥ a`, such that `exp (k x) v(x) → 1` as `x → ∞`: the integrable perturbation `g` does not change
the leading behaviour `exp (-k x)` of a solution of `v'' = k² v`.

## Main results

* `TauCeti.exists_solution_tendsto_exp_mul`: the solution with `exp (k x) v(x) → 1`.

## Implementation notes

For `0 ≤ re k` the solution is `v = exp (-k x) (1 + ε)` on all of `(a, ∞)`, where `ε` solves the
Volterra integral equation

  `ε(x) = ∫ₓ^∞ (exp (2k (x - t)) - 1) / 2 · Φ(t) (1 + ε(t)) dt`, `Φ = -g / k`,

whose kernel is bounded by `1`; `TauCeti.exists_volterra_solution_exp_sub_one` gives `ε` with
`|ε(x)| ≤ exp (∫ₓ^∞ |Φ|) - 1 → 0`. Splitting the kernel writes `v` by variation of parameters as
`exp (-k x) (1 - T / 2) + exp (k x) I / 2` with tail integrals `T` and `I`, which is
differentiated twice directly, as in the proof of the Liouville–Green theorem
`TauCeti.exists_liouvilleGreen_atTop`. For `re k < 0` the solution `u` for `-k`, with
`exp (-k x) u(x) → 1`, is recessive, and reduction of order gives the dominant solution
`v = -2k u ∫_b^x u⁻²`, whose normalization follows from dominated convergence.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §2, and Chapter 7, §2.
* The statement and the reduction of order are adapted from B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMFMathlib/Analysis/ODE/ExponentialAsymptotics.lean` (`ODE.exists_solution_tendsto_exp_mul`);
  the case `0 ≤ re k` is proved here with Tau Ceti's Volterra theorem instead of the source's
  Liouville–Green integral equation.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace TauCeti

namespace ExponentialAsymptotics

variable {a : ℝ} {k : ℂ} {g : ℝ → ℂ}

/-! ### The case `0 ≤ re k` -/

/-- The kernel for phase `2k x` has norm at most one for `x ≤ v` and `0 ≤ re k`. -/
private lemma norm_kernel_le (hk : 0 ≤ k.re) {x v : ℝ} (hxv : x ≤ v) :
    ‖(Complex.exp (2 * k * x - 2 * k * v) - 1) / 2‖ ≤ 1 := by
  have h := Complex.norm_exp_neg_mul_ofReal_le_one (w := 2 * k) (by simpa using hk)
    (sub_nonneg.mpr hxv)
  rw [Complex.ofReal_sub, neg_mul, mul_sub, neg_sub] at h
  rw [norm_div, Complex.norm_two, div_le_one two_pos]
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

/-- **Variation of parameters.** Let `T` and `I` have derivatives `-G` and `-exp (-2k x) G` at `x`,
where `G = -(g / k) (1 + ε)` and `ε = exp (2k x) I / 2 - T / 2` at `x`. Then
`W = exp (-k x) (1 - T / 2) + exp (k x) I / 2` has derivative
`W' = -k exp (-k x) (1 - T / 2) + k exp (k x) I / 2` at `x`, and `W'` has derivative
`(k² + g) W` at `x`. -/
private lemma hasDerivAt_variationOfParameters (hk : k ≠ 0) {G ε T I : ℝ → ℂ} {x : ℝ} {gx : ℂ}
    (hG : G x = -(gx / k) * (1 + ε x)) (hT : HasDerivAt T (-G x) x)
    (hI : HasDerivAt I (-(Complex.exp (-(2 * k * x)) * G x)) x)
    (hε : ε x = Complex.exp (2 * k * x) / 2 * I x - T x / 2) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(k * t)) * (1 - T t / 2) +
        Complex.exp (k * t) * I t / 2)
      (-k * Complex.exp (-(k * x)) * (1 - T x / 2) + k * Complex.exp (k * x) * I x / 2) x ∧
    HasDerivAt (fun t : ℝ ↦ -k * Complex.exp (-(k * t)) * (1 - T t / 2) +
        k * Complex.exp (k * t) * I t / 2)
      ((k ^ 2 + gx) * (Complex.exp (-(k * x)) * (1 - T x / 2) +
        Complex.exp (k * x) * I x / 2)) x := by
  have hm : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(k * t))) (-k * Complex.exp (-(k * x))) x := by
    simpa only [neg_mul] using Complex.hasDerivAt_exp_mul_ofReal (-k) x
  have hp := Complex.hasDerivAt_exp_mul_ofReal k x
  have hT2 := (hT.div_const 2).const_sub 1
  have c : Complex.exp (-(k * x)) * Complex.exp (2 * k * x) = Complex.exp (k * x) := by
    rw [← Complex.exp_add]; ring_nf
  have d : Complex.exp (k * x) * Complex.exp (-(2 * k * x)) = Complex.exp (-(k * x)) := by
    rw [← Complex.exp_add]; ring_nf
  have hkg : k * (gx / k) = gx := mul_div_cancel₀ _ hk
  refine ⟨?_, ?_⟩
  · convert (hm.mul hT2).add ((hp.mul hI).div_const 2) using 1
    linear_combination (G x / 2) * d
  · convert ((hm.const_mul (-k)).mul hT2).add (((hp.const_mul k).mul hI).div_const 2) using 1
    linear_combination (k * Complex.exp (-(k * x))) * hG -
      (Complex.exp (-(k * x)) * (1 + ε x)) * hkg - (gx * Complex.exp (-(k * x))) * hε -
      (gx * I x / 2) * c + (k * G x / 2) * d

/-- **The solution for `0 ≤ re k`.** If `0 ≤ re k`, `k ≠ 0`, and `g` is continuous and integrable
on the tails of `(a, ∞)`, then `v'' = (k² + g) v` has a solution on `(a, ∞)` with
`‖exp (k x) v(x) - 1‖ ≤ exp (∫ₓ^∞ ‖g‖ / ‖k‖) - 1`, so that `exp (k x) v(x) → 1`. -/
lemma exists_solution_tendsto_exp_mul_of_nonneg_re (hk : k ≠ 0) (hkr : 0 ≤ k.re)
    (hgc : ContinuousOn g (Ioi a))
    (hgi : ∀ x ∈ Ioi a, IntegrableOn g (Ioi x)) :
    ∃ v v' : ℝ → ℂ, (∀ x ∈ Ioi a, HasDerivAt v (v' x) x ∧
      HasDerivAt v' ((k ^ 2 + g x) * v x) x) ∧
      (∀ x ∈ Ioi a, ‖Complex.exp (k * x) * v x - 1‖ ≤
        Real.exp (∫ t in Ioi x, ‖g t‖ / ‖k‖) - 1) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (k * x) * v x) atTop (𝓝 1) := by
  set Φ : ℝ → ℂ := fun t ↦ -(g t / k)
  have hΦc : ContinuousOn Φ (Ioi a) := (hgc.div_const k).neg
  have hΦi (x : ℝ) (hx : x ∈ Ioi a) : IntegrableOn Φ (Ioi x) := ((hgi x hx).div_const k).neg
  have hΦn (t : ℝ) : ‖Φ t‖ = ‖g t‖ / ‖k‖ := by rw [norm_neg, norm_div]
  obtain ⟨ε, hεc, hεle, hint⟩ := exists_liouvilleGreen_volterra
    (ζ := fun v ↦ 2 * k * v) (Q := 1) (by fun_prop)
    ((Complex.antitone_norm_exp_neg_mul_ofReal (w := 2 * k) (by simpa using hkr)).antitoneOn _)
    zero_le_one (fun _ _ _ hv ↦ norm_kernel_le hkr (le_of_lt hv)) hΦi
  simp only [one_mul, hΦn] at hεle
  set G : ℝ → ℂ := fun t ↦ Φ t * (1 + ε t)
  set T : ℝ → ℂ := fun t ↦ ∫ v in Ioi t, G v
  set I : ℝ → ℂ := fun t ↦ ∫ v in Ioi t, Complex.exp (-(2 * k * v)) * G v
  have hGc : ContinuousOn G (Ioi a) := hΦc.mul (continuousOn_const.add hεc)
  have hEc : ContinuousOn (fun v : ℝ ↦ Complex.exp (-(2 * k * v)) * G v) (Ioi a) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (-(2 * k * v))).continuousOn.mul hGc
  -- Splitting the kernel: `ε = exp (2k x) I / 2 - T / 2`.
  have hdec (x : ℝ) (hx : x ∈ Ioi a) : ε x = Complex.exp (2 * k * x) / 2 * I x - T x / 2 := by
    exact (hint x hx).2.2
  -- `exp (k x) W(x) = 1 + ε(x)`.
  have hW (x : ℝ) (hx : x ∈ Ioi a) : Complex.exp (k * x) * (Complex.exp (-(k * x)) *
      (1 - T x / 2) + Complex.exp (k * x) * I x / 2) - 1 = ε x := by
    have e1 : Complex.exp (k * x) * Complex.exp (-(k * x)) = 1 := by
      rw [← Complex.exp_add]; simp
    have e2 : Complex.exp (k * x) * Complex.exp (k * x) = Complex.exp (2 * k * x) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hdec x hx]
    linear_combination (1 - T x / 2) * e1 + (I x / 2) * e2
  have hGx (x : ℝ) : G x = -(g x / k) * (1 + ε x) := by simp [G, Φ]
  refine ⟨fun t ↦ Complex.exp (-(k * t)) * (1 - T t / 2) + Complex.exp (k * t) * I t / 2,
    fun t ↦ -k * Complex.exp (-(k * t)) * (1 - T t / 2) + k * Complex.exp (k * t) * I t / 2,
    fun x hx ↦ hasDerivAt_variationOfParameters (gx := g x) hk (hGx x)
      (hasDerivAt_integral_Ioi_of_continuousOn (fun y hy ↦ (hint y hy).1) hGc hx)
      (hasDerivAt_integral_Ioi_of_continuousOn (fun y hy ↦ (hint y hy).2.1) hEc hx) (hdec x hx),
    fun x hx ↦ hW x hx ▸ hεle x hx, ?_⟩
  -- The bound `exp (∫ₓ^∞ ‖g‖ / ‖k‖) - 1` tends to `0`.
  have hV : Tendsto (fun x : ℝ ↦ Real.exp (∫ t in Ioi x, ‖g t‖ / ‖k‖) - 1) atTop (𝓝 0) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp
      (tendsto_integral_Ioi_zero tendsto_id)).sub_const 1
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ hV)
  filter_upwards [eventually_gt_atTop a] with x hx
  exact hW x hx ▸ hεle x hx

/-! ### The case `re k < 0`: reduction of order -/

/-- The weighted primitive `exp (-2k x) ∫_b^x u⁻²` as an integral over `(0, ∞)` against the
decaying exponential `exp (-2k t)`, with `A(t) = (exp (k t) u(t))⁻²` extended by `0` below `b`. -/
private lemma integral_weighted_indicator_eq {b x : ℝ} (hx : b < x) (u : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * k) * t) *
        (Ici b).indicator (fun t : ℝ ↦ ((Complex.exp (k * t) * u t) ^ 2)⁻¹) (x - t) =
      Complex.exp (-(2 * k) * x) * ∫ t in b..x, (u t ^ 2)⁻¹ := by
  set E : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * k) * t)
  set A : ℝ → ℂ := fun t ↦ ((Complex.exp (k * t) * u t) ^ 2)⁻¹
  have hi : (fun t ↦ E t * (Ici b).indicator A (x - t)) =
      (Iic (x - b)).indicator (fun t ↦ E t * A (x - t)) := by
    funext t
    rw [← indicator_comp_right (fun t ↦ x - t), preimage_const_sub_Ici,
      ← indicator_mul_right]
    rfl
  rw [hi, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.le)]
  have hsub := intervalIntegral.integral_comp_sub_left (fun y ↦ E (x - y) * A y)
    (a := 0) (b := x - b) x
  simp only [sub_sub_cancel, sub_zero] at hsub
  rw [hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hfactor : E (x - y) * (Complex.exp (k * y) ^ 2)⁻¹ = E x := by
    simp only [E, ← Complex.exp_natCast_mul, ← Complex.exp_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [A, mul_pow, mul_inv_rev]
  linear_combination ((u y ^ 2)⁻¹) * hfactor

/-- Suppose `0 < re k`, `u` is measurable on `[b, ∞)` and `(exp (k t) u(t))⁻²` is bounded
there. If `exp (k t) u(t) → 1`, the weighted primitive
`exp (-2k x) ∫_b^x u⁻²` tends to `(2k)⁻¹`. -/
lemma tendsto_weighted_primitive {b : ℝ} (hk : 0 < k.re) {u : ℝ → ℂ} {M : ℝ}
    (hum : Measurable ((Ici b).domRestrict u))
    (hb : ∀ t ≥ b, ‖((Complex.exp (k * t) * u t) ^ 2)⁻¹‖ ≤ M)
    (ha : Tendsto (fun t : ℝ ↦ Complex.exp (k * t) * u t) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-(2 * k) * x) * ∫ t in b..x, (u t ^ 2)⁻¹)
      atTop (𝓝 (2 * k)⁻¹) := by
  set A : ℝ → ℂ := fun t ↦ ((Complex.exp (k * t) * u t) ^ 2)⁻¹
  set F : ℝ → ℂ := (Ici b).indicator A
  set E : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * k) * t)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb b le_rfl)
  have hFm : Measurable F := by
    apply measurable_of_restrict_of_restrict_compl measurableSet_Ici
    · have h : (Ici b).domRestrict F = (Ici b).domRestrict A :=
        funext fun t ↦ indicator_of_mem t.property A
      rw [h]
      exact ((Measurable.mul (by fun_prop : Measurable fun t : Ici b ↦
        Complex.exp (k * (t : ℝ))) hum).pow_const 2).inv
    · have h : (Ici b)ᶜ.domRestrict F = fun _ ↦ 0 :=
        funext fun t ↦ indicator_of_notMem t.property A
      rw [h]
      exact measurable_const
  have hFa : Tendsto F atTop (𝓝 1) := by
    have hlim : Tendsto A atTop (𝓝 1) := by simpa [A] using (ha.pow 2).inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [Ici_mem_atTop b] with t ht using (indicator_of_mem ht A).symm
  have hFn (t : ℝ) : ‖F t‖ ≤ M := by
    by_cases ht : t ∈ Ici b
    · simpa [F, ht, A] using hb t ht
    · simpa [F, ht] using hM
  have hk' : (-(2 * k)).re < 0 := by simp; linarith
  have hE := integrableOn_exp_mul_complex_Ioi hk' 0
  have hlim : Tendsto (fun x : ℝ ↦ ∫ t in Ioi 0, E t * F (x - t))
      atTop (𝓝 (∫ t in Ioi 0, E t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖E t‖ * M)
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      (hE.norm.mul_const _) (Eventually.of_forall fun t ↦ ?_)
    · exact (Measurable.mul (by fun_prop : Measurable E)
        (hFm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hFn _) (norm_nonneg _)
    · simpa [sub_eq_add_neg] using
        (hFa.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).const_mul (E t)
  have hvalue : (∫ t in Ioi 0, E t) = (2 * k)⁻¹ := by
    simpa [E, div_eq_mul_inv] using integral_exp_mul_complex_Ioi hk' 0
  rw [hvalue] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop b] with x hx
  exact integral_weighted_indicator_eq hx u

/-- **Reduction of order.** If `0 < re k` and `u` solves `u'' = (k² + g) u` on `(a, ∞)` with
`exp (k x) u(x) → 1`, then for some `b > a` the function `w = 2k u ∫_b^x u⁻²` solves the same
equation on `(b, ∞)`, with derivative `2k (u' ∫_b^x u⁻² + u⁻¹)`, and `exp (-k x) w(x) → 1`. -/
lemma exists_dominant (hk : 0 < k.re) {u u' : ℝ → ℂ}
    (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x ∧ HasDerivAt u' ((k ^ 2 + g x) * u x) x)
    (ha : Tendsto (fun x : ℝ ↦ Complex.exp (k * x) * u x) atTop (𝓝 1)) :
    ∃ b > a, (∀ x ∈ Ioi b,
      HasDerivAt (fun x ↦ 2 * k * (u x * ∫ t in b..x, (u t ^ 2)⁻¹))
        (2 * k * (u' x * (∫ t in b..x, (u t ^ 2)⁻¹) + (u x)⁻¹)) x ∧
      HasDerivAt (fun x ↦ 2 * k * (u' x * (∫ t in b..x, (u t ^ 2)⁻¹) + (u x)⁻¹))
        ((k ^ 2 + g x) * (2 * k * (u x * ∫ t in b..x, (u t ^ 2)⁻¹))) x) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (-k * x) * (2 * k * (u x * ∫ t in b..x, (u t ^ 2)⁻¹)))
        atTop (𝓝 1) := by
  have hn : ∀ᶠ t : ℝ in atTop, Complex.exp (k * t) * u t ≠ 0 := ha.eventually_ne one_ne_zero
  have hb : ∀ᶠ t : ℝ in atTop, ‖((Complex.exp (k * t) * u t) ^ 2)⁻¹‖ ≤ 2 := by
    have ht : Tendsto (fun t : ℝ ↦ ‖((Complex.exp (k * t) * u t) ^ 2)⁻¹‖) atTop (𝓝 1) := by
      simpa using ((ha.pow 2).inv₀ (by norm_num)).norm
    exact (ht.eventually_lt_const (by norm_num)).mono fun _ h ↦ h.le
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hn.and (hb.and (eventually_gt_atTop a)))
  have hb2 := (hb b le_rfl).2.2
  have h0 (x : ℝ) (hx : b ≤ x) : u x ≠ 0 := right_ne_zero_of_mul (hb x hx).1
  set J : ℝ → ℂ := fun x ↦ ∫ t in b..x, (u t ^ 2)⁻¹
  have huc : ContinuousOn u (Ici b) := fun x hx ↦
    (hu x (mem_Ioi.2 (hb2.trans_le hx))).1.continuousAt.continuousWithinAt
  have hcc : ContinuousOn (fun x ↦ (u x ^ 2)⁻¹) (Ici b) :=
    (huc.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (h0 x hx)
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  refine ⟨b, hb2, fun x hx ↦ ?_, ?_⟩
  · have h := hu x (mem_Ioi.2 (hb2.trans hx))
    have hne := h0 x (le_of_lt hx)
    -- `J' = u⁻²` at `x > b`, by the fundamental theorem of calculus.
    have hsub : uIcc b x ⊆ Ici b := by
      rw [uIcc_of_le (le_of_lt hx)]
      exact Icc_subset_Ici_self
    have hJ : HasDerivAt J ((u x ^ 2)⁻¹) x :=
      hcc.hasDerivAt_primitive (Ici_mem_nhds hx) hsub
    have hinv : u x * (u x ^ 2)⁻¹ = (u x)⁻¹ := by field_simp
    refine ⟨((h.1.mul hJ).const_mul _).congr_deriv ?_,
      (((h.2.mul hJ).add (h.1.inv hne)).const_mul _).congr_deriv ?_⟩
    · rw [hinv]
    · rw [div_eq_mul_inv]
      ring
  · have hw := tendsto_weighted_primitive hk (M := 2) huc.domRestrict.measurable
      (fun x hx ↦ (hb x hx).2.1) ha
    have h := (ha.mul hw).const_mul (2 * k)
    rw [show 2 * k * (1 * (2 * k)⁻¹) = 1 by field_simp] at h
    refine h.congr fun x ↦ ?_
    have he : Complex.exp (k * x) * Complex.exp (-(2 * k) * x) = Complex.exp (-k * x) := by
      rw [← Complex.exp_add]; ring_nf
    rw [← he]
    ring

/-! ### The general case -/

end ExponentialAsymptotics

open ExponentialAsymptotics

variable {a : ℝ} {k : ℂ} {g : ℝ → ℂ}

/-- **Exponential normalization at infinity.** Let `k ≠ 0` be complex and let `g` be continuous
on `(a, ∞)` and integrable on `(x, ∞)` for every `x > a`. Then the equation `v'' = (k² + g) v`
has a solution `v`, `C²` on a ray `(b, ∞)` with `b ≥ a`, such that `exp (k x) v(x) → 1` as
`x → ∞`. For `0 ≤ re k` one may take `b = a`. -/
theorem exists_solution_tendsto_exp_mul (hk : k ≠ 0)
    (hgc : ContinuousOn g (Ioi a))
    (hgi : ∀ x ∈ Ioi a, IntegrableOn g (Ioi x)) :
    ∃ b ≥ a, (0 ≤ k.re → b = a) ∧ ∃ v : ℝ → ℂ, ContDiffOn ℝ 2 v (Ioi b) ∧
      (∀ x ∈ Ioi b, iteratedDeriv 2 v x = (k ^ 2 + g x) * v x) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (k * x) * v x) atTop (𝓝 1) := by
  obtain ⟨b, hba, heq, v, v', hv, hlim⟩ :
      ∃ b ≥ a, (0 ≤ k.re → b = a) ∧ ∃ v v' : ℝ → ℂ,
      (∀ x ∈ Ioi b, HasDerivAt v (v' x) x ∧ HasDerivAt v' ((k ^ 2 + g x) * v x) x) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (k * x) * v x) atTop (𝓝 1) := by
    rcases le_or_gt 0 k.re with hkr | hkr
    · obtain ⟨v, v', hv, -, hlim⟩ :=
        exists_solution_tendsto_exp_mul_of_nonneg_re hk hkr hgc hgi
      exact ⟨a, le_rfl, fun _ ↦ rfl, v, v', hv, hlim⟩
    · -- The solution for `-k` is recessive; reduction of order gives the dominant one.
      have hneg : 0 < (-k).re := by simpa using hkr
      obtain ⟨u, u', hu, -, ha⟩ :=
        exists_solution_tendsto_exp_mul_of_nonneg_re (neg_ne_zero.2 hk) hneg.le hgc hgi
      obtain ⟨b, hb, hw, hwlim⟩ := exists_dominant hneg (by simpa using hu) ha
      exact ⟨b, hb.le, fun h ↦ (hkr.not_ge h).elim, _, _,
        fun x hx ↦ by simpa only [neg_sq] using hw x hx,
        by simpa only [neg_neg] using hwlim⟩
  have hsub : Ioi b ⊆ Ioi a := Ioi_subset_Ioi hba
  obtain ⟨hc, hd⟩ := contDiffOn_two_of_hasDerivAt (q := fun x ↦ k ^ 2 + g x) isOpen_Ioi
    (continuousOn_const.add (hgc.mono hsub)) (fun x hx ↦ (hv x hx).1) fun x hx ↦ (hv x hx).2
  exact ⟨b, hba, heq, v, hc, hd, hlim⟩

end TauCeti
