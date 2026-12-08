/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.MeanInequalities

/-!
# Young's convolution inequality for discrete convolution

On a countable additive commutative group `G`, let `1 ≤ p`, `1 ≤ r` and `0 < q` be exponents with
`1 + 1/q ≤ 1/p + 1/r`. **Young's convolution inequality** for the discrete convolution
`(f ⋆ g) x = ∑' y, f (x - y) * g y` reads

`‖f ⋆ g‖_q ≤ ‖f‖_p ‖g‖_r`,

where `‖f‖_p = (∑' x, |f x| ^ p) ^ (1 / p)`. The classical case is `1/p + 1/r = 1 + 1/q`; on a
discrete group the inequality case follows, as the `ℓ^q` norms decrease when `q` grows.
For `p = r = 4/3` and `q = 2` on `ℤ` this is the
inequality `‖u ⋆ v‖_2 ≤ ‖u‖_(4/3) ‖v‖_(4/3)` used to bound the fourth cumulant of quadratic
variations of a stationary Gaussian sequence (Nourdin–Peccati, (7.3.2), p. 135).

## Main statements

* `DiscreteConvolution.tsum_addRingConvolution_rpow_le`: Young's inequality for `ℝ≥0∞`-valued
  families, with no summability hypotheses.
* `DiscreteConvolution.tsum_eNorm_addConvolution_rpow_le`: the same bound, with the factor `‖L‖`,
  for the convolution `a ⋆ b` along a continuous bilinear map `L`, in terms of extended norms.
* `DiscreteConvolution.addConvolutionExists_of_summable_norm_rpow`: if `‖a ·‖ ^ p` and `‖b ·‖ ^ r`
  are summable and the target is complete, the convolution `a ⋆ b` exists at every point.
* `TauCeti.tsum_eNorm_rpow_eq_ofReal`: for summable `‖h ·‖ ^ s`, the extended sum
  `∑' x, ‖h x‖ₑ ^ s` is the real sum; it transfers the bounds in `ℝ≥0∞` to real sums.
* `DiscreteConvolution.summable_norm_addConvolution_rpow` and
  `DiscreteConvolution.tsum_norm_addConvolution_rpow_le`: under the same hypotheses
  `‖(a ⋆ b) ·‖ ^ q` is summable and
  `(∑' x, ‖(a ⋆ b) x‖ ^ q) ^ (1 / q) ≤ ‖L‖ (∑' x, ‖a x‖ ^ p) ^ (1 / p) (∑' x, ‖b x‖ ^ r) ^ (1 / r)`.

## Implementation notes

In the case `1/p + 1/r = 1 + 1/q`, the inequality for `ℝ≥0∞`-valued families is Young's inequality
for the lower Lebesgue convolution (`MeasureTheory.eLpNorm_lconvolution_le`) for the counting
measure, which is invariant under
translation and negation and is σ-finite on a countable group; for it, lower integrals are
unconditional sums (`MeasureTheory.lintegral_count`). The convolution along `L` is bounded
pointwise by `‖L‖` times the convolution of the norms
(`DiscreteConvolution.enorm_addConvolution_le`).

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge University Press, 2012, (7.3.2), p. 135.
-/

public section

open scoped ENNReal DiscreteConvolution

open MeasureTheory

namespace TauCeti

/-- If `‖h ·‖ ^ s` is summable for some `s ≥ 0`, the extended sum `∑' x, ‖h x‖ₑ ^ s` is its real
sum viewed as an extended real. -/
theorem tsum_eNorm_rpow_eq_ofReal {α X : Type*} [SeminormedAddCommGroup X] {h : α → X} {s : ℝ}
    (hs : 0 ≤ s) (hh : Summable fun x ↦ ‖h x‖ ^ s) :
    ∑' x, ‖h x‖ₑ ^ s = ENNReal.ofReal (∑' x, ‖h x‖ ^ s) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hh]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs]

end TauCeti

namespace DiscreteConvolution

variable {G : Type*} [AddCommGroup G] [Countable G]

/-- Young's inequality for families in `ℝ≥0∞` in the case `1/p + 1/r = 1 + 1/q`: it is Young's
inequality for the lower Lebesgue convolution for the counting measure. -/
private theorem tsum_addRingConvolution_rpow_le_of_eq (f g : G → ℝ≥0∞) {p q r : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hq : 0 < q) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    (∑' x, (f ⋆ᵣ₊ g) x ^ q) ^ (1 / q) ≤
      (∑' x, f x ^ p) ^ (1 / p) * (∑' x, g x ^ r) ^ (1 / r) := by
  let _ : MeasurableSpace G := ⊤
  have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  -- The discrete convolution is the lower-integral convolution for the counting measure.
  have hconv : (f ⋆ₗ[Measure.count] g) = f ⋆ᵣ₊ g := by
    ext x
    rw [lconvolution_def, lintegral_count, addRingConvolution_eq_tsum_neg_add]
  have hnorm (h : G → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
      eLpNorm h (ENNReal.ofReal s) Measure.count = (∑' x, h x ^ s) ^ (1 / s) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hs) ENNReal.ofReal_ne_top
      Measurable.of_discrete.aestronglyMeasurable, lintegral_count,
      ENNReal.toReal_ofReal hs.le]
    simp only [eNorm_eq_self]
  have hpqr' : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal r)⁻¹ = 1 + (ENNReal.ofReal q)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hr0,
      ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), hpqr]
  have key := eLpNorm_lconvolution_le (μ := Measure.count) (ENNReal.one_le_ofReal.2 hp)
    (ENNReal.one_le_ofReal.2 hr) hpqr' (Measurable.of_discrete (f := f)).aemeasurable
    (Measurable.of_discrete (f := g)).aemeasurable
  rwa [hconv, hnorm _ hq, hnorm _ hp0, hnorm _ hr0] at key

/-- **Young's convolution inequality** for families in `ℝ≥0∞` on a countable additive
commutative group: for `1 ≤ p`, `1 ≤ r`, `0 < q` and `1 + 1/q ≤ 1/p + 1/r`,
`(∑' x, (f ⋆ g) x ^ q) ^ (1 / q) ≤ (∑' x, f x ^ p) ^ (1 / p) * (∑' x, g x ^ r) ^ (1 / r)`.
No summability hypotheses are needed; both sides may be infinite. The exponent condition is the
classical `1/p + 1/r = 1 + 1/q` relaxed to an inequality, as is possible on a discrete group. -/
theorem tsum_addRingConvolution_rpow_le (f g : G → ℝ≥0∞) {p q r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hq : 0 < q) (hpqr : 1 + q⁻¹ ≤ p⁻¹ + r⁻¹) :
    (∑' x, (f ⋆ᵣ₊ g) x ^ q) ^ (1 / q) ≤
      (∑' x, f x ^ p) ^ (1 / p) * (∑' x, g x ^ r) ^ (1 / r) := by
  -- The exponent `q₀ ≤ q` with `1/p + 1/r = 1 + 1/q₀`.
  have hpos : 0 < p⁻¹ + r⁻¹ - 1 := by linarith [inv_pos.2 hq]
  have hq₀ : 0 < (p⁻¹ + r⁻¹ - 1)⁻¹ := inv_pos.2 hpos
  have hq₀q : (p⁻¹ + r⁻¹ - 1)⁻¹ ≤ q := (inv_le_inv₀ hq hq₀).1 (by rw [inv_inv]; linarith)
  refine (ENNReal.Lq_le_Lp_tsum _ hq₀ hq₀q).trans ?_
  exact tsum_addRingConvolution_rpow_le_of_eq f g hp hr hq₀ (by rw [inv_inv]; ring)

section Seminormed

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {p q r : ℝ}

/-- **Young's convolution inequality** for the convolution along a continuous bilinear map `L`,
in terms of extended norms: for `1 ≤ p`, `1 ≤ r`, `0 < q` and `1 + 1/q ≤ 1/p + 1/r`,
`(∑' x, ‖(a ⋆ b) x‖ₑ ^ q) ^ (1 / q)` is at most
`‖L‖ₑ (∑' x, ‖a x‖ₑ ^ p) ^ (1 / p) (∑' x, ‖b x‖ₑ ^ r) ^ (1 / r)`.
Where the series defining `(a ⋆ b) x` does not converge, its value is `0`, so no summability
hypothesis is needed. -/
theorem tsum_eNorm_addConvolution_rpow_le (L : E →L[𝕜] E' →L[𝕜] F) (a : G → E) (b : G → E')
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 + q⁻¹ ≤ p⁻¹ + r⁻¹) :
    (∑' x, ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ₑ ^ q) ^ (1 / q) ≤
      ‖L‖ₑ * (∑' x, ‖a x‖ₑ ^ p) ^ (1 / p) * (∑' x, ‖b x‖ₑ ^ r) ^ (1 / r) := by
  calc (∑' x, ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ₑ ^ q) ^ (1 / q)
      ≤ (∑' x, (‖L‖ₑ * ((‖a ·‖ₑ) ⋆ᵣ₊ (‖b ·‖ₑ)) x) ^ q) ^ (1 / q) := by
        gcongr with x
        exact enorm_addConvolution_le L a b x
    _ = ‖L‖ₑ * (∑' x, ((‖a ·‖ₑ) ⋆ᵣ₊ (‖b ·‖ₑ)) x ^ q) ^ (1 / q) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.tsum_mul_left]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact tsum_addRingConvolution_rpow_le _ _ hp hr hq hpqr

/-- Let `1 ≤ p`, `1 ≤ r`, `0 < q` with `1 + 1/q ≤ 1/p + 1/r`. If `‖a ·‖ ^ p` and `‖b ·‖ ^ r` are
summable, the convolution of `a` and `b` along a continuous bilinear map into a complete space
exists at every point: the convolution of the norms is finite everywhere, since its `ℓ^q` norm
is. -/
theorem addConvolutionExists_of_summable_norm_rpow [CompleteSpace F] (L : E →L[𝕜] E' →L[𝕜] F)
    {a : G → E} {b : G → E'} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 + q⁻¹ ≤ p⁻¹ + r⁻¹)
    (ha : Summable fun x ↦ ‖a x‖ ^ p) (hb : Summable fun x ↦ ‖b x‖ ^ r) :
    AddConvolutionExists L.toLinearMap₁₂ a b := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have ha' : ∑' x, ‖a x‖ₑ ^ p ≠ ∞ := by
    rw [TauCeti.tsum_eNorm_rpow_eq_ofReal hp0.le ha]
    exact ENNReal.ofReal_ne_top
  have hb' : ∑' x, ‖b x‖ₑ ^ r ≠ ∞ := by
    rw [TauCeti.tsum_eNorm_rpow_eq_ofReal hr0.le hb]
    exact ENNReal.ofReal_ne_top
  -- The convolution of the norms is finite everywhere, since its `ℓ^q` norm is.
  have hfin (x : G) : ((‖a ·‖ₑ) ⋆ᵣ₊ (‖b ·‖ₑ)) x ≠ ∞ := by
    have hY := tsum_addRingConvolution_rpow_le (‖a ·‖ₑ) (‖b ·‖ₑ) hp hr hq hpqr
    have hlt : (∑' y, ((‖a ·‖ₑ) ⋆ᵣ₊ (‖b ·‖ₑ)) y ^ q) ^ (1 / q) < ∞ :=
      hY.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ha')
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hb'))
    rw [ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hlt
    have hx := (_root_.le_tsum (fun y ↦ ((‖a ·‖ₑ) ⋆ᵣ₊ (‖b ·‖ₑ)) y ^ q) x).trans_lt hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos hq).1 hx).ne
  intro x
  refine Summable.of_norm <| tsum_eNorm_ne_top_iff_summable_norm.1 <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (eNorm_ne_top (x := L)) (hfin x)) ?_
  calc ∑' ab : addFiber x, ‖L.toLinearMap₁₂ (a ab.val.1) (b ab.val.2)‖ₑ
      ≤ ∑' ab : addFiber x, ‖L‖ₑ * (‖a ab.val.1‖ₑ * ‖b ab.val.2‖ₑ) :=
        _root_.tsum_le_tsum fun ab ↦ by rw [← mul_assoc]; exact L.le_opENorm₂ _ _
    _ = ‖L‖ₑ * ((‖a ·‖ₑ) ⋆ᵣ₊ (‖b ·‖ₑ)) x := by
        rw [ENNReal.tsum_mul_left]
        simp only [addRingConvolution_apply]

/-- Young's inequality for families with summable powers of norms, as an inequality in `ℝ≥0∞`
whose right side is the real bound. -/
private theorem tsum_eNorm_addConvolution_rpow_le_ofReal (L : E →L[𝕜] E' →L[𝕜] F) {a : G → E}
    {b : G → E'} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 + q⁻¹ ≤ p⁻¹ + r⁻¹)
    (ha : Summable fun x ↦ ‖a x‖ ^ p) (hb : Summable fun x ↦ ‖b x‖ ^ r) :
    (∑' x, ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ₑ ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (‖L‖ * (∑' x, ‖a x‖ ^ p) ^ (1 / p) * (∑' x, ‖b x‖ ^ r) ^ (1 / r)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  refine (tsum_eNorm_addConvolution_rpow_le L a b hp hr hq hpqr).trans_eq ?_
  rw [TauCeti.tsum_eNorm_rpow_eq_ofReal hp0.le ha, TauCeti.tsum_eNorm_rpow_eq_ofReal hr0.le hb,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

/-- Let `1 ≤ p`, `1 ≤ r`, `0 < q` with `1 + 1/q ≤ 1/p + 1/r`. If `‖a ·‖ ^ p` and `‖b ·‖ ^ r` are
summable, then `‖(a ⋆ b) ·‖ ^ q` is summable, for the convolution along any continuous bilinear
map. -/
theorem summable_norm_addConvolution_rpow (L : E →L[𝕜] E' →L[𝕜] F) {a : G → E} {b : G → E'}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 + q⁻¹ ≤ p⁻¹ + r⁻¹)
    (ha : Summable fun x ↦ ‖a x‖ ^ p) (hb : Summable fun x ↦ ‖b x‖ ^ r) :
    Summable fun x ↦ ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ ^ q := by
  have hfin := (tsum_eNorm_addConvolution_rpow_le_ofReal L hp hr hq hpqr ha hb).trans_lt
    ENNReal.ofReal_lt_top
  rw [ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hfin
  refine (ENNReal.summable_toReal hfin.ne).congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Young's convolution inequality** for real sums. Let `1 ≤ p`, `1 ≤ r`, `0 < q` with
`1 + 1/q ≤ 1/p + 1/r`. If `‖a ·‖ ^ p` and `‖b ·‖ ^ r` are summable, the convolution along a
continuous bilinear map `L` satisfies
`(∑' x, ‖(a ⋆ b) x‖ ^ q) ^ (1 / q) ≤ ‖L‖ (∑' x, ‖a x‖ ^ p) ^ (1 / p) (∑' x, ‖b x‖ ^ r) ^ (1 / r)`.
-/
theorem tsum_norm_addConvolution_rpow_le (L : E →L[𝕜] E' →L[𝕜] F) {a : G → E} {b : G → E'}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 + q⁻¹ ≤ p⁻¹ + r⁻¹)
    (ha : Summable fun x ↦ ‖a x‖ ^ p) (hb : Summable fun x ↦ ‖b x‖ ^ r) :
    (∑' x, ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ ^ q) ^ (1 / q) ≤
      ‖L‖ * (∑' x, ‖a x‖ ^ p) ^ (1 / p) * (∑' x, ‖b x‖ ^ r) ^ (1 / r) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← TauCeti.tsum_eNorm_rpow_eq_ofReal hq.le
      (summable_norm_addConvolution_rpow L hp hr hq hpqr ha hb)]
  exact tsum_eNorm_addConvolution_rpow_le_ofReal L hp hr hq hpqr ha hb

end Seminormed

end DiscreteConvolution
