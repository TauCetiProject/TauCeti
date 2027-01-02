/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Conjugate
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Affine
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.AlmostEverywhere
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.ElementaryPairs
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Duality for the Hilbert transform on `Lᵖ`

Let `1 < p < ∞`, let `q` be the conjugate exponent, and let `f ∈ Lᵖ` and `g ∈ L^q` take values in
`ℝ` or `ℂ`. The Hilbert transform `H f (x) = π⁻¹ p.v. ∫ f(y) / (x - y) dy` is skew-symmetric for
the bilinear pairing of `Lᵖ` and `L^q`:

`∫ H f · g = -∫ f · H g`

(`TauCeti.integral_hilbertTransform_mul`). On `L²` this is the skew-adjointness of the Hilbert
transform (`TauCeti.integral_inner_hilbertTransform_left`), applied to the complex conjugate of `f`.
On `Lᵖ` the principal value agrees almost everywhere with a bounded operator
(`TauCeti.exists_continuousLinearMap_hilbertTransform_ae_eq`), so both sides are continuous in
`f ∈ Lᵖ` and in `g ∈ L^q`, and the functions of `Lᵖ` and of `L^q` that also lie in `L²` are dense
(`MeasureTheory.Lp.dense_setOf_memLp`).

With inversion, `H (H g) = -g` (`TauCeti.hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp`),
skew-symmetry gives Parseval's formula `∫ H f · H g = ∫ f · g`
(`TauCeti.integral_hilbertTransform_mul_hilbertTransform`).

The Hilbert transform of the Poisson kernel `P_y = ProbabilityTheory.cauchyPDFReal 0 y` of the
upper half-plane is the conjugate Poisson kernel `Q_y = TauCeti.conjugatePoissonKernel y`, at every
point (`TauCeti.hasHilbertTransformAt_cauchyPDFReal`). Skew-symmetry with `g = P_y (x - ·)` then
identifies the conjugate Poisson integral of `f ∈ Lᵖ` with the Poisson integral of `H f`:
`(Q_y ∗ f) (x) = (P_y ∗ H f) (x)` at every point `x`
(`TauCeti.integral_conjugatePoissonKernel_mul_eq`).

## Main results

* `TauCeti.integral_hilbertTransform_mul`: skew-symmetry, `∫ H f · g = -∫ f · H g`.
* `TauCeti.integral_hilbertTransform_mul_hilbertTransform`: Parseval's formula,
  `∫ H f · H g = ∫ f · g`.
* `TauCeti.hasHilbertTransformAt_cauchyPDFReal`: `H P_y = Q_y`.
* `TauCeti.integral_conjugatePoissonKernel_mul_eq`: `Q_y ∗ f = P_y ∗ H f`.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.172) and
  (4.174)–(4.176), p. 170.
* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, (5.1.31), p. 323, and Exercise 5.1.8, p. 331.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ → 𝕜}

/-! ### Skew-symmetry and Parseval's formula -/

/-- Skew-symmetry on `L²`: the skew-adjointness of the Hilbert transform
(`TauCeti.integral_inner_hilbertTransform_left`), applied to the complex conjugate of `f`. -/
private theorem integral_hilbertTransform_mul_of_memLp_two (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, hilbertTransform f x * g x = -∫ x, f x * hilbertTransform g x := by
  have hf' : MemLp (fun x ↦ conj (f x)) 2 := by simpa [Pi.star_def] using hf.star
  simpa only [RCLike.inner_apply', hilbertTransform_conj, RCLike.conj_conj] using
    integral_inner_hilbertTransform_left 𝕜 hf' hg

/-- **Skew-symmetry of the Hilbert transform.** For conjugate exponents `1 < p, q < ∞`,
`f ∈ Lᵖ` and `g ∈ L^q`, `∫ H f · g = -∫ f · H g`. -/
theorem integral_hilbertTransform_mul {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p)
    (hq : 1 < q) (hf : MemLp f p) (hg : MemLp g q) :
    ∫ x, hilbertTransform f x * g x = -∫ x, f x * hilbertTransform g x := by
  have hp_top : p ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).2 hq).ne
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨Hp, hHp⟩ := exists_continuousLinearMap_hilbertTransform_ae_eq 𝕜 (F := 𝕜) hp hp_top
  obtain ⟨Hq, hHq⟩ := exists_continuousLinearMap_hilbertTransform_ae_eq 𝕜 (F := 𝕜) hq hq_top
  -- the pairing `(u, v) ↦ ∫ u v` of `Lᵖ` and `L^q`, a continuous bilinear map
  set P := (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing (volume : Measure ℝ) p q
  have hL (u : Lp 𝕜 p (volume : Measure ℝ)) (v : Lp 𝕜 q (volume : Measure ℝ)) :
      P (Hp u) v = ∫ x, hilbertTransform u x * v x := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae ((hHp u).mono fun x hx ↦ by simp [hx])
  have hR (u : Lp 𝕜 p (volume : Measure ℝ)) (v : Lp 𝕜 q (volume : Measure ℝ)) :
      P u (Hq v) = ∫ x, u x * hilbertTransform v x := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae ((hHq v).mono fun x hx ↦ by simp [hx])
  -- the identity on `L²`, extended by density first in `v` and then in `u`
  have key (u : Lp 𝕜 p (volume : Measure ℝ)) (v : Lp 𝕜 q (volume : Measure ℝ)) :
      P (Hp u) v = -P u (Hq v) := by
    have h₂ (u : Lp 𝕜 p (volume : Measure ℝ)) (hu : MemLp u 2) :
        (fun v ↦ P (Hp u) v) = fun v ↦ -P u (Hq v) :=
      Continuous.ext_on (Lp.dense_setOf_memLp hq_top 2) (by fun_prop) (by fun_prop)
        fun v hv ↦ by rw [hL, hR, integral_hilbertTransform_mul_of_memLp_two hu hv]
    exact congrFun (Continuous.ext_on (Lp.dense_setOf_memLp hp_top 2)
      (f := fun u ↦ P (Hp u) v) (g := fun u ↦ -P u (Hq v)) (by fun_prop) (by fun_prop)
      fun u hu ↦ congrFun (h₂ u hu) v) u
  calc ∫ x, hilbertTransform f x * g x
      = ∫ x, hilbertTransform (hf.toLp f) x * hg.toLp g x := by
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [hx, hilbertTransform_congr_ae hf.coeFn_toLp]
    _ = -∫ x, hf.toLp f x * hilbertTransform (hg.toLp g) x := by rw [← hL, key, hR]
    _ = -∫ x, f x * hilbertTransform g x := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx, hilbertTransform_congr_ae hg.coeFn_toLp]

/-- **Parseval's formula for the Hilbert transform.** For conjugate exponents `1 < p, q < ∞`,
`f ∈ Lᵖ` and `g ∈ L^q`, `∫ H f · H g = ∫ f · g`. -/
theorem integral_hilbertTransform_mul_hilbertTransform {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : 1 < p) (hq : 1 < q) (hf : MemLp f p) (hg : MemLp g q) :
    ∫ x, hilbertTransform f x * hilbertTransform g x = ∫ x, f x * g x := by
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  rw [integral_hilbertTransform_mul hp hq hf (memLp_hilbertTransform 𝕜 hq hq_top hg),
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp 𝕜 hq hq_top hg] with x hx
  rw [hx, Pi.neg_apply, mul_neg, neg_neg]

/-! ### Poisson and conjugate Poisson integrals -/

/-- **The Hilbert transform of the Poisson kernel** of the upper half-plane is the conjugate
Poisson kernel: for `y > 0`, `H P_y = Q_y` at every point, where `P_y = cauchyPDFReal 0 y`. -/
theorem hasHilbertTransformAt_cauchyPDFReal {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    HasHilbertTransformAt (fun t ↦ cauchyPDFReal 0 y t) (conjugatePoissonKernel y x) x := by
  convert (hasHilbertTransformAt_div_sq_add_sq (NNReal.coe_pos.2 hy) x).const_smul π⁻¹ using 1
  · funext t
    simp [cauchyPDFReal_def, div_eq_mul_inv, mul_assoc]
  · simp [conjugatePoissonKernel_def]

/-- The reflected and translated Poisson kernel `t ↦ P_y (x - t)` lies in every `L^q`,
`1 ≤ q ≤ ∞`. -/
private theorem memLp_cauchyPDFReal_sub {y : ℝ≥0} (x : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp (fun t ↦ (cauchyPDFReal 0 y (x - t) : 𝕜)) q := by
  have heq : (fun t ↦ cauchyPDFReal 0 y (x - t)) = cauchyPDFReal x y := by
    funext t
    simp only [cauchyPDFReal_def]
    ring
  refine MemLp.ofReal ?_
  rw [heq]
  refine (memLp_one_iff_integrable.2 (integrable_cauchyPDFReal x)).of_le_of_le
    (memLp_top_of_bound (measurable_cauchyPDFReal x y).aestronglyMeasurable (π * y)⁻¹
      (.of_forall fun t ↦ ?_)) one_ne_zero hq le_top
  rw [Real.norm_of_nonneg (by rw [cauchyPDFReal_def]; positivity), cauchyPDFReal_def', mul_inv]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))

/-- The Hilbert transform of `t ↦ P_y (x - t)` is `s ↦ -Q_y (x - s)`, at every point. -/
private theorem hasHilbertTransformAt_cauchyPDFReal_sub {y : ℝ≥0} (hy : 0 < y) (x s : ℝ) :
    HasHilbertTransformAt (fun t ↦ (cauchyPDFReal 0 y (x - t) : 𝕜))
      (-(conjugatePoissonKernel y (x - s) : 𝕜)) s := by
  have h := (hasHilbertTransformAt_cauchyPDFReal hy (-1 * s + x)).continuousLinearMap_comp
    ((integrable_cauchyPDFReal 0).eventually_integrableOn_inv_sub_smul _)
    (RCLike.ofRealCLM (K := 𝕜))
  simpa [Real.sign_neg, neg_one_mul, neg_add_eq_sub] using
    (hasHilbertTransformAt_comp_mul_add_iff (neg_ne_zero.2 one_ne_zero)).2 h

/-- **Conjugate Poisson integrals are Poisson integrals of the Hilbert transform.** For
`f ∈ Lᵖ`, `1 < p < ∞`, and `y > 0`, `(Q_y ∗ f) (x) = (P_y ∗ H f) (x)` at every point `x`,
where `P_y = cauchyPDFReal 0 y` and `Q_y = conjugatePoissonKernel y` are the Poisson and conjugate
Poisson kernels of the upper half-plane. -/
theorem integral_conjugatePoissonKernel_mul_eq {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    ∫ t, (conjugatePoissonKernel y (x - t) : 𝕜) * f t =
      ∫ t, (cauchyPDFReal 0 y (x - t) : 𝕜) * hilbertTransform f t := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  have hq : 1 < p.conjExponent := (ENNReal.HolderConjugate.lt_top_iff_one_lt p _).1 hp'.lt_top
  have h := integral_hilbertTransform_mul hp hq hf (memLp_cauchyPDFReal_sub (y := y) x hq.le)
  rw [funext fun s ↦ (hasHilbertTransformAt_cauchyPDFReal_sub (𝕜 := 𝕜) hy x s).hilbertTransform_eq]
    at h
  simp only [mul_neg, integral_neg, neg_neg] at h
  convert h.symm using 3 with t t <;> ring

end TauCeti
