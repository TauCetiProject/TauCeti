/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.PrincipalValue
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Pointwise Hilbert transforms of Fourier integrals

Let `a` be integrable on `ℝ`. If the truncated Hilbert integrals of `𝓕⁻ a` at `x` converge
absolutely, then the principal value `H (𝓕⁻ a) (x)` exists and is `𝓕⁻ (-i sign · a) (x)`. For
complex-valued `a ∈ L¹ ∩ Lʳ` with `r > 1` the assumption holds at every point: `a` is in `Lˢ` for
`s = min r 2` by interpolation, and `𝓕⁻ a` is then in `L^{s'}` by the Hausdorff–Young inequality,
with `s' < ∞`. No decay or smoothness of `a` is needed.

For frequencies on a half-line this gives the pairs

* `∫₀^∞ exp (i c s t) w(s) ds ↦ -i sign c ∫₀^∞ exp (i c s x) w(s) ds`, `c ≠ 0`,
* `∫₀^∞ cos (c s t) w(s) ds ↦ ∫₀^∞ sin (c s x) w(s) ds`, `c > 0`,
* `∫₀^∞ sin (c s t) w(s) ds ↦ -∫₀^∞ cos (c s x) w(s) ds`, `c > 0`,

for `w ∈ L¹ ∩ Lʳ` on `(0, ∞)`: the Hilbert transforms of `cos` and `sin` may be taken under the
integral.

## Main results

* `TauCeti.hasHilbertTransformAt_fourierInv`: the principal value of `𝓕⁻ a` at a point where the
  truncated integrals converge absolutely.
* `TauCeti.hasHilbertTransformAt_fourierInv_of_memLp`: the principal value at every point for
  `a ∈ L¹ ∩ Lʳ`, `r > 1`.
* `TauCeti.hasHilbertTransformAt_integral_Ioi_exp`,
  `TauCeti.hasHilbertTransformAt_integral_Ioi_cos`,
  `TauCeti.hasHilbertTransformAt_integral_Ioi_sin`: the three pairs above.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, pp. 453–461,
  where Bessel function pairs are found by this interchange.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform

namespace TauCeti

/-- **The Hilbert transform of a Fourier integral.** Let `a` be integrable. If the truncated Hilbert
integrals of `𝓕⁻ a` at `x` converge absolutely for all small `ε > 0`, then the principal value
exists at `x` and is the inverse Fourier transform of `-i sign ξ • a ξ`. -/
theorem hasHilbertTransformAt_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℝ → E} (ha : Integrable a) {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • 𝓕⁻ a y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt (𝓕⁻ a) (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) x) x := by
  rw [hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel hf]
  refine ((tendstoUniformly_integral_hilbertKernel_fourierInv ha).tendsto_at x).congr fun r ↦ ?_
  -- The closed and the open annulus differ by a null set.
  refine setIntegral_congr_set ?_
  filter_upwards [volume.ae_ne r.1, volume.ae_ne (-r.1), volume.ae_ne r.2, volume.ae_ne (-r.2)]
    with t h1 h1' h2 h2'
  have h3 : r.1 ≠ |t| := fun h ↦ by
    rcases abs_choice t with ht | ht <;> rw [ht] at h
    exacts [h1 h.symm, h1' (by linarith)]
  have h4 : |t| ≠ r.2 := fun h ↦ by
    rcases abs_choice t with ht | ht <;> rw [ht] at h
    exacts [h2 h, h2' (by linarith)]
  exact and_congr h3.le_iff_lt h4.le_iff_lt

/-- The inverse Fourier transform of a function in `L¹ ∩ Lʳ`, `r > 1`, has absolutely
convergent truncated Hilbert integrals at every point. -/
private theorem integrableOn_inv_sub_smul_fourierInv {a : ℝ → ℂ} (ha : Integrable a) {r : ℝ≥0∞}
    (hr : 1 < r) (har : MemLp a r) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • 𝓕⁻ a y) {y : ℝ | ε < |x - y|} := by
  -- The Hausdorff–Young inequality needs an exponent at most `2`, which interpolation provides.
  obtain ⟨s, hs, hs2, hsr⟩ : ∃ s, 1 < s ∧ s ≤ 2 ∧ s ≤ r :=
    ⟨min r 2, lt_min hr ENNReal.one_lt_two, min_le_right r 2, min_le_left r 2⟩
  have has : MemLp a s := (memLp_one_iff_integrable.2 ha).of_le_of_le har one_ne_zero hs.le hsr
  have h : MemLp (𝓕⁻ a) s.conjExponent := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact ha.comp_neg.memLp_fourier
      (has.comp_measurePreserving (Measure.measurePreserving_neg volume)) hs.le hs2
  have : s.HolderConjugate s.conjExponent := .conjExponent hs.le
  exact integrableOn_inv_sub_smul_of_memLp (ENNReal.HolderConjugate.one_le s.conjExponent s)
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ s).2 hs).ne h x hε

/-- **The Hilbert transform of a Fourier integral at every point.** For `a ∈ L¹ ∩ Lʳ`,
`r > 1`, the principal value of the Hilbert transform of `𝓕⁻ a` exists at every `x` and is the
inverse Fourier transform of `-i sign ξ * a ξ`. -/
theorem hasHilbertTransformAt_fourierInv_of_memLp {a : ℝ → ℂ} (ha : Integrable a) {r : ℝ≥0∞}
    (hr : 1 < r) (har : MemLp a r) (x : ℝ) :
    HasHilbertTransformAt (𝓕⁻ a) (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) x) x :=
  hasHilbertTransformAt_fourierInv ha <| eventually_nhdsWithin_of_forall fun _ hε ↦
    integrableOn_inv_sub_smul_fourierInv ha hr har x hε

/-! ### Frequencies on a half-line -/

section HalfLine

variable {w : ℝ → ℂ} {r : ℝ≥0∞} {c : ℝ}

/-- A Fourier integral over `(0, ∞)` with scaled frequency, as an inverse Fourier transform. -/
private theorem fourierInv_scaled_indicator (hc : c ≠ 0) (t : ℝ) :
    𝓕⁻ (fun ξ ↦ |2 * Real.pi / c| • (Ioi 0).indicator w (2 * Real.pi / c * ξ)) t =
      ∫ s : ℝ in Ioi 0, cexp (c * s * t * I) * w s := by
  have hb : 2 * Real.pi / c ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hc
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  rw [← integral_indicator measurableSet_Ioi, Real.fourierInv_eq']
  have h := Measure.integral_comp_mul_left (fun s : ℝ ↦ (Ioi 0).indicator
    (fun s : ℝ ↦ cexp (c * s * t * I) * w s) s) (2 * Real.pi / c)
  rw [abs_inv, eq_inv_smul_iff₀ (abs_ne_zero.2 hb), ← integral_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : 2 * Real.pi / c * ξ ∈ Ioi 0
  · simp only [indicator_of_mem hξ, smul_eq_mul, real_smul]
    have : cexp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * I) =
        cexp (c * (2 * Real.pi / c * ξ : ℝ) * t * I) := by
      congr 1
      simp only [Real.inner_apply]
      push_cast
      field_simp
    rw [this]
    ring
  · simp only [indicator_of_notMem hξ, smul_zero]

/-- The Hilbert transform of a one-sided Fourier integral, with the absolute convergence of its
truncations. -/
private theorem hasHilbertTransformAt_integral_Ioi_exp_aux (hw : IntegrableOn w (Ioi 0))
    (hr : 1 < r) (hwr : MemLp w r (volume.restrict (Ioi 0))) (hc : c ≠ 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ ∫ s : ℝ in Ioi 0, cexp (c * s * t * I) * w s)
        (-I * Real.sign c * ∫ s : ℝ in Ioi 0, cexp (c * s * x * I) * w s) x ∧
      ∀ ε > 0, IntegrableOn (fun y : ℝ ↦ (x - y)⁻¹ • ∫ s : ℝ in Ioi 0, cexp (c * s * y * I) * w s)
        {y : ℝ | ε < |x - y|} := by
  have hb : 2 * Real.pi / c ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hc
  set a : ℝ → ℂ := fun ξ ↦ |2 * Real.pi / c| • (Ioi 0).indicator w (2 * Real.pi / c * ξ)
  have hF : 𝓕⁻ a = fun t : ℝ ↦ ∫ s : ℝ in Ioi 0, cexp (c * s * t * I) * w s :=
    funext fun t ↦ fourierInv_scaled_indicator hc t
  have ha : Integrable a :=
    (((integrable_indicator_iff measurableSet_Ioi).2 hw).comp_mul_left' hb).fun_smul _
  have har : MemLp a r := by
    have h : MemLp ((Ioi 0).indicator w) r (volume.map (2 * Real.pi / c * ·)) := by
      rw [Real.map_volume_mul_left hb]
      exact ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hwr).smul_measure
        ENNReal.ofReal_ne_top
    exact (h.comp_of_map (by fun_prop)).const_smul |2 * Real.pi / c|
  -- On the support of `a` the sign of the frequency is that of `c`.
  have hsymb : (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) = (-I * Real.sign c) • a := by
    ext ξ
    by_cases hξ : 2 * Real.pi / c * ξ ∈ Ioi 0
    · have hsign : Real.sign ξ = Real.sign c := by
        have h : 0 < 2 * Real.pi * (ξ / c) := by
          rw [mem_Ioi] at hξ
          convert hξ using 1
          ring
        rcases div_pos_iff.1 (pos_of_mul_pos_right h Real.two_pi_pos.le) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
        · rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
      simp [rieszSymbol_real, hsign]
    · simp [a, indicator_of_notMem hξ]
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · have h := hasHilbertTransformAt_fourierInv_of_memLp ha hr har x
    rwa [hsymb, Real.fourierInv_const_smul, hF] at h
  · simpa only [hF] using integrableOn_inv_sub_smul_fourierInv ha hr har x hε

/-- **One-sided Fourier integrals.** For `w ∈ L¹ ∩ Lʳ` on `(0, ∞)`, `r > 1`, and `c ≠ 0`, the
Hilbert transform of `t ↦ ∫₀^∞ exp (i c s t) w(s) ds` is `-i sign c` times the same function, at
every point. -/
theorem hasHilbertTransformAt_integral_Ioi_exp (hw : IntegrableOn w (Ioi 0)) (hr : 1 < r)
    (hwr : MemLp w r (volume.restrict (Ioi 0))) (hc : c ≠ 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ ∫ s : ℝ in Ioi 0, cexp (c * s * t * I) * w s)
      (-I * Real.sign c * ∫ s : ℝ in Ioi 0, cexp (c * s * x * I) * w s) x :=
  (hasHilbertTransformAt_integral_Ioi_exp_aux hw hr hwr hc x).1

/-- A one-sided Fourier integral of an integrable function converges absolutely. -/
private theorem integrableOn_cexp_mul (hw : IntegrableOn w (Ioi 0)) (c t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ cexp (c * s * t * I) * w s) (Ioi 0) := by
  refine Integrable.bdd_mul (c := 1) hw (by fun_prop) (.of_forall fun s ↦ ?_)
  rw [show (c : ℂ) * s * t * I = ((c * s * t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- **Cosine integrals.** For `w ∈ L¹ ∩ Lʳ` on `(0, ∞)`, `r > 1`, and `c > 0`, the Hilbert
transform of `t ↦ ∫₀^∞ cos (c s t) w(s) ds` at `x` is `∫₀^∞ sin (c s x) w(s) ds`. -/
theorem hasHilbertTransformAt_integral_Ioi_cos (hw : IntegrableOn w (Ioi 0)) (hr : 1 < r)
    (hwr : MemLp w r (volume.restrict (Ioi 0))) (hc : 0 < c) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ ∫ s : ℝ in Ioi 0, cos (c * s * t) * w s)
      (∫ s : ℝ in Ioi 0, sin (c * s * x) * w s) x := by
  obtain ⟨h, hi⟩ := hasHilbertTransformAt_integral_Ioi_exp_aux hw hr hwr hc.ne' x
  obtain ⟨h', hi'⟩ := hasHilbertTransformAt_integral_Ioi_exp_aux hw hr hwr
    (neg_ne_zero.2 hc.ne') x
  have key := (h.add h' (eventually_nhdsWithin_of_forall hi)
    (eventually_nhdsWithin_of_forall hi')).const_smul (1 / 2 : ℂ)
  convert key using 1
  · ext t
    rw [Pi.smul_apply, Pi.add_apply, ← integral_add (integrableOn_cexp_mul hw c t)
      (integrableOn_cexp_mul hw (-c) t), ← integral_smul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [cos, smul_eq_mul, ofReal_neg]
    ring_nf
  · rw [Real.sign_neg, Real.sign_of_pos hc, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_cexp_mul hw c x).const_mul _)
      ((integrableOn_cexp_mul hw (-c) x).const_mul _), ← integral_smul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [sin, smul_eq_mul, ofReal_neg, ofReal_one]
    ring_nf

/-- **Sine integrals.** For `w ∈ L¹ ∩ Lʳ` on `(0, ∞)`, `r > 1`, and `c > 0`, the Hilbert
transform of `t ↦ ∫₀^∞ sin (c s t) w(s) ds` at `x` is `-∫₀^∞ cos (c s x) w(s) ds`. -/
theorem hasHilbertTransformAt_integral_Ioi_sin (hw : IntegrableOn w (Ioi 0)) (hr : 1 < r)
    (hwr : MemLp w r (volume.restrict (Ioi 0))) (hc : 0 < c) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ ∫ s : ℝ in Ioi 0, sin (c * s * t) * w s)
      (-∫ s : ℝ in Ioi 0, cos (c * s * x) * w s) x := by
  obtain ⟨h, hi⟩ := hasHilbertTransformAt_integral_Ioi_exp_aux hw hr hwr hc.ne' x
  obtain ⟨h', hi'⟩ := hasHilbertTransformAt_integral_Ioi_exp_aux hw hr hwr
    (neg_ne_zero.2 hc.ne') x
  have key := (h'.sub h (eventually_nhdsWithin_of_forall hi')
    (eventually_nhdsWithin_of_forall hi)).const_smul (I / 2 : ℂ)
  convert key using 1
  · ext t
    rw [Pi.smul_apply, Pi.sub_apply, ← integral_sub (integrableOn_cexp_mul hw (-c) t)
      (integrableOn_cexp_mul hw c t), ← integral_smul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [sin, smul_eq_mul, ofReal_neg]
    ring_nf
  · rw [Real.sign_neg, Real.sign_of_pos hc, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((integrableOn_cexp_mul hw (-c) x).const_mul _)
      ((integrableOn_cexp_mul hw c x).const_mul _), ← integral_smul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [cos, smul_eq_mul, ofReal_neg, ofReal_one]
    ring_nf
    simp only [I_sq]
    ring

end HalfLine

end TauCeti
