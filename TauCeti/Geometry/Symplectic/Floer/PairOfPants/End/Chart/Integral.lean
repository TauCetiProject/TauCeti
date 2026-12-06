/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals along cylindrical end charts

On the pair of pants `S = ℂ ∖ {0, 1}`, the signed end chart `endChart q` maps its fundamental
half-strip `endStrip q` to a measurable set. Change of variables on that strip expresses a plane
integral as an iterated integral in the angular and longitudinal coordinates. The positive end chart
`TauCeti.Floer.positiveEndChart` is injective on bands of angular width one and has positive
Jacobian determinant. Its change of variables transfers integral estimates from a finite band to
the plane.

## Main results

* `TauCeti.Floer.measurableSet_image_endChart_endStrip`: the end chart maps its fundamental
  half-strip to a measurable subset of the plane.
* `TauCeti.Floer.integral_image_endChart_eq_of_aeEq`: change of variables and angular integration
  on a single end strip, with almost-everywhere hypotheses.
* `TauCeti.Floer.injOn_positiveEndChart_add`: the positive end chart translated along the end is
  injective on every band `ℝ × [t₀, t₀ + 1)` of angular width one.
* `TauCeti.Floer.setIntegral_det_mul_comp_positiveEndChart_le_integral`: changing variables along
  `φ'_q`, the integral of `det (dφ'_q) · g ∘ φ'_q` over a finite band `[a, b] × [0, 1]` is at most
  the integral of a nonnegative integrable `g` over the plane.
* `TauCeti.Floer.exists_forall_comp_positiveEndChart_eq_zero`: a section with compact support in
  the part `±s > R` of the end `q`, read in `φ'_q`, vanishes outside a finite band `(R, b) × ℝ`.
-/

public section

open Function Set MeasureTheory TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V]

/-- The positive end chart translated by `c` along the end, `z ↦ φ'_q(z + (c, 0))`, is injective on
every band `ℝ × [t₀, t₀ + 1)` of angular width one. -/
theorem injOn_positiveEndChart_add (q : Puncture) (c t₀ : ℝ) :
    InjOn (fun z ↦ positiveEndChart q (z + (c, 0))) (univ ×ˢ Ico t₀ (t₀ + 1)) :=
  fun a ha b hb hab ↦ add_right_cancel (injOn_positiveEndChart q t₀
    ⟨mem_univ _, by simpa using ha.2⟩ ⟨mem_univ _, by simpa using hb.2⟩ hab)

/-- **Changing variables along an end chart.** For a nonnegative integrable function `g`, the
integral of `det (dφ'_q) · g ∘ φ'_q` over a finite band `[a, b] × [0, 1]` is at most the integral
of `g`. -/
theorem setIntegral_det_mul_comp_positiveEndChart_le_integral {g : ℝ × ℝ → ℝ}
    (hg : ∀ z, 0 ≤ g z) (hgi : Integrable g) (q : Puncture) (a b : ℝ) :
    ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (positiveEndChart q) ζ).det *
        g (positiveEndChart q ζ) ≤ ∫ z, g z := by
  have hs : MeasurableSet (Ioo a b ×ˢ Ioo (0 : ℝ) 1) := measurableSet_Ioo.prod measurableSet_Ioo
  calc _ = ∫ ζ in Ioo a b ×ˢ Ioo (0 : ℝ) 1, (fderiv ℝ (positiveEndChart q) ζ).det *
        g (positiveEndChart q ζ) := by
        refine setIntegral_congr_set ?_
        rw [Measure.volume_eq_prod]
        exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
    _ ≤ _ := setIntegral_det_mul_comp_le_integral hs
        ((injOn_positiveEndChart q 0).mono
          (prod_mono (subset_univ _) (by rw [zero_add]; exact Ioo_subset_Ico_self)))
        (fun ζ _ ↦ (contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
        (fun ζ _ ↦ (det_fderiv_positiveEndChart_pos q ζ).le) hg hgi

/-- A section with compact support in the part `±s > R` of the end `q` vanishes in the positive
end chart outside a finite band `(R, b) × ℝ`. -/
theorem exists_forall_comp_positiveEndChart_eq_zero {q : Puncture} {R : ℝ}
    {ξ : ℝ × ℝ → V} (hξc : HasCompactSupport ξ)
    (hξR : tsupport ξ ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R < (positiveEndCoord q z).1}) :
    ∃ b, R ≤ b ∧ ∀ s t, s ∉ Ioo R b → (ξ ∘ positiveEndChart q) (s, t) = 0 := by
  obtain ⟨N, hN⟩ :=
    exists_forall_comp_positiveEndChart_eventuallyEq_zero hξc fun z hz ↦
      Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 (hξR hz).1) q
  refine ⟨max N R + 1, by linarith [le_max_right N R], fun s t hs ↦ ?_⟩
  rcases le_or_gt s R with h | h
  · rw [Function.comp_apply]
    refine image_eq_zero_of_notMem_tsupport fun h' ↦ ?_
    have := (hξR h').2
    rw [fst_positiveEndCoord_positiveEndChart] at this
    linarith
  · refine (hN (s, t) ?_).eq_of_nhds
    have : max N R + 1 ≤ s := not_lt.1 fun h' ↦ hs ⟨h, h'⟩
    linarith [le_max_left N R]

/-- The image of the fundamental half-strip of an end under its chart is measurable. -/
theorem measurableSet_image_endChart_endStrip (q : Puncture) :
    MeasurableSet (endChart q '' endStrip q) :=
  measurable_image_of_fderivWithin (measurableSet_endStrip q)
    (fun ζ _ ↦ (hasFDerivAt_endChart q ζ).hasFDerivWithinAt) (injOn_endChart q)

/-- Integrate over the image of an end strip by pulling back the density and integrating first
in the angular coordinate. The Jacobian-weighted pullback agrees with `F` almost everywhere on
the strip. Its angular integral is `-(±1) * A s` for almost every `s` in the longitudinal
half-line, and `A` vanishes almost everywhere on the complement. -/
theorem integral_image_endChart_eq_of_aeEq {q : Puncture} {B : ℝ × ℝ → ℝ}
    (F : ℝ × ℝ → ℝ) {A : ℝ → ℝ} (hB : IntegrableOn B (endChart q '' endStrip q))
    (hcongr : (fun ζ ↦ |(fderiv ℝ (endChart q) ζ).det| • B (endChart q ζ)) =ᵐ[volume.restrict
      (endStrip q)] F)
    (hinner : ∀ᵐ s ∂volume.restrict {s : ℝ | 1 / 2 < q.endSign * s},
      ∫ t in Ico (-1 / 2 : ℝ) (1 / 2), F (s, t) = -(q.endSign * A s))
    (hzero : ∀ᵐ s ∂volume, s ∉ {s : ℝ | 1 / 2 < q.endSign * s} → A s = 0) :
    ∫ z in endChart q '' endStrip q, B z = -(q.endSign * ∫ s, A s) ∧ Integrable A := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hfd (ζ : ℝ × ℝ) : HasFDerivWithinAt (endChart q) (fderiv ℝ (endChart q) ζ) (endStrip q) ζ :=
    (hasFDerivAt_endChart q ζ).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hint : IntegrableOn F (endStrip q) :=
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_endStrip q)
      (fun ζ _ ↦ hfd ζ) (injOn_endChart q) _).1 hB).congr_fun_ae hcongr
  rw [endStrip_def, Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
  have hA : IntegrableOn A {s : ℝ | 1 / 2 < q.endSign * s} :=
    (hint.integral_prod_left.const_mul (-q.endSign)).congr (by
      filter_upwards [hinner] with s hs
      rw [hs]
      linear_combination (A s) * q.endSign_mul_self)
  refine ⟨?_, hA.integrable_of_ae_notMem_eq_zero hzero⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_endStrip q)
    (fun ζ _ ↦ hfd ζ) (injOn_endChart q),
    integral_congr_ae hcongr, endStrip_def,
    Measure.volume_eq_prod, setIntegral_prod _ (by rwa [IntegrableOn, ← Measure.prod_restrict]),
    integral_congr_ae hinner, integral_neg, integral_const_mul,
    setIntegral_eq_integral_of_ae_compl_eq_zero hzero]

end TauCeti.Floer
