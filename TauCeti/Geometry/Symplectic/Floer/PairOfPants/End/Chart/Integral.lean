/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Integrals along the positive end chart

The positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`) of the end `q` of the pair of
pants `S = ℂ ∖ {0, 1}` is injective on the band `ℝ × [0, 1)` with positive Jacobian determinant.
This file records the facts used to move integral estimates from the half-cylinder to `S`.

## Main results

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

end TauCeti.Floer
