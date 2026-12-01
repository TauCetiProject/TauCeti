/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Integrals along the positive end chart and pair-of-pants truncations

The positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`) of the end `q` of the pair of
pants `S = ℂ ∖ {0, 1}` is injective on the band `ℝ × [0, 1)` with positive Jacobian determinant.
This file records the facts used to move integral estimates from the half-cylinder to `S` and to
pass to the limit over truncations `S_R`.

## Main results

* `TauCeti.Floer.setIntegral_det_mul_comp_positiveEndChart_le_integral`: changing variables along
  `φ'_q`, the integral of `det (dφ'_q) · g ∘ φ'_q` over a finite band `[a, b] × [0, 1]` is at most
  the integral of a nonnegative integrable `g` over the plane.
* `TauCeti.Floer.comp_positiveEndChart_eventuallyEq_zero_of_le`,
  `TauCeti.Floer.exists_forall_comp_positiveEndChart_eventuallyEq_zero`: a function vanishes in the
  positive end chart beyond a bound of the height on its support, so beyond some height when its
  support is compact and avoids the center of the end.
* `TauCeti.Floer.exists_forall_comp_positiveEndChart_eq_zero`: a section with compact support in
  the part `±s > R` of the end `q`, read in `φ'_q`, vanishes outside a finite band `(R, b) × ℝ`.
* `TauCeti.Floer.tendsto_setIntegral_truncation`: integrals over `S` of functions integrable on `S`
  are the limits of the integrals over its truncations `S_R` as `R → ∞`.
-/

public section

open Function Set MeasureTheory TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V]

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

/-- A function vanishes in the positive end chart of `q` beyond a height bound on its support. -/
theorem comp_positiveEndChart_eventuallyEq_zero_of_le {M : Type*} [Zero M] {f : ℝ × ℝ → M}
    {q : Puncture} {N : ℝ} (hN : ∀ z ∈ tsupport f, (positiveEndCoord q z).1 ≤ N) {ζ : ℝ × ℝ}
    (hζ : N < ζ.1) : f ∘ positiveEndChart q =ᶠ[nhds ζ] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  refine image_eq_zero_of_notMem_tsupport (f := f) fun h ↦ absurd hζ' (not_lt.2 ?_)
  simpa only [fst_positiveEndCoord_positiveEndChart] using hN _ h

/-- A function with compact support avoiding the center of the end `q`, for instance with compact
support in `S`, vanishes, in the positive end chart of `q`, near every point beyond some height. -/
theorem exists_forall_comp_positiveEndChart_eventuallyEq_zero {M : Type*} [Zero M]
    {f : ℝ × ℝ → M} {q : Puncture} (hfc : HasCompactSupport f)
    (hf : ∀ z ∈ tsupport f, Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ∃ N, ∀ ζ : ℝ × ℝ, N < ζ.1 → f ∘ positiveEndChart q =ᶠ[nhds ζ] 0 := by
  -- The longitudinal positive end coordinate is bounded on the support of `f`.
  obtain ⟨N, hN⟩ := hfc.isCompact.exists_bound_of_continuousOn fun z hz ↦
    (continuousAt_fst_positiveEndCoord q (hf z hz)).continuousWithinAt
  exact ⟨N, fun _ ↦ comp_positiveEndChart_eventuallyEq_zero_of_le fun z hz ↦
    (Real.le_norm_self _).trans (hN z hz)⟩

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

/-- Integrals over `S` of functions `f` integrable on `S` are the limits of the integrals over its
truncations `S_R` as `R → ∞`. -/
theorem tendsto_setIntegral_truncation {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → G} (hf : IntegrableOn f thricePuncturedSphereReal) :
    Filter.Tendsto (fun R : ℝ => ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, f z)
      Filter.atTop (nhds (∫ z in thricePuncturedSphereReal, f z)) := by
  have hU : ⋃ R : ℝ, Complex.equivRealProdCLM.symm ⁻¹' truncation R =
      thricePuncturedSphereReal := by
    ext z
    simp only [← preimage_iUnion, iUnion_truncation, mem_preimage, Set.mem_ofPred_eq,
      mem_thricePuncturedSphereReal_iff]
  rw [← hU] at hf ⊢
  exact tendsto_setIntegral_of_monotone measurableSet_preimage_truncation
    (fun _ _ h ↦ preimage_mono (truncation_mono h)) hf

end TauCeti.Floer
