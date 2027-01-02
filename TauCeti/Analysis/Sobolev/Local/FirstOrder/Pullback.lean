/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

/-!
# Pullbacks of one-forms of local Sobolev class

Let `Φ` be a `C²` map with invertible derivative from an open set `Ω'` into an open set `Ω`. The
pullback of a one-form `A` on `Ω` is the one-form `x ↦ A (Φ x) ∘ DΦ(x)` on `Ω'`. This file computes
its weak derivative and shows that pullbacks preserve the local Sobolev class `W^{1,p}_loc`.

The map `Φ` need not be injective, and no bound on its derivatives is assumed.

## Main results

* `TauCeti.HasWeakFDerivOn.comp_fderiv_contDiffOn_diffeo`: the weak derivative of the pullback.
* `TauCeti.MemW1pLoc.comp_fderiv_contDiffOn_diffeo`: pullbacks preserve `W^{1,p}_loc`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {Ω Ω' : Opens E}
  {A : E → E →L[ℝ] G} {D : E → E →L[ℝ] E →L[ℝ] G} {Φ : E → E}

/-- **The weak derivative of the pullback of a one-form.** If `A` has weak derivative `D` on `Ω`,
then the pullback `x ↦ A (Φ x) ∘ DΦ(x)` has the weak derivative
`(v, w) ↦ D_{Φ x} (DΦ(x) v) (DΦ(x) w) + A_{Φ x} (D²Φ(x) v w)` on `Ω'`. -/
theorem HasWeakFDerivOn.comp_fderiv_contDiffOn_diffeo (hD : HasWeakFDerivOn μ Ω A D)
    (hΦ : ContDiffOn ℝ 2 Φ Ω') (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0)
    (hmaps : MapsTo Φ Ω' Ω) :
    HasWeakFDerivOn μ Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) fun x =>
      (D (Φ x)).bilinearComp (fderiv ℝ Φ x) (fderiv ℝ Φ x) +
        ContinuousLinearMap.compL ℝ E E G (A (Φ x)) ∘L fderiv ℝ (fderiv ℝ Φ) x := by
  let C : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] G) →L[ℝ] E →L[ℝ] G :=
    (ContinuousLinearMap.compL ℝ E E G).flip
  have hΦ' : ContDiffOn ℝ 1 (fderiv ℝ Φ) Ω' := hΦ.fderiv_of_isOpen Ω'.isOpen (by norm_num)
  have hC : ContDiffOn ℝ 1 (fun x => C (fderiv ℝ Φ x)) Ω' := by
    fun_prop
  have h := (hD.comp_contDiffOn_diffeo (hΦ.of_le one_le_two) hdet
    hmaps).contDiffOn_clm_apply_of_ne_zero hC one_ne_zero
  refine h.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hx
  have hx' : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ'.differentiableOn one_ne_zero x hx).differentiableAt (Ω'.isOpen.mem_nhds hx)
  rw [show (fun x => C (fderiv ℝ Φ x)) = C ∘ fderiv ℝ Φ from rfl,
    fderiv_comp x C.differentiableAt hx', C.fderiv]
  ext v w
  simp [C]

/-- **Pullbacks of one-forms of class `W^{1,p}_loc`.** If `A` is of class `W^{1,p}_loc(Ω)`, then its
pullback `x ↦ A (Φ x) ∘ DΦ(x)` is of class `W^{1,p}_loc(Ω')`. -/
theorem MemW1pLoc.comp_fderiv_contDiffOn_diffeo {p : ℝ≥0∞} (hA : MemW1pLoc p Ω A μ)
    (hΦ : ContDiffOn ℝ 2 Φ Ω') (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0)
    (hmaps : MapsTo Φ Ω' Ω) :
    MemW1pLoc p Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ := by
  obtain ⟨hAp, D, hD, hDp⟩ := memW1pLoc_iff.1 hA
  have hΦ1 : ContDiffOn ℝ 1 Φ Ω' := hΦ.of_le one_le_two
  have hΦ' : ContDiffOn ℝ 1 (fderiv ℝ Φ) Ω' := hΦ.fderiv_of_isOpen Ω'.isOpen (by norm_num)
  refine memW1pLoc_iff.2 ⟨hAp.comp_fderiv_contDiffOn_diffeo Ω'.isOpen hΦ1 hdet subset_rfl hmaps, _,
    hD.comp_fderiv_contDiffOn_diffeo hΦ hdet hmaps, ?_⟩
  refine .add ?_ ?_
  · have h := (hDp.comp_fderiv_contDiffOn_diffeo Ω'.isOpen hΦ1 hdet subset_rfl
      hmaps).continuousOn_clm_comp (A := fun x =>
        (ContinuousLinearMap.compL ℝ E E G).flip (fderiv ℝ Φ x))
        ((ContinuousLinearMap.continuous _).comp_continuousOn hΦ'.continuousOn)
    exact h
  · exact ((hAp.comp_contDiffOn_diffeo Ω'.isOpen hΦ1 hdet subset_rfl hmaps).clm_comp
      (ContinuousLinearMap.compL ℝ E E G)).clm_comp_continuousOn
        (hΦ'.continuousOn_fderiv_of_isOpen Ω'.isOpen le_rfl)

end TauCeti
