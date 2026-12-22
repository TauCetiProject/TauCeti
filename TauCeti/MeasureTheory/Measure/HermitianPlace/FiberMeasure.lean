/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import TauCeti.MeasureTheory.Measure.Disintegration.FiberMeasure

/-!
# Disintegrations at a place bound fiber measures

Let `A` be a place (`TauCeti.HermitianPlace`) and let a family `(l_β)` of measures on `A^ι`,
indexed by the skew elements `β`, disintegrate a measure `μ` along a form `J`
(`TauCeti.HermitianPlace.IsDisintegration`). Then `l_β` is below the fiber measure `dμ / dν` of
the map `x ↦ x* J x`, read in skew coordinates through
`TauCeti.HermitianPlace.quadricIndex`, over `β` (`TauCeti.IsLeFiberMeasure`). At the complex
place, where `x* J x = 2t` for the skew coordinate `β = it`, this says that half of the measure
`l_β` at the skew element of a real level `s` is below the fiber measure of `x ↦ Re (x* J x)` for
Lebesgue measure on `ℝ` over `s`.

## Main results

* `TauCeti.HermitianPlace.IsDisintegration.isLeFiberMeasure`: at any place, `l_β` is below the
  fiber measure over `β`.
* `TauCeti.HermitianPlace.coe_complex_quadricIndex`: at the complex place, the skew coordinate
  of `r` is `(Re r / 2) i`.
* `TauCeti.HermitianPlace.IsDisintegration.isLeFiberMeasure_re`: at the complex place, half of
  `l_β` is below the fiber measure of `x ↦ Re (x* J x)` over the corresponding real level.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, no. 6 (fiber measures).
-/

public section

open MeasureTheory Matrix Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)
  {ι : Type*} [Fintype ι]

/-- At a place, if the family `l` disintegrates `μ` along the form `J`, then `l β` is below the
fiber measure `dμ / dν` of the map sending `x` to the skew coordinate of `x* J x` over `β`. -/
theorem IsDisintegration.isLeFiberMeasure [ContinuousStar A] [SecondCountableTopology A]
    [T2Space A] [BorelSpace A] {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) (β : skewAdjoint A) :
    IsLeFiberMeasure μ P.ν (fun x ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) β (l β) := by
  refine isLeFiberMeasure_of_le_of_disintegration (𝔪 := l) (Measure.finiteAt_nhds _ _)
    (fun f ↦ (hl.continuous_lintegral f).continuousAt.lowerSemicontinuousAt)
    (fun f ↦ .of_forall fun S hS ↦ ?_) le_rfl
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := by fun_prop
  have h := P.lintegral_quadricIndex hl.lintegral_eq
    (G := fun p ↦ S.indicator 1 p.1 * (f p.2 : ℝ≥0∞))
    (((measurable_one.indicator hS.measurableSet).comp measurable_fst).mul
      (hf.comp measurable_snd))
  calc ∫⁻ t in S, ∫⁻ x, f x ∂l t ∂P.ν
      = ∫⁻ t, ∫⁻ x, S.indicator 1 t * (f x : ℝ≥0∞) ∂l t ∂P.ν := by
        rw [← lintegral_indicator hS.measurableSet]
        exact lintegral_congr fun t ↦ by by_cases ht : t ∈ S <;> simp [ht]
    _ = ∫⁻ x, S.indicator 1 (P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) * (f x : ℝ≥0∞) ∂μ := h.symm
    _ = ∫⁻ x in (fun x ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) ⁻¹' S, f x ∂μ := by
        rw [← lintegral_indicator (hS.measurableSet.preimage (by fun_prop))]
        exact lintegral_congr fun x ↦ by
          by_cases hx : P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ S <;> simp [hx]
    _ ≤ _ := le_rfl

/-- At the complex place, the skew coordinate of `r` is `(Re r / 2) i`. -/
@[simp]
theorem coe_complex_quadricIndex (r : ℂ) :
    (complex.quadricIndex r : ℂ) = r.re / 2 * Complex.I := by
  rw [coe_quadricIndex]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- At the complex place, if the family `l` disintegrates `μ` along the form `J`, then for every
real `s`, half of `l` at the skew element of level `s` is below the fiber measure of
`x ↦ Re (x* J x)`, for Lebesgue measure on `ℝ`, over `s`. -/
theorem IsDisintegration.isLeFiberMeasure_re {J : Matrix ι ι ℂ} {μ : Measure (ι → ℂ)}
    {l : skewAdjoint ℂ → Measure (ι → ℂ)} (hl : complex.IsDisintegration J μ l) (s : ℝ) :
    IsLeFiberMeasure μ volume (fun x ↦ (star x ⬝ᵥ J *ᵥ x).re) s
      ((2 : ℝ≥0∞)⁻¹ • l (complex.quadricIndex s)) := by
  -- read the skew coordinate `β = it` as `2t`, which carries `ν` to half of Lebesgue measure
  let e : skewAdjoint ℂ ≃ₜ ℝ :=
    imaginaryAxisEquiv.symm.toHomeomorph.trans (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero)
  have he_apply (β : skewAdjoint ℂ) : e β = 2 * (β : ℂ).im := by simp [e]
  have he : MeasurePreserving e complex.ν ((2 : ℝ≥0∞)⁻¹ • volume) := by
    refine ⟨e.continuous.measurable, ?_⟩
    have hi : Measurable imaginaryAxisEquiv := imaginaryAxisEquiv.continuous.measurable
    rw [complex_ν, Measure.map_map e.continuous.measurable hi]
    have : (e ∘ imaginaryAxisEquiv) = fun t : ℝ ↦ 2 * t := by
      funext t; simp [he_apply]
    rw [this, Real.map_volume_mul_left two_ne_zero]
    congr 1
    rw [abs_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h := (hl.isLeFiberMeasure complex (complex.quadricIndex s)).comp_homeomorph e he
  have h_map : e ∘ (fun x : ι → ℂ ↦ complex.quadricIndex (star x ⬝ᵥ J *ᵥ x)) =
      fun x ↦ (star x ⬝ᵥ J *ᵥ x).re := by
    funext x
    simp only [Function.comp_apply, he_apply, coe_complex_quadricIndex]
    simp [mul_div_cancel₀]
  have h_pt : e (complex.quadricIndex s) = s := by
    simp [he_apply, coe_complex_quadricIndex, mul_div_cancel₀]
  rw [h_map, h_pt] at h
  exact (isLeFiberMeasure_smul_base_iff (by simp) (by simp)).1 h

end TauCeti.HermitianPlace
