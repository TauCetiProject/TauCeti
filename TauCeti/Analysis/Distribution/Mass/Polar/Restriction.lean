/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Extension
public import TauCeti.Analysis.Distribution.Mass.Polar.Density

/-!
# The polar decomposition of a Borel restriction

Let `T` be a current of locally finite mass on an open set `Ω`, with mass measure `‖T‖` and polar
density `τ` (`Distribution.polarDensity`). The representation `T φ = ∫ τ(x) (φ x) d‖T‖` of `T` on
test functions extends to the integrable fields: the extension of `T` to `L¹(‖T‖; F)` is
integration of `τ`. In particular the Borel restriction `T ⌞ A` is integration of `τ` over `A`.

## Main declarations

* `Distribution.extendL1_apply_eq_integral_polarDensity`: the extension of `T` to `L¹(‖T‖; F)`.
* `Distribution.massRestrict_apply_eq_setIntegral_polarDensity`: the restriction `T ⌞ A`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set TestFunction
open scoped Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}
  {T : 𝓓(Ω, F) →L[ℝ] ℝ}

/-- The pairing of an integrable field with the polar density is integrable. -/
theorem integrable_polarDensity_apply_of_integrable
    (hT : HasLocallyFiniteMass T) {f : Ω → F} (hf : Integrable f (massMeasure T)) :
    Integrable (fun x ↦ polarDensity T x (f x)) (massMeasure T) :=
  hf.norm.mono' ((ContinuousLinearMap.id ℝ (StrongDual ℝ F)).aestronglyMeasurable_comp₂
    (measurable_polarDensity (T := T)).aestronglyMeasurable hf.aestronglyMeasurable)
    ((ae_norm_polarDensity_eq_one hT).mono fun x hx ↦ by
      simpa [hx] using (polarDensity T x).le_opNorm (f x))

/-- The extension of `T` to `L¹(‖T‖; F)` is integration of the polar density. -/
theorem extendL1_apply_eq_integral_polarDensity (hT : HasLocallyFiniteMass T)
    (f : Lp F 1 (massMeasure T)) :
    extendL1 T f = ∫ x, polarDensity T x (f x) ∂massMeasure T := by
  have hint (f : Lp F 1 (massMeasure T)) :=
    integrable_polarDensity_apply_of_integrable hT (L1.integrable_coeFn f)
  -- Integration against the polar density is a continuous functional on `L¹`.
  let S : Lp F 1 (massMeasure T) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, polarDensity T x (f x) ∂massMeasure T
      map_add' := fun f g ↦ by
        rw [← integral_add (hint f) (hint g)]
        exact integral_congr_ae ((Lp.coeFn_add f g).mono fun x hx ↦ by
          simp only [hx, Pi.add_apply, map_add])
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun x hx ↦ by
          simp only [hx, Pi.smul_apply, map_smul, smul_eq_mul]) } 1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_le_of_norm_le (L1.integrable_coeFn f).norm
        ((ae_norm_polarDensity_eq_one hT).mono fun x hx ↦ by
          simpa [hx] using (polarDensity T x).le_opNorm (f x))
  refine congr($(extendL1_unique hT S fun φ ↦ ?_) f)
  rw [apply_eq_integral_polarDensity hT φ]
  exact integral_congr_ae ((TestFunction.coeFn_toLp (p := 1) φ).mono fun x hx ↦ by simp only [hx])

/-- **The polar decomposition of a Borel restriction.** `(T ⌞ A) φ = ∫_A τ(x) (φ x) d‖T‖`, where
`τ` is the polar density of `T`. -/
theorem massRestrict_apply_eq_setIntegral_polarDensity (hT : HasLocallyFiniteMass T) {A : Set Ω}
    (hA : MeasurableSet A) (φ : 𝓓(Ω, F)) :
    massRestrict T hA φ = ∫ x in A, polarDensity T x (φ x) ∂massMeasure T := by
  rw [massRestrict_apply, extendL1_apply_eq_integral_polarDensity hT,
    TestFunction.indicatorToLp_apply, ← integral_indicator hA]
  refine integral_congr_ae ((MemLp.coeFn_toLp ((TestFunction.memLp_subtype (p := 1) φ).indicator
    hA.nullMeasurableSet)).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

end Distribution
