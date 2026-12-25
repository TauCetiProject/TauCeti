/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Measure
public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch

/-!
# The mass of smooth Euclidean sheets and of their deformations

Let `T` be the oriented current on an open set `Ω` of a sheet `f` over a compact parameter patch
`s ⊆ ℝᵏ`, acting on a test form `ω` by the pullback integral
`∫ x in s, ω (f x) (Df(x) e₁, …, Df(x) eₖ)`. If `f` is `C¹` near `s` and injective with injective
differential on `s`, then `T` is integer-rectifiable, its mass measure is the `k`-dimensional
Hausdorff measure on `f '' s`, and its mass is the Hausdorff measure of `f '' s ∩ Ω`.

The pushforward of `T` by a map `G`, smooth on `Ω` and proper from `Ω` to an open set `Ω'`, is the
current of the sheet `G ∘ f` (`Distribution.comp_pullbackCLM_apply_eq_integral`). So the same
three statements hold for the pushforward when `G ∘ f` satisfies the conditions above. The sheet
`f` itself then only has to be differentiable on `s`, and may take values in any normed space.

## Main results

* `Distribution.isIntegerRectifiable_of_contDiffOn`,
  `Distribution.massMeasure_eq_comap_euclideanHausdorffMeasure_of_contDiffOn` and
  `Distribution.mass_eq_euclideanHausdorffMeasure_of_contDiffOn`: the current of a sheet is
  integer-rectifiable, with the mass measure and the mass described above.
* `Distribution.isIntegerRectifiable_comp_pullbackCLM`,
  `Distribution.massMeasure_comp_pullbackCLM_eq_comap_euclideanHausdorffMeasure` and
  `Distribution.mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure`: the same for the pushforward
  of the current of a sheet.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.19, 4.1.28.
* L. Simon, *Lectures on Geometric Measure Theory*, §§9, 39.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

section Sheet

variable {Ω : Opens V}

private theorem isIntegerRectifiable_and_massMeasure_eq_of_contDiffOn
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hi : InjOn f s) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x))
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ)) :
    IsIntegerRectifiable T ∧
      massMeasure T = (μHE[k].restrict (f '' s)).comap ((↑) : Ω → V) := by
  obtain ⟨S, hS, hmass, hSapply⟩ :=
    exists_isIntegerRectifiable_massMeasure_of_contDiffOn (Ω := Ω) hs hU hsU hf hi hD
  have hTS : T = S := ContinuousLinearMap.ext fun φ ↦ (hT φ).trans (hSapply φ).symm
  exact hTS ▸ ⟨hS, hmass⟩

/-- The oriented current of a compact `C¹` sheet, injective with injective differential on the
patch, is integer-rectifiable. -/
theorem isIntegerRectifiable_of_contDiffOn
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hi : InjOn f s) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x))
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ)) :
    IsIntegerRectifiable T :=
  (isIntegerRectifiable_and_massMeasure_eq_of_contDiffOn hs hU hsU hf hi hD hT).1

/-- The mass measure of the oriented current of a compact `C¹` sheet, injective with injective
differential on the patch, is the Hausdorff measure on the sheet. -/
theorem massMeasure_eq_comap_euclideanHausdorffMeasure_of_contDiffOn
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hi : InjOn f s) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x))
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ)) :
    massMeasure T = (μHE[k].restrict (f '' s)).comap ((↑) : Ω → V) :=
  (isIntegerRectifiable_and_massMeasure_eq_of_contDiffOn hs hU hsU hf hi hD hT).2

/-- The mass of the oriented current of a compact `C¹` sheet, injective with injective
differential on the patch, is the Hausdorff measure of the part of the sheet in `Ω`. -/
theorem mass_eq_euclideanHausdorffMeasure_of_contDiffOn
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hi : InjOn f s) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x))
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ)) :
    mass T = μHE[k] (f '' s ∩ Ω) := by
  have hrect := isIntegerRectifiable_of_contDiffOn hs hU hsU hf hi hD hT
  rw [← massMeasure_univ hrect.hasLocallyFiniteMass,
    massMeasure_eq_comap_euclideanHausdorffMeasure_of_contDiffOn hs hU hsU hf hi hD hT]
  refine (comap_subtypeVal_apply Ω.isOpen.measurableSet _ _).trans ?_
  rw [image_univ, Subtype.range_coe, Measure.restrict_apply Ω.isOpen.measurableSet, inter_comm]

end Sheet

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {Ω' : Opens V}
  {G : E → V} {hG : ContDiffOn ℝ (⊤ : ℕ∞) G Ω}
  {hGp : ∀ K : Set V, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ G ⁻¹' K)}

/-- The pushforward by `G` of the oriented current of a sheet `f` is integer-rectifiable, if
`G ∘ f` is `C¹` near the compact patch and injective with injective differential on it. -/
theorem isIntegerRectifiable_comp_pullbackCLM
    {f : D → E} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfΩ : MapsTo f s Ω)
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (hC : ContDiffOn ℝ 1 (G ∘ f) U) (hi : InjOn (G ∘ f) s)
    (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    IsIntegerRectifiable (T ∘L pullbackCLM G hG hGp) :=
  isIntegerRectifiable_of_contDiffOn hs hU hsU hC hi hD
    (comp_pullbackCLM_apply_eq_integral (ae_restrict_of_forall_mem hs.measurableSet hf)
      (ae_restrict_of_forall_mem hs.measurableSet hfΩ) hT)

/-- The mass measure of the pushforward by `G` of the oriented current of a sheet `f` is the
Hausdorff measure on the deformed sheet, if `G ∘ f` is `C¹` near the compact patch and injective
with injective differential on it. -/
theorem massMeasure_comp_pullbackCLM_eq_comap_euclideanHausdorffMeasure
    {f : D → E} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfΩ : MapsTo f s Ω)
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (hC : ContDiffOn ℝ 1 (G ∘ f) U) (hi : InjOn (G ∘ f) s)
    (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    massMeasure (T ∘L pullbackCLM G hG hGp) =
      (μHE[k].restrict ((G ∘ f) '' s)).comap ((↑) : Ω' → V) :=
  massMeasure_eq_comap_euclideanHausdorffMeasure_of_contDiffOn hs hU hsU hC hi hD
    (comp_pullbackCLM_apply_eq_integral (ae_restrict_of_forall_mem hs.measurableSet hf)
      (ae_restrict_of_forall_mem hs.measurableSet hfΩ) hT)

/-- The mass of the pushforward by `G` of the oriented current of a sheet `f` is the Hausdorff
measure of the part of the deformed sheet in `Ω'`, if `G ∘ f` is `C¹` near the compact patch and
injective with injective differential on it. -/
theorem mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure
    {f : D → E} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfΩ : MapsTo f s Ω)
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (hC : ContDiffOn ℝ 1 (G ∘ f) U) (hi : InjOn (G ∘ f) s)
    (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    mass (T ∘L pullbackCLM G hG hGp) = μHE[k] ((G ∘ f) '' s ∩ Ω') :=
  mass_eq_euclideanHausdorffMeasure_of_contDiffOn hs hU hsU hC hi hD
    (comp_pullbackCLM_apply_eq_integral (ae_restrict_of_forall_mem hs.measurableSet hf)
      (ae_restrict_of_forall_mem hs.measurableSet hfΩ) hT)

end Pushforward

end Distribution
