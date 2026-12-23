/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch

/-!
# The mass of a deformed smooth Euclidean sheet

Let `f : ℝᵏ → V` be a `C¹` parametrization near a compact parameter patch `s`, and let `T` be
the oriented current of the sheet, acting on a test form `ω` by the pullback integral
`∫ x in s, ω (f x) (Df(x) e₁, …, Df(x) eₖ)`. Push `T` forward by a smooth proper map `G` of
the ambient space. If `G ∘ f` is injective with injective differential on `s`, the result is
integer-rectifiable and its mass is the `k`-dimensional Hausdorff measure of the deformed patch
`(G ∘ f) '' s`.

## Main results

* `Distribution.isIntegerRectifiable_comp_pullbackCLM`: the deformed current is
  integer-rectifiable.
* `Distribution.mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure`: its mass is the Hausdorff
  measure of the deformed patch.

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
local notation "C" => 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

private theorem exists_comp_pullbackCLM_eq
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G)
    (hi : InjOn (G ∘ f) s) (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    ∃ S : C, IsIntegerRectifiable S ∧ mass S = μHE[k] ((G ∘ f) '' s) ∧
      T ∘L pullbackCLM G hG.contDiffOn
        (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) = S := by
  have hC : ContDiffOn ℝ 1 (G ∘ f) U := (hG.of_le (by simp)).comp_contDiffOn hf
  obtain ⟨S, hS, hmass, hSapply⟩ :=
    exists_isIntegerRectifiable_massMeasure_of_contDiffOn (Ω := ⊤) hs hU hsU hC hi hD
  refine ⟨S, hS, ?_, ?_⟩
  · rw [← massMeasure_univ hS.hasLocallyFiniteMass, hmass]
    refine ((MeasurableEmbedding.subtypeVal (⊤ : Opens V).isOpen.measurableSet).comap_apply _
      univ).trans ?_
    simp
  · ext φ
    rw [ContinuousLinearMap.comp_apply, hT, hSapply]
    refine setIntegral_congr_fun hs.measurableSet fun x hx ↦ ?_
    rw [pullbackCLM_apply_of_mem _ (by simp : f x ∈ (⊤ : Opens V)),
      fderiv_comp x (hG.differentiable (by simp) (f x))
        ((hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt one_ne_zero)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.coe_comp, Function.comp_assoc, Function.comp_apply]

/-- The pushforward by a smooth proper map `G` of the oriented current of a compact `C¹` sheet
is integer-rectifiable, if `G ∘ f` is injective with injective differential on the patch. -/
theorem isIntegerRectifiable_comp_pullbackCLM
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G)
    (hi : InjOn (G ∘ f) s) (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    IsIntegerRectifiable (T ∘L pullbackCLM G hG.contDiffOn
      (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) : C) := by
  obtain ⟨S, hS, -, hTS⟩ := exists_comp_pullbackCLM_eq hs hU hsU hf hT hG hp hi hD
  exact hTS ▸ hS

/-- The mass of the pushforward by a smooth proper map `G` of the oriented current of a compact
`C¹` sheet is the Hausdorff measure of the deformed patch, if `G ∘ f` is injective with
injective differential on the patch. -/
theorem mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G)
    (hi : InjOn (G ∘ f) s) (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    mass (T ∘L pullbackCLM G hG.contDiffOn
      (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) : C) = μHE[k] ((G ∘ f) '' s) := by
  obtain ⟨S, -, hmass, hTS⟩ := exists_comp_pullbackCLM_eq hs hU hsU hf hT hG hp hi hD
  rw [hTS, hmass]

end Distribution
