/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.CompactSupport
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.ChartQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Map

/-!
# Chart quantizations of weakly parameter-dependent symbols on a vector bundle

Let `E` be a smooth complex vector bundle with finite-dimensional model fibre `V` over a manifold
`M` modelled on `ℝⁿ`. For finitely many charts `eᵢ`, trivializations `tᵢ` of `E` over their sources,
cutoffs `φᵢ` and `θᵢ` and weakly parameter-dependent symbols `Aᵢ` with values in the operators on
`V`, this file shows that the patched quantizations

`u ↦ ∑ᵢ tᵢ⁻¹ ((θᵢ · Op(Aᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))) ∘ eᵢ)`

(`TauCeti.sectionPatchedSymbolQuantization`) form a weakly parametric pseudodifferential operator on
the sections of `E`, of the same frequency order and anisotropy as the symbols
(`sectionPatchedSymbolQuantization_mem_sectionWeakParameterPseudodifferentialOperators` in the
namespace `TauCeti`). So operators built from symbols in charts and frames, such as the parametrices
of a resolvent, belong to the class `TauCeti.sectionWeakParameterPseudodifferentialOperators`, whose
definition uses no choice of charts or frames.

In a basis of `V` the patched quantization is a finite sum of scalar quantizations of the entries of
the `Aᵢ`, placed between cut-off frames of `E`
(`TauCeti.sectionPatchedSymbolQuantization_eq_sum_patchedSymbolQuantization`). These frames do not
depend on `r`, and the scalar quantizations are weakly parametric
(`TauCeti.patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators`).

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.32 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- **Quantizations in charts and frames are weakly parametric pseudodifferential operators.** Let
`Aᵢ` be weakly parameter-dependent symbols of frequency order `m` and anisotropy `d` on open sets
`Rᵢ`, with compact spatial support and values in the operators on the model fibre of `E`, for
finitely many charts `eᵢ` and trivializations `tᵢ` of `E` over their sources. On every open set `R`
of parameters contained in all the `Rᵢ`, the patched quantization
`u ↦ ∑ᵢ tᵢ⁻¹ ((θᵢ · Op(Aᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))) ∘ eᵢ)` is a weakly parametric pseudodifferential
operator of frequency order `m` and anisotropy `d` on the sections of `E`. -/
theorem sectionPatchedSymbolQuantization_mem_sectionWeakParameterPseudodifferentialOperators
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : Opens ℂ} {R' : ι → Opens ℂ} (hR : ∀ i, R ≤ R' i) {d m : ℝ}
    (A : ∀ i, WeakParameterSymbol n (R' i) V V d m) (hA : ∀ i, (A i).HasCompactSpatialSupport) :
    (fun r : R ↦ sectionPatchedSymbolQuantization he hE φ θ
        (fun i ↦ (A i).toSymbol (hR i r.property)) fun i ↦ (hA i).toSymbol (hR i r.property)) ∈
      sectionWeakParameterPseudodifferentialOperators R d m := by
  choose ρ hρ hρ1 using fun i ↦ (e i).exists_tsupport_subset_source_and_eq_one (he i) (φ i) (θ i)
  set b := Module.finBasis ℂ V
  -- In the basis `b`, a finite sum of scalar quantizations of entries between cut-off frames.
  have hsum : (fun r : R ↦ sectionPatchedSymbolQuantization he hE φ θ
      (fun i ↦ (A i).toSymbol (hR i r.property)) fun i ↦ (hA i).toSymbol (hR i r.property)) =
      ∑ i, ∑ k, ∑ j, fun r : R ↦ (LinearMap.toSpanSingleton _ _ ((t i).cutoffFrameSection (ρ i)
        ((hρ i).trans (hE i)) (b j))).restrictScalars ℂ ∘ₗ
          patchedSymbolQuantization (ι := Unit) (fun _ ↦ he i) (fun _ ↦ φ i) (fun _ ↦ θ i)
            (fun _ ↦ ((A i).map (Symbol.entryMapL (b.coord j).toContinuousLinearMap
              (b k))).toSymbol (hR i r.property)) ∘ₗ
          (t i).cutoffFrameCoeff (ρ i) ((hρ i).trans (hE i))
            (b.coord k).toContinuousLinearMap := by
    funext r
    rw [sectionPatchedSymbolQuantization_eq_sum_patchedSymbolQuantization he hE φ θ _ _ b
      (fun i ↦ (hρ i).trans (hE i)) hρ1]
    simp only [Finset.sum_apply, WeakParameterSymbol.toSymbol_map,
      Symbol.entryMap_eq_restrictScalars]
  rw [hsum]
  exact sum_mem fun i _ ↦ sum_mem fun k _ ↦ sum_mem fun j _ ↦
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionWeakParameterPseudodifferentialOperators
      (patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators _ _ _
        (fun _ ↦ hR i) _) (t i) _ _ _ _

end TauCeti
