/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification.Frame

/-!
# Chart quantizations of matrix symbols on the Sobolev scale of a complexified bundle

Let `V` be a real vector bundle with model fibre `F` and `b` a basis of `F`. The smooth sections of
the complexification `ℂ ⊗ V` are read in a chart through a real frame `t` along `b`, as functions
with values in `ℂ^ι` (`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`,
`OpenPartialHomeomorph.sectionComplexCutoffPullback`), while the Sobolev scale of the complex
bundle `ℂ ⊗ V` reads them through the complexified frames along the complexified basis `b_ℂ`
(`Module.Basis.complexification`). This file compares the chart quantizations of matrix symbols
in the two readings.

A matrix symbol `A` on `ℂ^ι` is transported to `F_ℂ` by the coordinates along `b_ℂ`, and the
entries of the transported symbol along `b_ℂ` are those of `A`
(`TauCeti.sum_quantizeSchwartzValue_map_entryMap_complexification`). Hence the chart quantization on
the Sobolev scale of the transported symbols, through the complexified frames, is on smooth sections
the operator `u ↦ ∑ᵢ (the pullback through θᵢ of Op(Aᵢ) (ψ₀ᵢ · tᵢ(u ∘ eᵢ⁻¹)))` built from the real
frames (`TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`).

## Main results

* `TauCeti.sum_quantizeSchwartzValue_map_entryMap_complexification`: the entries along `b_ℂ` of a
  transported matrix symbol.
* `TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`: the chart quantization
  on the Sobolev scale of transported matrix symbols, on smooth sections of `ℂ ⊗ V`.
-/

public section

noncomputable section

open Bundle Finset Set OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

/-- The isomorphism `ℂ^ι ≃ F_ℂ` of the coordinates along the complexified basis `b`. -/
local notation "𝔟" => b.complexification.equivFunL.symm

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr 𝔟 𝔟 :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))


namespace TauCeti

/-! ### Entries of transported symbols -/

omit [T2Space M] in
/-- The scalar quantizations of the entries along the complexified basis of a matrix symbol
transported to `F_ℂ`, applied to the components of `f`, add up to the components of the
quantization of the matrix symbol on `f`. -/
theorem sum_quantizeSchwartzValue_map_entryMap_complexification {m : ℝ}
    (A : Symbol n (ι → ℂ) (ι → ℂ) m) (f : 𝓢(CoordinateSpace n, ι → ℂ)) (y : CoordinateSpace n)
    (l : ι) :
    ∑ k, quantizeSchwartzValue ((A.map Φ).map (Symbol.entryMap
        (b.complexification.coord l).toContinuousLinearMap (b.complexification k))).coefficient
      (f.postcompCLM (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k)) y =
      quantizeSchwartzValue A.coefficient f y l := by
  classical
  have hf (k : ι) : f.postcompCLM (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k) =
      (f.postcompCLM (𝔟 : (ι → ℂ) →L[ℂ] Complexification F)).postcompCLM
        (b.complexification.coord k).toContinuousLinearMap := by
    ext z
    simp [Finsupp.single_apply, apply_ite Complex.ofReal]
  simp only [hf]
  rw [← Symbol.apply_quantizeSchwartzValue_eq_sum, Symbol.coefficient_map_arrowCongr,
    quantizeSchwartzValue_arrowCongr]
  simp [Finsupp.single_apply, apply_ite Complex.ofReal]

/-! ### Chart quantizations of transported symbols on smooth sections -/

section Smooth

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : γ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  (ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)

/-- **Chart quantizations of matrix symbols on the sections of `ℂ ⊗ V`.** Read `H^r(M; ℂ ⊗ V)`
through chart and frame data whose cutoffs add up to `1`. Let `Aᵢ` be symbols with values in
matrices `ℂ^ι → ℂ^ι` and compact spatial support in charts `eᵢ`, over whose sources `V` has frames
`tᵢ`, and let `ρᵢ` be supported in the base set of `tᵢ` and equal to `1` on `eᵢ⁻¹(supp θᵢ)` and
`eᵢ⁻¹(supp ψ₀ᵢ)`. Transported to `F_ℂ` by the coordinates along the complexified basis `b`, their
chart quantization on the Sobolev scale through `θᵢ`, `ψ₀ᵢ` and the complexified frames sends a
smooth section `u` of `ℂ ⊗ V` to the sum over `i` of the pullbacks through `θᵢ` of
`Op(Aᵢ) (ψ₀ᵢ · tᵢ(u ∘ eᵢ⁻¹))`, read with the real frames `tᵢ`
(`OpenPartialHomeomorph.sectionComplexCutoffPullback`). -/
theorem sectionChartSobolevQuantization_map_toSectionChartSobolevSpace
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    (θ ψ₀ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ i ((e i).symm y) = 1) {m : ℝ}
    (A : γ → Symbol n (ι → ℂ) (ι → ℂ) m) (hA : ∀ i, (A i).HasCompactSpatialSupport) (r : ℝ)
    (u : Γℂ) :
    sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ ψ₀
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (A i).map Φ) (fun i ↦ (hA i).map Φ) r
        (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification r u) =
      toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (r - m)
        (∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (A i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ₀ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _))) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he₀ t₀ hρ₀ b.complexification he₀
    φ₀ t₀ ρ₀ hρ₀ b.complexification
    he θ ψ₀ _ ρ _ _ ρ _ hφ₀ hρ₀φ₀]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext x
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ (e i).source
  · rw [sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection b (he i) (t i) (ht i)
      (ρ i) (Trivialization.subset_baseSet_complexification t hρ i) (θ i) (hρθ i) _ hx]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [complexCutoffPullback_apply_of_mem _ _ _ hx, ContMDiffMap.coe_ofContDiff,
      cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification b (he i) (t i) (ht i) (ρ i)
        (Trivialization.subset_baseSet_complexification t hρ i) (ψ₀ i) (hρψ₀ i), ← Finset.sum_smul,
      ← Finset.mul_sum,
      sum_quantizeSchwartzValue_map_entryMap_complexification, Complex.real_smul]
  · simp [complexCutoffPullback_apply_of_notMem _ _ _ hx,
      sectionComplexCutoffPullback_apply_of_notMem _ _ _ _ _ _ hx]

end Smooth

end TauCeti
