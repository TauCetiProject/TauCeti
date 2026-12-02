/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.Distribution.Support
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Cutoff convolution of distributions with locally integrable kernels

For a locally integrable scalar kernel `K₀ : E → ℝ` with respect to an `SFinite` left-invariant
measure `μ` and a smooth cutoff test function `χ : 𝓓(Ω, ℝ)`, the test-function operator
`TestFunction.cutoffConvolutionCLM χ hK₀ : 𝓓(Ω', ℝ) →L[ℝ] 𝓓(Ω, ℝ)` sends `φ` to
`x ↦ χ x • (K₀ ⋆ φ) x`. Its transpose `Distribution.cutoffConvolutionCLM χ hK₀` is the continuous
linear map `𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω', F)` sending a distribution `T` on `Ω` to the distribution
`φ ↦ T (χ • (K₀ ⋆ φ))` on `Ω'`. For a symmetric kernel `K₀` (such as a Newtonian potential kernel)
and a cutoff `χ` equal to `1` near the compact support of `T`, this is the distributional
convolution `K₀ ⋆ (χ T)` on `Ω'`.

## Main declarations

* `Distribution.cutoffConvolutionCLM`: the transpose of `TestFunction.cutoffConvolutionCLM` as a
  continuous linear map `𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω', F)`, with `Distribution.cutoffConvolutionCLM_apply`
  and `Distribution.coe_cutoffConvolutionCLM`.
* `Distribution.cutoffConvolutionCLM_zero`, `Distribution.cutoffConvolutionCLM_add`,
  `Distribution.cutoffConvolutionCLM_neg`, `Distribution.cutoffConvolutionCLM_sub`,
  `Distribution.cutoffConvolutionCLM_smul`: linearity in the cutoff `χ`.
* `Distribution.mapCLM_cutoffConvolutionCLM`: cutoff convolution commutes with applying a continuous
  linear map to the values of `T`.
* `Distribution.cutoffConvolutionCLM_congr`: cutoff convolution depends on `χ` only through its
  germ along `dsupport T`.
* `Distribution.convolutionOfSupport`: the cutoff-independent convolution with the reflected kernel
  `Ǩ₀ ⋆ T` on `Ω'` (equal to `K₀ ⋆ T` when `K₀` is even) for compactly supported `T`, with
  `Distribution.convolutionOfSupport_eq_cutoffConvolutionCLM`,
  `Distribution.convolutionOfSupport_apply`, linearity, and
  `Distribution.mapCLM_convolutionOfSupport`.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I*][hormander2003],
  §4.1–4.2 (convolution of distributions with compact support).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]
  {Ω Ω' : Opens E} {K₀ : E → ℝ} {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]

/-- The transpose of `TestFunction.cutoffConvolutionCLM`: for a smooth cutoff `χ : 𝓓(Ω, ℝ)` and a
locally integrable scalar kernel `K₀`, the continuous linear map `𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω', F)`
sending a distribution `T` to `φ ↦ T (χ • (K₀ ⋆ φ))`. -/
def cutoffConvolutionCLM (χ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) :
    𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω', F) :=
  (TestFunction.cutoffConvolutionCLM (Ω' := Ω') χ hK₀).precompCompactConvergenceCLM F

@[simp]
theorem cutoffConvolutionCLM_apply (χ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ)
    (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω', ℝ)) :
    cutoffConvolutionCLM χ hK₀ T φ = T (TestFunction.cutoffConvolutionCLM χ hK₀ φ) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- As a function on test functions, `cutoffConvolutionCLM χ hK₀ T` is `T` composed with
`TestFunction.cutoffConvolutionCLM χ hK₀`. -/
theorem coe_cutoffConvolutionCLM (χ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) (T : 𝓓'(Ω, F)) :
    ⇑(cutoffConvolutionCLM (Ω' := Ω') χ hK₀ T) = ⇑T ∘ ⇑(TestFunction.cutoffConvolutionCLM χ hK₀) :=
  funext (cutoffConvolutionCLM_apply χ hK₀ T)

/-- Cutoff convolution with the zero cutoff vanishes. -/
@[simp]
theorem cutoffConvolutionCLM_zero (hK₀ : LocallyIntegrable K₀ μ) :
    cutoffConvolutionCLM (Ω' := Ω') (F := F) (0 : 𝓓(Ω, ℝ)) hK₀ = 0 := by ext T φ; simp

/-- Cutoff convolution is additive in the cutoff. -/
@[simp]
theorem cutoffConvolutionCLM_add (χ₁ χ₂ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) :
    cutoffConvolutionCLM (Ω' := Ω') (F := F) (χ₁ + χ₂) hK₀ =
      cutoffConvolutionCLM χ₁ hK₀ + cutoffConvolutionCLM χ₂ hK₀ := by ext T φ; simp

/-- Cutoff convolution commutes with negation of the cutoff. -/
@[simp]
theorem cutoffConvolutionCLM_neg (χ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) :
    cutoffConvolutionCLM (Ω' := Ω') (F := F) (-χ) hK₀ = -cutoffConvolutionCLM χ hK₀ := by
  ext T φ; simp

/-- Cutoff convolution commutes with subtraction of cutoffs. -/
@[simp]
theorem cutoffConvolutionCLM_sub (χ₁ χ₂ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) :
    cutoffConvolutionCLM (Ω' := Ω') (F := F) (χ₁ - χ₂) hK₀ =
      cutoffConvolutionCLM χ₁ hK₀ - cutoffConvolutionCLM χ₂ hK₀ := by ext T φ; simp

/-- Cutoff convolution commutes with scalar multiplication of the cutoff. -/
@[simp]
theorem cutoffConvolutionCLM_smul (c : ℝ) (χ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) :
    cutoffConvolutionCLM (Ω' := Ω') (F := F) (c • χ) hK₀ = c • cutoffConvolutionCLM χ hK₀ := by
  ext T φ; simp

/-- Cutoff convolution commutes with applying a continuous linear map to the values of `T`. -/
theorem mapCLM_cutoffConvolutionCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    [TopologicalSpace F'] [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']
    (A : F →L[ℝ] F') (χ : 𝓓(Ω, ℝ)) (hK₀ : LocallyIntegrable K₀ μ) (T : 𝓓'(Ω, F)) :
    mapCLM A (cutoffConvolutionCLM (Ω' := Ω') χ hK₀ T) =
      cutoffConvolutionCLM χ hK₀ (mapCLM A T) := by ext φ; simp

/-- Two cutoffs that agree on a neighbourhood of `dsupport T` define the same cutoff convolution. -/
theorem cutoffConvolutionCLM_congr {χ₁ χ₂ : 𝓓(Ω, ℝ)}
    (hK₀ : LocallyIntegrable K₀ μ) {T : 𝓓'(Ω, F)}
    (hχ : (χ₁ : E → ℝ) =ᶠ[𝓝ˢ (dsupport T)] χ₂) :
    cutoffConvolutionCLM (Ω' := Ω') χ₁ hK₀ T = cutoffConvolutionCLM χ₂ hK₀ T := by
  ext φ
  simp only [cutoffConvolutionCLM_apply]
  refine Distribution.map_eq_map_of_eventuallyEq T ?_
  filter_upwards [hχ] with x hx
  simp [hx]

section ConvolutionOfSupport

open Classical in
/-- The cutoff-independent convolution with the reflected kernel `Ǩ₀ ⋆ T` (equal to `K₀ ⋆ T` when
`K₀` is even) on `Ω'` of a compactly supported distribution `T` on `Ω` with a locally integrable
scalar kernel `K₀`: defined by choosing any test cutoff `χ` equal to `1` near `dsupport T` and
applying `cutoffConvolutionCLM χ hK₀`, and `0` when no such cutoff exists. -/
def convolutionOfSupport (T : 𝓓'(Ω, F)) (hK₀ : LocallyIntegrable K₀ μ) : 𝓓'(Ω', F) :=
  if h : ∃ χ : 𝓓(Ω, ℝ), ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1 then
    cutoffConvolutionCLM h.choose hK₀ T
  else 0

/-- **Evaluation at any admissible cutoff.** For any cutoff `χ : 𝓓(Ω, ℝ)` equal to `1` on a
neighbourhood of `dsupport T`, `T.convolutionOfSupport hK₀` equals
`cutoffConvolutionCLM χ hK₀ T`. -/
theorem convolutionOfSupport_eq_cutoffConvolutionCLM (T : 𝓓'(Ω, F)) {χ : 𝓓(Ω, ℝ)}
    (hχ : ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1) (hK₀ : LocallyIntegrable K₀ μ) :
    T.convolutionOfSupport (Ω' := Ω') hK₀ = cutoffConvolutionCLM χ hK₀ T := by
  have hex : ∃ χ' : 𝓓(Ω, ℝ), ∀ᶠ y in 𝓝ˢ (dsupport T), χ' y = 1 := ⟨χ, hχ⟩
  simp only [convolutionOfSupport, hex, ↓reduceDIte]
  refine cutoffConvolutionCLM_congr hK₀ ?_
  filter_upwards [hex.choose_spec, hχ] with y h₁ h₂
  rw [h₁, h₂]

/-- Evaluating `T.convolutionOfSupport hK₀` on a test function `φ` using any cutoff `χ` equal to
`1` near `dsupport T`. -/
theorem convolutionOfSupport_apply (T : 𝓓'(Ω, F)) {χ : 𝓓(Ω, ℝ)}
    (hχ : ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1) (hK₀ : LocallyIntegrable K₀ μ) (φ : 𝓓(Ω', ℝ)) :
    T.convolutionOfSupport hK₀ φ = T (TestFunction.cutoffConvolutionCLM χ hK₀ φ) := by
  rw [convolutionOfSupport_eq_cutoffConvolutionCLM T hχ hK₀, cutoffConvolutionCLM_apply]

/-- When no cutoff equals `1` near `dsupport T`, `convolutionOfSupport` takes the junk value `0`. -/
@[simp]
theorem convolutionOfSupport_eq_zero_of_not_exists (T : 𝓓'(Ω, F)) (hK₀ : LocallyIntegrable K₀ μ)
    (h : ¬∃ χ : 𝓓(Ω, ℝ), ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1) :
    T.convolutionOfSupport (Ω' := Ω') hK₀ = 0 := by
  simp [convolutionOfSupport, h]

/-- The cutoff-independent convolution of the zero distribution vanishes. -/
@[simp]
theorem convolutionOfSupport_zero (hK₀ : LocallyIntegrable K₀ μ) :
    (0 : 𝓓'(Ω, F)).convolutionOfSupport (Ω' := Ω') hK₀ = 0 := by
  rw [convolutionOfSupport_eq_cutoffConvolutionCLM (0 : 𝓓'(Ω, F)) (χ := 0) (by simp) hK₀,
    map_zero]

/-- The cutoff-independent convolution commutes with scalar multiplication of the distribution. -/
@[simp]
theorem convolutionOfSupport_smul (c : ℝ) (T : 𝓓'(Ω, F)) (hK₀ : LocallyIntegrable K₀ μ) :
    (c • T).convolutionOfSupport (Ω' := Ω') hK₀ = c • T.convolutionOfSupport hK₀ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hsupp : dsupport (c • T) = dsupport T := dsupport_smul_of_ne_zero hc ⇑T
  by_cases h : ∃ χ : 𝓓(Ω, ℝ), ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1
  · obtain ⟨χ, hχ⟩ := h
    rw [convolutionOfSupport_eq_cutoffConvolutionCLM (c • T) (by rwa [hsupp]) hK₀,
      convolutionOfSupport_eq_cutoffConvolutionCLM T hχ hK₀, map_smul]
  · rw [convolutionOfSupport_eq_zero_of_not_exists (c • T) hK₀ (by rwa [hsupp]),
      convolutionOfSupport_eq_zero_of_not_exists T hK₀ h, smul_zero]

/-- The cutoff-independent convolution commutes with negation of the distribution. -/
@[simp]
theorem convolutionOfSupport_neg (T : 𝓓'(Ω, F)) (hK₀ : LocallyIntegrable K₀ μ) :
    (-T).convolutionOfSupport (Ω' := Ω') hK₀ = -T.convolutionOfSupport hK₀ := by
  simpa using convolutionOfSupport_smul (-1) T hK₀

/-- On distributions with compact support inside `Ω`, `convolutionOfSupport` is additive. -/
theorem convolutionOfSupport_add {T S : 𝓓'(Ω, F)} (hcT : IsCompact (dsupport T))
    (hΩT : dsupport T ⊆ Ω) (hcS : IsCompact (dsupport S)) (hΩS : dsupport S ⊆ Ω)
    (hK₀ : LocallyIntegrable K₀ μ) :
    (T + S).convolutionOfSupport (Ω' := Ω') hK₀ =
      T.convolutionOfSupport hK₀ + S.convolutionOfSupport hK₀ := by
  by_cases hE : FiniteDimensional ℝ E
  · obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (hcT.union hcS)
      (union_subset hΩT hΩS)
    rw [convolutionOfSupport_eq_cutoffConvolutionCLM (T + S)
        (hχ.filter_mono (nhdsSet_mono (dsupport_add_subset ⇑T ⇑S))) hK₀,
      convolutionOfSupport_eq_cutoffConvolutionCLM T
        (hχ.filter_mono (nhdsSet_mono subset_union_left)) hK₀,
      convolutionOfSupport_eq_cutoffConvolutionCLM S
        (hχ.filter_mono (nhdsSet_mono subset_union_right)) hK₀,
      map_add]
  · ext φ
    simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]

/-- On a distribution with compact support inside `Ω`, postcomposition with a continuous linear
map commutes with `convolutionOfSupport`. -/
theorem mapCLM_convolutionOfSupport {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    [TopologicalSpace F'] [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']
    (A : F →L[ℝ] F') {T : 𝓓'(Ω, F)} (hc : IsCompact (dsupport T)) (hΩ : dsupport T ⊆ Ω)
    (hK₀ : LocallyIntegrable K₀ μ) :
    mapCLM A (T.convolutionOfSupport (Ω' := Ω') hK₀) = (mapCLM A T).convolutionOfSupport hK₀ := by
  by_cases hE : FiniteDimensional ℝ E
  · obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hc hΩ
    rw [convolutionOfSupport_eq_cutoffConvolutionCLM T hχ hK₀,
      convolutionOfSupport_eq_cutoffConvolutionCLM (mapCLM A T)
        (hχ.filter_mono (nhdsSet_mono (dsupport_comp_subset T (map_zero A)))) hK₀,
      mapCLM_cutoffConvolutionCLM]
  · ext φ
    simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]

end ConvolutionOfSupport

end Distribution
