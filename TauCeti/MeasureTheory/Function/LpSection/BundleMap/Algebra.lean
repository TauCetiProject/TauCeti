/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.MeasureTheory.Function.LpSection.LpSMul
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sums, multiples and adjoints of the operators of bundle maps

Let `A y : E (ψ y) →L[𝕜] E' y` be an essentially bounded a.e.-strongly measurable bundle map
covering a measure-preserving map `ψ` from `ν` to `μ`. Its operator
`s ↦ (y ↦ A y (s (ψ y)))` from `Lᵖ(E, μ)` to `Lᵖ(E', ν)` is `TauCeti.LpSection.compBundleMap`. This
file shows that the operator depends linearly on `A`, also over the ring `L^∞(ν)`:

* the operator of `y ↦ A y + A₂ y` is the sum of the operators
  (`TauCeti.LpSection.compBundleMap_add`);
* the operator of `y ↦ c • A y` is `c` times the operator
  (`TauCeti.LpSection.compBundleMap_const_smul`), and for `φ ∈ L^∞(ν)` the operator of
  `y ↦ φ y • A y` is the operator of `A` followed by multiplication by `φ`
  (`TauCeti.LpSection.compBundleMap_smul`). In particular, multiplication by `φ` is the operator of
  the bundle map `x ↦ φ x • id` (`TauCeti.LpSection.compBundleMap_smul_id`).

For bundles over the same base whose fibres carry inner products, `E` having finite rank, the
adjoint on `L²` sections of the operator of `A x : E x →L[𝕜] E' x` is the operator of the fibrewise
adjoints `x ↦ (A x)†` (`TauCeti.LpSection.adjoint_compBundleMap`).

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the `L²` spaces
  of sections.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, §XIII.16
  (decomposable operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace TauCeti

section Normed

variable {𝕜 M N F F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  {E' : N → Type*} [∀ y, NormedAddCommGroup (E' y)] [∀ y, NormedSpace 𝕜 (E' y)]
  [MeasurableSpace N] {ν : Measure N} {ψ : N → M} {A A₂ : ∀ y, E (ψ y) →L[𝕜] E' y}

/-- The sum of essentially bounded bundle maps is essentially bounded. -/
theorem exists_ae_norm_add_le (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (hA₂C : ∃ C, ∀ᵐ y ∂ν, ‖A₂ y‖ ≤ C) :
    ∃ C, ∀ᵐ y ∂ν, ‖A y + A₂ y‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := hAC
  obtain ⟨C₂, h₂⟩ := hA₂C
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  exact norm_add_le_of_le hy₁ hy₂

/-- A scalar multiple of an essentially bounded bundle map is essentially bounded. -/
theorem exists_ae_norm_const_smul_le (c : 𝕜) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) :
    ∃ C, ∀ᵐ y ∂ν, ‖c • A y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hAC
  exact ⟨‖c‖ * C, hC.mono fun y hy ↦ (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg c))⟩

/-- The product of an `L^∞` function and an essentially bounded bundle map is essentially
bounded. -/
theorem exists_ae_norm_smul_le (φ : Lp 𝕜 ∞ ν) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) :
    ∃ C, ∀ᵐ y ∂ν, ‖φ y • A y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hAC
  refine ⟨‖φ‖ * C, ?_⟩
  filter_upwards [Lp.ae_norm_le_norm_top φ, hC] with y h₁ h₂
  exact (norm_smul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))

namespace LpSection

variable [TopologicalSpace M] [TopologicalSpace N] [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} [SecondCountableTopology M] [OpensMeasurableSpace N] [SecondCountableTopology N]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hψ : MeasurePreserving ψ ν μ) (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
  (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)

/-- The operator of a sum of bundle maps is the sum of their operators. -/
theorem compBundleMap_add (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A₂)
    (hA₂C : ∃ C, ∀ᵐ y ∂ν, ‖A₂ y‖ ≤ C) :
    compBundleMap p hψ (fun y ↦ A y + A₂ y) (hA.add hA₂) (exists_ae_norm_add_le hAC hA₂C) =
      compBundleMap p hψ A hA hAC + compBundleMap p hψ A₂ hA₂ hA₂C := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  rw [_root_.add_apply]
  filter_upwards [coeFn_compBundleMap hψ (hA.add hA₂) (exists_ae_norm_add_le hAC hA₂C) f,
    coeFn_add (compBundleMap p hψ A hA hAC f) (compBundleMap p hψ A₂ hA₂ hA₂C f),
    coeFn_compBundleMap hψ hA hAC f, coeFn_compBundleMap hψ hA₂ hA₂C f] with y h h' h₁ h₂
  rw [h, h', h₁, h₂, _root_.add_apply]

/-- The operator of a scalar multiple of a bundle map is the multiple of its operator. -/
theorem compBundleMap_const_smul (c : 𝕜) :
    compBundleMap p hψ (fun y ↦ c • A y) (hA.smul aestronglyMeasurable_const)
        (exists_ae_norm_const_smul_le c hAC) = c • compBundleMap p hψ A hA hAC := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  rw [_root_.smul_apply]
  filter_upwards [coeFn_compBundleMap hψ (hA.smul (aestronglyMeasurable_const (b := c)))
      (exists_ae_norm_const_smul_le c hAC) f,
    coeFn_smul (compBundleMap p hψ A hA hAC f) c, coeFn_compBundleMap hψ hA hAC f] with y h h' h₁
  rw [h, h', h₁, _root_.smul_apply]

/-- For `φ ∈ L^∞(ν)`, the operator of the bundle map `y ↦ φ y • A y` is the operator of `A` followed
by multiplication by `φ`. -/
theorem compBundleMap_smul (φ : Lp 𝕜 ∞ ν) :
    compBundleMap p hψ (fun y ↦ φ y • A y) (hA.smul (Lp.aestronglyMeasurable φ))
        (exists_ae_norm_smul_le φ hAC) =
      lpSMulL 𝕜 F' E' p ν φ ∘L compBundleMap p hψ A hA hAC := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply]
  filter_upwards [coeFn_compBundleMap hψ (hA.smul (Lp.aestronglyMeasurable φ))
      (exists_ae_norm_smul_le φ hAC) f,
    coeFn_lpSMul φ (compBundleMap p hψ A hA hAC f), coeFn_compBundleMap hψ hA hAC f]
    with y h h' h₁
  rw [h, h', h₁, _root_.smul_apply]

/-- Multiplication by an essentially bounded function `φ` is the operator of the bundle map
`x ↦ φ x • id`. -/
theorem compBundleMap_smul_id (φ : Lp 𝕜 ∞ μ) :
    compBundleMap p (.id μ) (fun x ↦ φ x • ContinuousLinearMap.id 𝕜 (E x))
      ((AEStronglyMeasurableBundleMap.id 𝕜 F E μ).smul (Lp.aestronglyMeasurable φ))
      (exists_ae_norm_smul_le φ
        ⟨1, ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩) = lpSMulL 𝕜 F E p μ φ :=
  (compBundleMap_smul (.id μ) (.id 𝕜 F E μ)
    ⟨1, ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩ φ).trans <| by
      rw [compBundleMap_id, ContinuousLinearMap.comp_id]

end LpSection

end Normed

/-! ### Fibrewise adjoints -/

section Inner

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [MeasurableSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  [∀ x, CompleteSpace (E x)]
  {E' : B → Type*} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
  [∀ x, CompleteSpace (E' x)] {μ : Measure B} {A : ∀ x, E x →L[𝕜] E' x}

/-- The fibrewise adjoint of an essentially bounded bundle map is essentially bounded. -/
theorem exists_ae_norm_adjoint_le (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    ∃ C, ∀ᵐ x ∂μ, ‖ContinuousLinearMap.adjoint (A x)‖ ≤ C :=
  hAC.imp fun _ hC ↦ hC.mono fun x hx ↦ by rwa [LinearIsometryEquiv.norm_map]

namespace LpSection

variable [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] [FiniteDimensional 𝕜 F]
  (hA : AEStronglyMeasurableBundleMap 𝕜 F F' id μ A) (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C)

/-- For `L²` sections, `⟪A f, g⟫ = ⟪f, A† g⟫`, with `A†` the bundle map of fibrewise adjoints. -/
theorem inner_compBundleMap_left (f : LpSection 𝕜 F E 2 μ) (g : LpSection 𝕜 F' E' 2 μ) :
    ⟪compBundleMap 2 (.id μ) A hA hAC f, g⟫_𝕜 =
      ⟪f, compBundleMap 2 (.id μ) (fun x ↦ ContinuousLinearMap.adjoint (A x)) hA.adjoint
        (exists_ae_norm_adjoint_le hAC) g⟫_𝕜 := by
  rw [inner_def, inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_compBundleMap (.id μ) hA hAC f,
    coeFn_compBundleMap (.id μ) hA.adjoint (exists_ae_norm_adjoint_le hAC) g] with x h₁ h₂
  rw [h₁, h₂]
  exact (ContinuousLinearMap.adjoint_inner_right (A x) (f x) (g x)).symm

/-- **The adjoint of the operator of a bundle map** over the identity of the base, on `L²` sections,
is the operator of the fibrewise adjoints. -/
theorem adjoint_compBundleMap [CompleteSpace (LpSection 𝕜 F' E' 2 μ)] :
    ContinuousLinearMap.adjoint (compBundleMap 2 (.id μ) A hA hAC) =
      compBundleMap 2 (.id μ) (fun x ↦ ContinuousLinearMap.adjoint (A x)) hA.adjoint
        (exists_ae_norm_adjoint_le hAC) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  have h := congrArg (starRingEnd 𝕜) (inner_compBundleMap_left hA hAC f g)
  rw [inner_conj_symm, inner_conj_symm] at h
  exact h.symm

end LpSection

end Inner

end TauCeti
