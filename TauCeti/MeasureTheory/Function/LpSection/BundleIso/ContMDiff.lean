/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.BundleIso
public import TauCeti.MeasureTheory.Function.LpSection.BundleIso.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# The unitary of a smooth bundle isomorphism on compactly supported sections

Let `Φ` be a `C^n` isomorphism of vector bundles `E → M` and `E' → N` which covers a
measure-preserving homeomorphism `φ` with `C^n` inverse and is isometric on fibres. The linear
isometric equivalence `Lᵖ(E, μ) ≃ₗᵢ Lᵖ(E', ν)` induced by `Φ` (`TauCeti.LpSection.bundleIsoEquiv`)
sends the class of a compactly supported `C^n` section `s` to the class of the compactly supported
`C^n` section `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))`, where `A x` are the fibre maps of `Φ`
(`TauCeti.LpSection.bundleIsoEquiv_ofCompactlySupported`).

Since `TauCeti.LpSection.bundleIsoEquiv_symm` presents the inverse as the equivalence induced by the
inverse of `Φ`, the same statement applies to the inverse when that of `Φ` is `C^n`.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace TauCeti.LpSection

variable {𝕜 : Type*} [RCLike 𝕜]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace ℝ F']
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [∀ y, Module ℝ (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E']
  {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {ν : Measure N} [IsFiniteMeasureOnCompacts ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ∞ω} {φ : M ≃ₜ N} {A : ∀ x, E x ≃ₗᵢ[𝕜] E' (φ x)}
  {Φ : TotalSpace F E ≃ₜ TotalSpace F' E'}

/-- **Compatibility with smooth sections.** The isometric equivalence of `Lᵖ` sections induced by a
`C^n` isometric bundle isomorphism sends the class of a compactly supported `C^n` section to the
class of its transport, which is again compactly supported and `C^n`. -/
theorem bundleIsoEquiv_ofCompactlySupported (hφμ : MeasurePreserving φ μ ν)
    (hφ : ContMDiff J I n φ.symm) (hΦn : ContMDiff (I.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F')) n Φ)
    (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) (s : ContMDiffSection.compactlySupported I F n E) :
    bundleIsoEquiv p hφμ A Φ hΦ (ofCompactlySupported 𝕜 I p μ s) =
      ofCompactlySupported 𝕜 J p ν ⟨ContMDiffSection.mapBundleIso hφ hΦn hΦ s.val,
        ContMDiffSection.mapBundleIso_mem_compactlySupported hφ hΦn hΦ s.property⟩ := by
  refine (ext_iff _ _).2 ?_
  filter_upwards [coeFn_bundleIsoEquiv hφμ hΦ (ofCompactlySupported 𝕜 I p μ s),
    hφμ.homeomorph_symm.quasiMeasurePreserving.ae
      (coeFn_ofCompactlySupported (𝕜 := 𝕜) (p := p) (μ := μ) s),
    coeFn_ofCompactlySupported (𝕜 := 𝕜) (p := p) (μ := ν)
      ⟨ContMDiffSection.mapBundleIso hφ hΦn hΦ s.val,
        ContMDiffSection.mapBundleIso_mem_compactlySupported hφ hΦn hΦ s.property⟩]
    with y h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContMDiffSection.mapBundleIso_apply]

end TauCeti.LpSection
