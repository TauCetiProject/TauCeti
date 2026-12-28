/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Topology.VectorBundle.BundleMap.Homeomorph

/-!
# Transport of smooth sections along an isometric bundle isomorphism

Let `E → M` and `E' → N` be vector bundles over manifolds, `φ : M ≃ₜ N` a homeomorphism with `C^n`
inverse, and `Φ` a `C^n` map of total spaces covering `φ` which restricts to linear isometric
equivalences `A x : E x ≃ₗᵢ[𝕜] E' (φ x)` of the fibres. A `C^n` section `s` of `E` is carried to the
`C^n` section `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))` of `E'` (`ContMDiffSection.mapBundleIso`). Its closed
support is the image under `φ` of that of `s`, so compactly supported sections are carried to
compactly supported sections.

## Main definitions

* `ContMDiffSection.mapBundleIso`: the transported section.

## Main results

* `ContMDiffSection.tsupport_mapBundleIso`: the closed support of the transported section.
* `ContMDiffSection.mapBundleIso_mem_compactlySupported`: transport preserves compact support.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] {n : ℕ∞ω}
  {φ : M ≃ₜ N} {A : ∀ x, E x ≃ₗᵢ[𝕜] E' (φ x)} {Φ : TotalSpace F E → TotalSpace F' E'}

/-- The transport `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))` of a `C^n` section `s` along a `C^n` bundle map `Φ`
which covers a homeomorphism `φ` with `C^n` inverse and restricts to the linear isometric
equivalences `A x` of the fibres. -/
def mapBundleIso (hφ : ContMDiff J I n φ.symm)
    (hΦn : ContMDiff (I.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F')) n Φ)
    (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) (s : Cₛ^n⟮I; F, E⟯) : Cₛ^n⟮J; F', E'⟯ :=
  ⟨fun y ↦ bundleIsoFiber φ A y (s (φ.symm y)),
    (hΦn.comp (s.contMDiff.comp hφ)).congr fun y ↦
      (apply_mk_eq_mk_bundleIsoFiber hΦ y (s (φ.symm y))).symm⟩

variable (hφ : ContMDiff J I n φ.symm) (hΦn : ContMDiff (I.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F')) n Φ)
  (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) (s : Cₛ^n⟮I; F, E⟯)

/-- The value of the transported section at `y`. -/
theorem mapBundleIso_apply (y : N) :
    mapBundleIso hφ hΦn hΦ s y = bundleIsoFiber φ A y (s (φ.symm y)) :=
  (rfl)

/-- The value of the transported section at `φ x` is `A x (s x)`. -/
theorem mapBundleIso_apply_apply (x : M) : mapBundleIso hφ hΦn hΦ s (φ x) = A x (s x) :=
  (mapBundleIso_apply hφ hΦn hΦ s (φ x)).trans (bundleIsoFiber_apply_section φ A s x)

/-- The closed support of the transported section is the image of the closed support. -/
theorem tsupport_mapBundleIso : (mapBundleIso hφ hΦn hΦ s).tsupport = φ '' s.tsupport := by
  have h (y : N) : mapBundleIso hφ hΦn hΦ s y = 0 ↔ s (φ.symm y) = 0 := by
    rw [mapBundleIso_apply, LinearIsometryEquiv.map_eq_zero_iff]
  rw [tsupport_def, tsupport_def, φ.image_closure, φ.image_eq_preimage_symm]
  exact congrArg closure (Set.ext fun y ↦ not_congr (h y))

/-- Transport along a bundle isomorphism preserves compact support. -/
theorem mapBundleIso_mem_compactlySupported {s : Cₛ^n⟮I; F, E⟯} [∀ x, Module ℝ (E x)]
    [∀ y, Module ℝ (E' y)] [VectorBundle ℝ F E] [VectorBundle ℝ F' E']
    (hs : s ∈ compactlySupported I F n E) :
    mapBundleIso hφ hΦn hΦ s ∈ compactlySupported J F' n E' := by
  rw [mem_compactlySupported, tsupport_mapBundleIso, φ.isCompact_image]
  exact mem_compactlySupported.1 hs

end ContMDiffSection
