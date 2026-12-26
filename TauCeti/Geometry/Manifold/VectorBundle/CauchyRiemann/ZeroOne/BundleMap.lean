/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.VectorBundle.Hom.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Complex bundle maps acting on smooth `(0,1)`-forms

A smooth map `φ : V₁ → V₂` of complex vector bundles over a complex curve `M`, complex linear on
the fibres, sends a `V₁`-valued form `η` of type `(0,1)` to the `V₂`-valued form `φ ∘ η`, which is
again of type `(0,1)`. This file records the action on smooth forms as a real linear map
(`TauCeti.smoothZeroOneSectionsMap`), and its behaviour on an exact sequence of bundles
`0 → V₁ --φ--> V₂ --ψ--> V₃ → 0`:

* if `φ` is injective on the fibres, it is injective on `(0,1)`-forms;
* if `V₁ → V₂ → V₃` is exact on the fibres and every `φ x` has a continuous left inverse, then it
  is exact on `(0,1)`-forms;
* if `ψ` has a smooth real linear right inverse `s`, then `ψ` is onto on `(0,1)`-forms; over a
  σ-compact Hausdorff base such an `s` exists as soon as `ψ` is onto on every fibre.

The corresponding statements for sections are in
`TauCeti.Geometry.Manifold.VectorBundle.Section.Exact`.

The right inverse `s` is only asked to be real linear, as produced by orthogonal projections for a
metric which need not be Hermitian. A lift `s ∘ η` of a `(0,1)`-form `η` is then not of type
`(0,1)`, but its `(0,1)`-part still lifts `η`, since `ψ` is complex linear.

## Main definitions

* `TauCeti.smoothZeroOneSectionsMap`: the map `η ↦ φ ∘ η` on smooth `(0,1)`-forms.

## Main results

* `TauCeti.smoothZeroOneSectionsMap_injective`, `TauCeti.exact_smoothZeroOneSectionsMap` and
  `TauCeti.smoothZeroOneSectionsMap_surjective`: exactness on smooth `(0,1)`-forms.
* `TauCeti.smoothZeroOneSectionsMap_surjective_of_surjective`: a complex bundle map onto on every
  fibre is onto on smooth `(0,1)`-forms.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℂ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace ℂ F₃]
  [IsScalarTower ℝ ℂ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)]
  [∀ x, Module ℝ (V₃ x)] [∀ x, Module ℂ (V₃ x)] [∀ x, IsScalarTower ℝ ℂ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [∀ x, ContinuousSMul ℂ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℂ F₃ V₃]

local instance instVectorBundleRealBundleMap₁ : VectorBundle ℝ F₁ V₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ V₁

local instance instVectorBundleRealBundleMap₂ : VectorBundle ℝ F₂ V₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ V₂

local instance instVectorBundleRealBundleMap₃ : VectorBundle ℝ F₃ V₃ :=
  VectorBundle.restrictScalars ℝ ℂ F₃ V₃

variable (φ : Cₛ^∞⟮𝓘(ℝ, ℂ); F₁ →L[ℝ] F₂, fun x : M ↦ V₁ x →L[ℝ] V₂ x⟯)
  (hφ : ∀ x v, φ x (Complex.I • v) = Complex.I • φ x v)
  (ψ : Cₛ^∞⟮𝓘(ℝ, ℂ); F₂ →L[ℝ] F₃, fun x : M ↦ V₂ x →L[ℝ] V₃ x⟯)
  (hψ : ∀ x v, ψ x (Complex.I • v) = Complex.I • ψ x v)

/-- A smooth map `φ : V₁ → V₂` of complex vector bundles, complex linear on the fibres, acts on
smooth `(0,1)`-forms by `η ↦ φ ∘ η`, real linearly. -/
def smoothZeroOneSectionsMap : smoothZeroOneSections F₁ V₁ →ₗ[ℝ] smoothZeroOneSections F₂ V₂ where
  toFun η := ⟨φ.clmComp (V₁ := fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) η.val,
    mem_smoothZeroOneSections_iff.2 fun x ↦ by
      rw [isZeroOneForm_iff]
      intro v
      have h := isZeroOneForm_iff.1 (mem_smoothZeroOneSections_iff.1 η.property x) v
      simp only [ContMDiffSection.clmComp_apply, ContinuousLinearMap.comp_apply, h, map_neg, hφ]⟩
  map_add' η η' := by
    ext x v
    simp
  map_smul' c η := by
    ext x v
    simp

@[simp]
theorem smoothZeroOneSectionsMap_apply (η : smoothZeroOneSections F₁ V₁) (x : M)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (smoothZeroOneSectionsMap φ hφ η).val x v = φ x (η.val x v) := by
  simp only [smoothZeroOneSectionsMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContMDiffSection.clmComp_apply, ContinuousLinearMap.comp_apply]

/-- A complex bundle map that is injective on the fibres is injective on `(0,1)`-forms. -/
theorem smoothZeroOneSectionsMap_injective (h : ∀ x, Function.Injective (φ x)) :
    Function.Injective (smoothZeroOneSectionsMap φ hφ) := by
  intro η η' hη
  ext x v
  apply h x
  rw [← smoothZeroOneSectionsMap_apply φ hφ, hη, smoothZeroOneSectionsMap_apply]

/-- **Exactness on `(0,1)`-forms.** If `V₁ → V₂ → V₃` is an exact sequence of complex vector
bundles and every `φ x` has a continuous left inverse, then it stays exact on smooth `(0,1)`-forms.
-/
theorem exact_smoothZeroOneSectionsMap [CompleteSpace F₁] (hφψ : ∀ x, Function.Exact (φ x) (ψ x))
    (hφi : ∀ x, (φ x).HasLeftInverse) :
    Function.Exact (smoothZeroOneSectionsMap φ hφ) (smoothZeroOneSectionsMap ψ hψ) := by
  intro η
  constructor
  · intro hη
    -- The values of `η` are in the image of `φ`, on which the pointwise left inverses invert `φ`.
    have key (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
        φ x ((hφi x).leftInverse (η.val x v)) = η.val x v := by
      have h0 : ψ x (η.val x v) = 0 := by
        rw [← smoothZeroOneSectionsMap_apply ψ hψ, hη]
        simp
      obtain ⟨a, ha⟩ := (hφψ x _).1 h0
      rw [← ha, (hφi x).leftInverse_leftInverse]
    let t : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₁ x := fun x ↦ (hφi x).leftInverse ∘L η.val x
    have ht : ∀ x, (φ x).comp (t x) = η.val x := fun x ↦ ContinuousLinearMap.ext (key x)
    refine ⟨⟨⟨t, fun x₀ ↦ (φ.contMDiff x₀).of_clm_bundle_comp ?_ (hφi x₀)⟩,
      mem_smoothZeroOneSections_iff.2 fun x ↦ ?_⟩, ?_⟩
    · simp_rw [ht]
      exact η.val.contMDiff x₀
    · rw [isZeroOneForm_iff]
      intro v
      have h := isZeroOneForm_iff.1 (mem_smoothZeroOneSections_iff.1 η.property x) v
      apply (hφi x).injective
      have htx (w : TangentSpace 𝓘(ℝ, ℂ) x) : φ x (t x w) = η.val x w := key x w
      rw [map_neg, hφ]
      exact (htx _).trans (h.trans (congrArg (fun y ↦ -(Complex.I • y)) (htx v).symm))
    · ext x v
      rw [smoothZeroOneSectionsMap_apply]
      exact key x v
  · rintro ⟨η, rfl⟩
    ext x v
    simp [(hφψ x).apply_apply_eq_zero]

/-- **Surjectivity on `(0,1)`-forms.** A complex bundle map with a smooth real linear right inverse
is onto on smooth `(0,1)`-forms. -/
theorem smoothZeroOneSectionsMap_surjective
    (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F₃ →L[ℝ] F₂, fun x : M ↦ V₃ x →L[ℝ] V₂ x⟯) (hs : ∀ x v, ψ x (s x v) = v) :
    Function.Surjective (smoothZeroOneSectionsMap ψ hψ) := by
  intro η
  -- Lift `η` through `s` and take the `(0,1)`-part.
  let σ := s.clmComp (V₁ := fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) η.val
  refine ⟨⟨⟨fun x ↦ (ofComplexManifold ℂ M).zeroOnePart (σ x),
    ((ofComplexManifold ℂ M).contMDiff_totalSpace_zeroOnePart le_rfl).comp σ.contMDiff⟩,
    mem_smoothZeroOneSections_iff.2 fun x ↦ isZeroOneForm_zeroOnePart (σ x)⟩, ?_⟩
  -- Since `ψ` is complex linear, it takes the `(0,1)`-part of `s ∘ η` to that of `ψ ∘ s ∘ η = η`.
  ext x v
  have hσ (w : TangentSpace 𝓘(ℝ, ℂ) x) : ψ x (σ x w) = η.val x w := by
    simp only [σ, ContMDiffSection.clmComp_apply, ContinuousLinearMap.comp_apply, hs]
  rw [← (mem_smoothZeroOneSections_iff.1 η.property x).zeroOnePart_eq,
    smoothZeroOneSectionsMap_apply]
  refine (congrArg (ψ x) (zeroOnePart_apply (σ x) v)).trans ?_
  rw [map_smul, map_add, hψ, hσ, hσ, zeroOnePart_apply]

/-- **Surjectivity on `(0,1)`-forms of a fibrewise surjection.** A smooth map of complex vector
bundles that is complex linear and onto on every fibre is onto on smooth `(0,1)`-forms. -/
theorem smoothZeroOneSectionsMap_surjective_of_surjective [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ F₃] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, ℂ)]
    [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, ℂ)] (hsurj : ∀ x, Function.Surjective (ψ x)) :
    Function.Surjective (smoothZeroOneSectionsMap ψ hψ) := by
  have (x : M) : FiniteDimensional ℝ (V₃ x) := VectorBundle.finiteDimensional ℝ F₃ V₃ x
  have (x : M) : T2Space (V₃ x) := FiberBundle.t2Space F₃ V₃ x
  obtain ⟨s, hs, hψs⟩ := ψ.contMDiff.exists_contMDiff_clm_bundle_rightInverse fun x ↦
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (hsurj x)
  exact smoothZeroOneSectionsMap_surjective ψ hψ ⟨s, hs⟩ fun x v ↦ DFunLike.congr_fun (hψs x) v

end TauCeti
