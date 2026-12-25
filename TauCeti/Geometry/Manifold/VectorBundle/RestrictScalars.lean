/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Restricting scalars of smooth vector bundles

Let `𝕜'` be a normed algebra over `𝕜`. A `C^n` vector bundle over `𝕜'` on a manifold
modelled on a boundaryless model `IB` over `𝕜'` is a `C^n` vector bundle over `𝕜` on the
same manifold modelled on `IB.restrictScalars 𝕜`, with the same fibres and trivialization
atlas. In particular, a holomorphic vector bundle is a smooth real vector bundle on the
underlying real manifold. The result does not require finite rank.

`ContMDiffVectorBundle.restrictScalars` supplies this forgetful operation on Mathlib's
existing mixin, using `VectorBundle.restrictScalars` for its topological vector bundle,
and `ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf` specialises it to the
self-modelled base `𝓘(𝕜', EB)`, whose restriction is `𝓘(𝕜, EB)`. For the underlying real bundle of a
bundle over a complex manifold it is the scoped instance
`TauCeti.ComplexManifold.contMDiffVectorBundle_real`.
The coordinate changes are identified by
`Bundle.Trivialization.restrictScalars_coordChangeL`. Smoothness follows by composing
the scalar-restricted operator-valued transition function with the continuous linear
map `ContinuousLinearMap.restrictScalarsL`. Correspondingly, `ContMDiffSection.restrictScalars`
regards a `C^n` section over `𝕜'` as a `C^n` section over `𝕜`; for instance, a holomorphic
section is smooth. The corresponding statements for differentiability at a point are
`MDifferentiableAt.restrictScalars_section` and, for self-modelled bases,
`MDifferentiableAt.restrictScalars_section_modelWithCornersSelf`. That a section of a holomorphic
bundle which is merely holomorphic, rather than `C^n` over `ℂ`, is still `C^n` for every `n` as a
section of the underlying real bundle is `MDifferentiable.contMDiff_section_real`, in
`TauCeti.Geometry.Manifold.Complex.Analytic`.
For a vector-bundle core whose transitions are `C^n` over the smaller field, the scalar-restricted
bundle `VectorBundleCore.vectorBundleRestrictScalars` is a `C^n` vector bundle
(`VectorBundleCore.contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange`).

The groupoid inclusion `TauCeti.contMDiffFiberwiseLinear_le_restrictScalars` also shows
that every compatible complex-linear bundle chart remains compatible over the smaller
field. It applies to the maximal atlas, rather than only the designated trivializations.

Conversely, a complex vector bundle over a real manifold whose underlying real bundle is `C^n`
has `C^n` complex coordinate changes, as maps into the complex-linear operators of the model fibre
(`contMDiffOn_coordChangeL_complex`): each is the complex-linear part
(`ContinuousLinearMap.complexLinearPartL`) of the real coordinate change.

In terms of the real structure, the multiple `f σ` of a section `σ` by a complex-valued function `f`
is `(re f) σ + (im f) (i σ)` (`Complex.smul_eq_reCLM_comp_smul_add_imCLM_comp_smul`).

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Section 2.2, for holomorphic
  vector bundles and their underlying smooth bundles.
* Norman Steenrod, *The Topology of Fibre Bundles*, Part I, §§2–3, for linear
  coordinate changes.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

variable {𝕜 𝕜' B EB F : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedSpace 𝕜' EB]
  [IsScalarTower 𝕜 𝕜' EB] [TopologicalSpace B] [ChartedSpace EB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {n : ℕ∞ω}

/-- The multiple of a section `σ` of complex modules by a complex-valued function `f` is the
combination of `σ` and `i σ` whose coefficients are the real and imaginary parts of `f`. -/
theorem Complex.smul_eq_reCLM_comp_smul_add_imCLM_comp_smul {X : Type*} {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] (f : X → ℂ) (σ : Π x, V x) :
    f • σ = (Complex.reCLM ∘ f) • σ + (Complex.imCLM ∘ f) • (Complex.I • σ) := by
  funext x
  simp only [Pi.smul_apply', Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_smul_add_im_smul]

namespace TauCeti

/-- Bi-`C^n` fibrewise linear coordinate changes over a field extension remain bi-`C^n`
and fibrewise linear after restricting scalars. -/
theorem contMDiffFiberwiseLinear_le_restrictScalars :
    contMDiffFiberwiseLinear B F 𝓘(𝕜', EB) n ≤
      contMDiffFiberwiseLinear B F 𝓘(𝕜, EB) n := by
  intro e he
  obtain ⟨φ, U, hU, hφ, h2φ, heφ⟩ := (mem_contMDiffFiberwiseLinear_iff B F 𝓘(𝕜', EB) e).1 he
  let L := ContinuousLinearMap.restrictScalarsL 𝕜' F F 𝕜 𝕜
  replace hφ := hφ.restrictScalars 𝕜
  replace h2φ := h2φ.restrictScalars 𝕜
  simp only [modelWithCornersSelf_restrictScalars] at hφ h2φ
  refine (mem_contMDiffFiberwiseLinear_iff B F 𝓘(𝕜, EB) e).2
    ⟨fun b ↦ (φ b).restrictScalars 𝕜, U, hU,
      L.contMDiff.comp_contMDiffOn hφ, L.contMDiff.comp_contMDiffOn h2φ, ?_⟩
  -- Restricting the coefficients changes neither the source nor the underlying function.
  exact ⟨heφ.1, heφ.2⟩

end TauCeti

namespace ContMDiffVectorBundle

variable (𝕜) in
/-- A `C^n` vector bundle over `𝕜'` on a manifold modelled on a boundaryless model `IB` over
`𝕜'` is a `C^n` vector bundle over `𝕜`, for the scalar-restricted bundle structure
`VectorBundle.restrictScalars 𝕜 𝕜' F E`, on the same manifold modelled on
`IB.restrictScalars 𝕜`. -/
theorem restrictScalars {HB B' : Type*} [TopologicalSpace HB] [TopologicalSpace B']
    [ChartedSpace HB B'] {IB : ModelWithCorners 𝕜' EB HB} [IB.Boundaryless] {E : B' → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, Module 𝕜' (E b)]
    [∀ b, IsScalarTower 𝕜 𝕜' (E b)] [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜' F E]
    (h : ContMDiffVectorBundle n F E IB) :
    letI := VectorBundle.restrictScalars 𝕜 𝕜' F E
    ContMDiffVectorBundle n F E (IB.restrictScalars 𝕜) := by
  let := VectorBundle.restrictScalars 𝕜 𝕜' F E
  constructor
  intro e e' _ _
  have hc := (h.contMDiffOn_coordChangeL e e').restrictScalars 𝕜
  rw [modelWithCornersSelf_restrictScalars] at hc
  have hf := (ContinuousLinearMap.restrictScalarsL 𝕜' F F 𝕜 𝕜).contMDiff.comp_contMDiffOn hc
  exact hf.congr fun b _ ↦ (Trivialization.restrictScalars_coordChangeL 𝕜 𝕜' e e').symm

variable {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, Module 𝕜' (E b)] [∀ b, IsScalarTower 𝕜 𝕜' (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle 𝕜' F E]

variable (𝕜) in
/-- A `C^n` vector bundle over a field extension, on a manifold modelled on `𝓘(𝕜', EB)`, is a
`C^n` vector bundle over the smaller field on the same manifold modelled on `𝓘(𝕜, EB)`, with
the same fibre bundle. In particular, a holomorphic vector bundle has an underlying smooth real
vector bundle. -/
theorem restrictScalars_modelWithCornersSelf
    (h : ContMDiffVectorBundle n F E 𝓘(𝕜', EB)) :
    letI := VectorBundle.restrictScalars 𝕜 𝕜' F E
    ContMDiffVectorBundle n F E 𝓘(𝕜, EB) := by
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars 𝕜

end ContMDiffVectorBundle

namespace VectorBundleCore

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  (Z : VectorBundleCore 𝕜' M F ι)

attribute [local instance low] moduleFiberRestrictScalars vectorBundleRestrictScalars
attribute [local instance] scalarTowerFiberRestrictScalars

variable (𝕜) in
/-- If the core transitions are `C^n` over the smaller field, the native bundle with restricted
scalars is a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange
    (hZ : ∀ i j, ContMDiffOn I 𝓘(𝕜, F →L[𝕜'] F) n (Z.coordChange i j)
      (Z.baseSet i ∩ Z.baseSet j)) :
    ContMDiffVectorBundle n F Z.Fiber I := by
  constructor
  rintro - - ⟨i, rfl⟩ ⟨j, rfl⟩
  let L := ContinuousLinearMap.restrictScalarsL 𝕜' F F 𝕜 𝕜
  -- The atlas of `Z.Fiber` consists of the `FiberBundleCore` trivializations
  -- `Z.toFiberBundleCore.localTriv i`, and `VectorBundleCore.localTriv` is defined as exactly
  -- these; unfolding `localTriv` matches the goal with the transition lemma.
  refine (L.contMDiff.comp_contMDiffOn (hZ i j)).congr fun x hx ↦ ?_
  simpa only [L, ContinuousLinearMap.coe_restrict_scalarsL', Function.comp_apply, localTriv] using
    Z.localTriv_coordChangeL_restrictScalars 𝕜 hx

end VectorBundleCore

namespace ContMDiffSection

variable {HB B' : Type*} [TopologicalSpace HB] [TopologicalSpace B'] [ChartedSpace HB B']
  {IB : ModelWithCorners 𝕜' EB HB} [IB.Boundaryless] {E' : B' → Type*}
  [TopologicalSpace (TotalSpace F E')] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E']

variable (𝕜) in
/-- A `C^n` section over `𝕜'`, for a boundaryless base model `IB`, is a `C^n` section for the
scalar restriction `IB.restrictScalars 𝕜`. For instance, a holomorphic section is smooth. -/
def restrictScalars (s : ContMDiffSection IB F n E') :
    ContMDiffSection (IB.restrictScalars 𝕜) F n E' where
  toFun := s
  contMDiff_toFun := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      s.contMDiff.restrictScalars 𝕜

@[simp]
theorem coe_restrictScalars (s : ContMDiffSection IB F n E') : ⇑(s.restrictScalars 𝕜) = s :=
  (rfl)

end ContMDiffSection

variable (𝕜) in
/-- A section which is differentiable at a point over `𝕜'`, for a boundaryless base model `IB`, is
differentiable there for the scalar restriction `IB.restrictScalars 𝕜`. -/
theorem MDifferentiableAt.restrictScalars_section {HB B' : Type*} [TopologicalSpace HB]
    [TopologicalSpace B'] [ChartedSpace HB B'] {IB : ModelWithCorners 𝕜' EB HB} [IB.Boundaryless]
    {E' : B' → Type*} [TopologicalSpace (TotalSpace F E')] [∀ b, TopologicalSpace (E' b)]
    [FiberBundle F E']
    {σ : Π b, E' b} {x : B'} (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜', F)) (T% σ) x) :
    MDifferentiableAt (IB.restrictScalars 𝕜) ((IB.restrictScalars 𝕜).prod 𝓘(𝕜, F)) (T% σ) x := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    hσ.restrictScalars 𝕜

variable (𝕜) in
/-- A section of a fibre bundle on a manifold modelled on `𝓘(𝕜', EB)` which is differentiable at a
point over `𝕜'` is differentiable there over `𝕜`, for the model `𝓘(𝕜, EB)`. For instance, a section
which is complex differentiable at a point is real differentiable there. -/
theorem MDifferentiableAt.restrictScalars_section_modelWithCornersSelf {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {σ : Π b, E b} {x : B}
    (hσ : MDifferentiableAt 𝓘(𝕜', EB) (𝓘(𝕜', EB).prod 𝓘(𝕜', F)) (T% σ) x) :
    MDifferentiableAt 𝓘(𝕜, EB) (𝓘(𝕜, EB).prod 𝓘(𝕜, F)) (T% σ) x := by
  simpa only [modelWithCornersSelf_restrictScalars] using hσ.restrictScalars_section 𝕜

section RealOverComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

namespace TauCeti.ComplexManifold

/-- A `C^n` complex vector bundle over a complex manifold is, with the same trivializations, a `C^n`
real vector bundle over the underlying real manifold. It is a scoped instance, available after
`open scoped TauCeti.ComplexManifold`. -/
scoped instance contMDiffVectorBundle_real
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [h : ContMDiffVectorBundle n F V 𝓘(ℂ, E)] : ContMDiffVectorBundle n F V 𝓘(ℝ, E) :=
  h.restrictScalars_modelWithCornersSelf ℝ

end TauCeti.ComplexManifold

end RealOverComplex

section ComplexOverReal

/-- **The complex coordinate changes of a complex bundle over a real base are `C^n`.** If the
underlying real bundle of a complex vector bundle over a real manifold is `C^n`, then its
coordinate changes are `C^n` as maps into the complex-linear operators of the model fibre: each is
the complex-linear part of the corresponding real coordinate change. -/
theorem contMDiffOn_coordChangeL_complex {B EB HB : Type*} [TopologicalSpace B]
    [TopologicalSpace HB] [ChartedSpace HB B] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {IB : ModelWithCorners ℝ EB HB} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {E : B → Type*} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    [VectorBundle ℝ F E] [ContMDiffVectorBundle n F E IB]
    (e e' : Trivialization F (π F E)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn IB 𝓘(ℝ, F →L[ℂ] F) n (fun b ↦ (e.coordChangeL ℂ e' b : F →L[ℂ] F))
      (e.baseSet ∩ e'.baseSet) :=
  ((contMDiffOn_const (c := ContinuousLinearMap.complexLinearPartL)).clm_apply
    (contMDiffOn_coordChangeL (IB := IB) e e')).congr fun b _ ↦ by
      rw [← Trivialization.restrictScalars_coordChangeL ℝ ℂ e e',
        ContinuousLinearMap.complexLinearPartL_apply,
        ContinuousLinearMap.complexLinearPart_restrictScalars]

end ComplexOverReal
