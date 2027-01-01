/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
public import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The holomorphic tangent bundle as the real tangent bundle

Let `M` be a complex manifold. The fibrewise identification `TangentSpace.complexToRealEquiv` of
its holomorphic tangent bundle with the tangent bundle of the underlying real manifold is an
isomorphism of complex vector bundles, when multiplication by `i` on the real tangent bundle is the
almost complex structure of `M`. This file proves that it is complex linear
(`TangentSpace.complexToRealEquiv_I_smul`), that it is smooth as a section of the bundle of
homomorphisms, together with its inverse (`TangentSpace.contMDiff_complexToRealEquiv`,
`TangentSpace.contMDiff_complexToRealEquiv_symm`), and that it takes the vector field extending a
tangent vector with constant coordinates to the vector field extending the same vector on the real
tangent bundle (`TangentSpace.complexToRealEquiv_extend`).

In this form the identification transports connections, metrics and sections between the two
bundles.
-/

public section

open Bundle
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TangentSpace

open TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section AlmostComplex

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplication by `i` on the holomorphic tangent bundle is the almost complex structure of the
underlying real manifold. -/
theorem complexToRealEquiv_I_smul (x : M) (v : TangentSpace 𝓘(ℂ, E) x) :
    complexToRealEquiv x (Complex.I • v) = ofComplexManifold E M x (complexToRealEquiv x v) := by
  rw [complexToRealEquiv_apply, complexToRealEquiv_apply, map_smul]
  -- The model identifications `tangentSpaceCastModel` are the identity of `E` by definition.
  exact (ofComplexManifold_apply_tangentSpace (E := E) x _).symm

/-- The almost complex structure of a complex manifold is multiplication by `i` on the holomorphic
tangent bundle. -/
theorem complexToRealEquiv_symm_ofComplexManifold (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (complexToRealEquiv x).symm (ofComplexManifold E M x v) =
      Complex.I • (complexToRealEquiv x).symm v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, complexToRealEquiv_I_smul,
    ContinuousLinearEquiv.apply_symm_apply]

end AlmostComplex

variable [IsManifold 𝓘(ℂ, E) 1 M]

/-- A vector of the holomorphic tangent bundle and its image in the real tangent bundle have the
same coordinates in the chart at any point. -/
theorem trivializationAt_complexToRealEquiv_snd {x₀ x : M} (hx : x ∈ (chartAt E x₀).source)
    (v : TangentSpace 𝓘(ℂ, E) x) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, complexToRealEquiv x v⟩).2 =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀ ⟨x, v⟩).2 := by
  rw [complexToRealEquiv_apply, ← TangentBundle.restrictScalarsHomeomorph_apply ℝ M x v,
    TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ M x₀ ⟨x, v⟩ hx]

/-- In a chart, the identification of the holomorphic tangent bundle with the real tangent bundle
takes the vector field with constant coordinates `v` to the vector field with the same constant
coordinates. -/
theorem complexToRealEquiv_trivializationAt_symm {x₀ x : M} (hx : x ∈ (chartAt E x₀).source)
    (v : E) :
    complexToRealEquiv x ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm x v) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm x v := by
  have hℂ : x ∈ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).baseSet := by simpa using hx
  have hℝ : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by simpa using hx
  have h := trivializationAt_complexToRealEquiv_snd hx
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm x v)
  rw [Trivialization.apply_mk_symm _ hℂ] at h
  rw [← Trivialization.symm_apply_apply_mk _ hℝ (complexToRealEquiv x _), h]

/-- Near its base point, the vector field extending a tangent vector with constant coordinates is
the same on the holomorphic tangent bundle and on the real tangent bundle. -/
theorem complexToRealEquiv_extend {x y : M} (hy : y ∈ (chartAt E x).source)
    (v : TangentSpace 𝓘(ℂ, E) x) :
    complexToRealEquiv y (FiberBundle.extend E v y) =
      FiberBundle.extend E (complexToRealEquiv x v) y := by
  simp only [FiberBundle.extend, complexToRealEquiv_trivializationAt_symm hy,
    trivializationAt_complexToRealEquiv_snd (mem_chart_source E x)]

section Smooth

variable [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] {n : ℕ∞ω}

/-- The identification of the holomorphic tangent bundle with the real tangent bundle is a smooth
homomorphism of real vector bundles. -/
theorem contMDiff_complexToRealEquiv :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace 𝓘(ℂ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y) x
        (complexToRealEquiv (E := E) x).toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx hx' ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.inCoordinates_eq hx hx']
  have hx₀ : x ∈ (chartAt E a).source := by simpa using hx
  simp [complexToRealEquiv_trivializationAt_symm hx₀,
    Trivialization.apply_mk_symm _ hx', -complexToRealEquiv_apply]

/-- The identification of the real tangent bundle with the holomorphic tangent bundle is a smooth
homomorphism of real vector bundles. -/
theorem contMDiff_complexToRealEquiv_symm :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℂ, E) y) x
        (complexToRealEquiv (E := E) x).symm.toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx hx' ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.inCoordinates_eq hx hx']
  have hx₀ : x ∈ (chartAt E a).source := by simpa using hx
  simp [← complexToRealEquiv_trivializationAt_symm hx₀,
    Trivialization.apply_mk_symm _ hx', -complexToRealEquiv_symm_apply, -complexToRealEquiv_apply]

/-- A section of the holomorphic tangent bundle which is real differentiable at a point is a real
differentiable vector field there. -/
theorem mdifferentiableAt_complexToRealEquiv_apply {σ : Π x : M, TangentSpace 𝓘(ℂ, E) x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (T% fun y ↦ complexToRealEquiv y (σ y)) x :=
  ((contMDiff_complexToRealEquiv (n := 1)).mdifferentiable one_ne_zero x).clm_bundle_apply hσ

/-- A real vector field which is differentiable at a point is there a real differentiable section
of the holomorphic tangent bundle. -/
theorem mdifferentiableAt_complexToRealEquiv_symm_apply {σ : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    {x : M} (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (T% fun y ↦ (complexToRealEquiv y).symm (σ y)) x :=
  ((contMDiff_complexToRealEquiv_symm (n := 1)).mdifferentiable one_ne_zero x).clm_bundle_apply hσ

end Smooth

end TangentSpace
