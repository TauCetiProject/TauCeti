/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct

/-!
# The Leibniz rule for `∂bar` on tensor products and homomorphisms

Let `V₁`, `V₂` and `V₃` be holomorphic vector bundles over a complex manifold, and let
`m x : V₁ x × V₂ x → V₃ x` be maps which in some trivializations are a fixed complex bilinear map of
the model fibres. Then the Cauchy–Riemann operators satisfy

`∂bar (m(s, t)) = m(∂bar s, t) + m(s, ∂bar t)`

at every point where `s` and `t` are real differentiable (`TauCeti.dbarSection_apply₂`). The two
instances are the tensor product, `∂bar (s ⊗ t) = ∂bar s ⊗ t + s ⊗ ∂bar t`
(`TauCeti.dbarSection_tmul`), and the evaluation of homomorphisms,
`∂bar (φ s) = (∂bar φ) s + φ (∂bar s)` (`TauCeti.dbarSection_hom_apply`). The latter contains the
dual bundle, the homomorphisms to the trivial line bundle.

## Implementation notes

The fibres of the tensor product and of the bundle of homomorphisms are complex vector spaces. The
operator `∂bar` also uses a real structure on them, and the statements hold for any real structure
compatible with the complex one, such as the real part of a Hermitian metric.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §12.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology TensorProduct TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [ContMDiffVectorBundle 1 F₁ V₁ 𝓘(ℂ, E)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [ContMDiffVectorBundle 1 F₂ V₂ 𝓘(ℂ, E)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [FiniteDimensional ℂ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, TopologicalSpace (V₃ x)]
  [FiberBundle F₃ V₃] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℂ (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [VectorBundle ℝ F₃ V₃] [VectorBundle ℂ F₃ V₃] [∀ x, IsScalarTower ℝ ℂ (V₃ x)]
  [ContMDiffVectorBundle 1 F₃ V₃ 𝓘(ℂ, E)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [∀ x, ContinuousSMul ℂ (V₃ x)]
  {s : Π x : M, V₁ x} {t : Π x : M, V₂ x} {x : M}

/-- **The Leibniz rule for `∂bar` and a product of holomorphic bundles.** Let `m y : V₁ y × V₂ y →
V₃ y` be maps which in the trivializations `e₁`, `e₂`, `e₃` are a fixed complex bilinear map `B`
near `x`. Then `∂bar (m(s, t)) = m(∂bar s, t) + m(s, ∂bar t)` at `x`, for sections `s` and `t` real
differentiable at `x`. -/
theorem dbarSection_apply₂ {m : Π y : M, V₁ y → V₂ y → V₃ y} (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (e₁ : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas e₁]
    (e₂ : Trivialization F₂ (π F₂ V₂)) [MemTrivializationAtlas e₂]
    (e₃ : Trivialization F₃ (π F₃ V₃)) [MemTrivializationAtlas e₃]
    (hx₁ : x ∈ e₁.baseSet) (hx₂ : x ∈ e₂.baseSet) (hx₃ : x ∈ e₃.baseSet)
    (hm : ∀ y ∈ e₁.baseSet ∩ e₂.baseSet, ∀ a b,
      (e₃ ⟨y, m y a b⟩).2 = B (e₁ ⟨y, a⟩).2 (e₂ ⟨y, b⟩).2)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₂)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    dbarSection E F₃ (fun y ↦ m y (s y) (t y)) x v =
      m x (dbarSection E F₁ s x v) (t x) + m x (s x) (dbarSection E F₂ t x v) := by
  have hf := (e₁.mdifferentiableAt_section_iff 𝓘(ℝ, E) s hx₁).1 hs
  have hg := (e₂.mdifferentiableAt_section_iff 𝓘(ℝ, E) t hx₂).1 ht
  have hcoord : (fun y ↦ (e₃ ⟨y, m y (s y) (t y)⟩).2) =ᶠ[𝓝 x]
      fun y ↦ B (e₁ ⟨y, s y⟩).2 (e₂ ⟨y, t y⟩).2 :=
    eventually_of_mem ((e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds ⟨hx₁, hx₂⟩)
      fun y hy ↦ hm y hy _ _
  have hB : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F₃) (fun y ↦ B (e₁ ⟨y, s y⟩).2 (e₂ ⟨y, t y⟩).2) x :=
    (((B.bilinearRestrictScalars ℝ ℝ).mdifferentiableAt.comp x hf).clm_apply hg)
  have hst := (e₃.mdifferentiableAt_section_iff 𝓘(ℝ, E) (fun y ↦ m y (s y) (t y)) hx₃).2
    (hB.congr_of_eventuallyEq hcoord)
  -- Compare the two sides after applying the injective map `e₃` at `x`.
  apply (e₃.linearEquivAt ℂ x hx₃).injective
  rw [map_add]
  simp only [Trivialization.linearEquivAt_apply, hm x ⟨hx₁, hx₂⟩]
  rw [dbarSection_eq_symmL_comp_dbarFunction e₃ hx₃ hst,
    dbarSection_eq_symmL_comp_dbarFunction e₁ hx₁ hs,
    dbarSection_eq_symmL_comp_dbarFunction e₂ hx₂ ht, hcoord.dbarFunction_eq]
  simp only [ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hx₁,
    Trivialization.symmL_apply _ hx₂, Trivialization.symmL_apply _ hx₃,
    Trivialization.apply_mk_symm _ hx₁, Trivialization.apply_mk_symm _ hx₂,
    Trivialization.apply_mk_symm _ hx₃]
  exact dbarFunction_of_bilinear _ B hf hg v

section Hom

variable [iR : ∀ x, Module ℝ (V₁ x →L[ℂ] V₂ x)]
  [∀ x, letI := (iR x).toSMul; IsScalarTower ℝ ℂ (V₁ x →L[ℂ] V₂ x)]
  [∀ x, letI := (iR x).toSMul; ContinuousSMul ℝ (V₁ x →L[ℂ] V₂ x)]
  [VectorBundle ℝ (F₁ →L[ℂ] F₂) (fun x ↦ V₁ x →L[ℂ] V₂ x)]

/-- **The Leibniz rule for the evaluation of homomorphisms.** For a section `φ` of the holomorphic
bundle of complex linear homomorphisms `V₁ → V₂` and a section `s` of `V₁`, both real differentiable
at `x`, `∂bar (φ s) = (∂bar φ) s + φ (∂bar s)` at `x`. -/
theorem dbarSection_hom_apply {φ : Π x : M, V₁ x →L[ℂ] V₂ x}
    (hφ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁ →L[ℂ] F₂))
      (fun y ↦ TotalSpace.mk' (F₁ →L[ℂ] F₂) (E := fun y ↦ V₁ y →L[ℂ] V₂ y) y (φ y)) x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁)) (T% s) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    dbarSection E F₂ (fun y ↦ φ y (s y)) x v =
      dbarSection E (F₁ →L[ℂ] F₂) φ x v (s x) + φ x (dbarSection E F₁ s x v) := by
  let e₁ := trivializationAt F₁ V₁ x
  let e₂ := trivializationAt F₂ V₂ x
  have hx₁ : x ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hx₂ : x ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine dbarSection_apply₂ (m := fun y (φ : V₁ y →L[ℂ] V₂ y) a ↦ φ a)
    (ContinuousLinearMap.id ℂ (F₁ →L[ℂ] F₂)) (e₁.continuousLinearMap (RingHom.id ℂ) e₂) e₁ e₂
    (by rw [Trivialization.baseSet_continuousLinearMap]; exact ⟨hx₁, hx₂⟩) hx₁ hx₂
    (fun y hy φ a ↦ ?_) hφ hs v
  have hy₁ : y ∈ e₁.baseSet := hy.2
  have hy₂ : y ∈ e₂.baseSet := hy.1.2
  simp [Trivialization.continuousLinearMap_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_apply, hy₂, Trivialization.symmL_apply _ hy₁,
    Trivialization.symm_apply_apply_mk _ hy₁]

end Hom

section TensorProduct

variable [∀ x, TopologicalSpace (V₁ x ⊗[ℂ] V₂ x)] [∀ x, IsModuleTopology ℂ (V₁ x ⊗[ℂ] V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x ⊗[ℂ] V₂ x)] [∀ x, ContinuousSMul ℂ (V₁ x ⊗[ℂ] V₂ x)]
  [iR : ∀ x, Module ℝ (V₁ x ⊗[ℂ] V₂ x)]
  [∀ x, letI := (iR x).toSMul; IsScalarTower ℝ ℂ (V₁ x ⊗[ℂ] V₂ x)]
  [∀ x, letI := (iR x).toSMul; ContinuousSMul ℝ (V₁ x ⊗[ℂ] V₂ x)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ V₁ x ⊗[ℂ] V₂ x)]

/-- **The Leibniz rule for tensor products.** For sections `s` and `t` of holomorphic vector bundles
real differentiable at `x`, `∂bar (s ⊗ t) = ∂bar s ⊗ t + s ⊗ ∂bar t` at `x`. -/
theorem dbarSection_tmul (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₂)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    dbarSection E (ProjectiveTensor ℂ F₁ F₂) (V := fun y ↦ V₁ y ⊗[ℂ] V₂ y)
        (fun y ↦ s y ⊗ₜ[ℂ] t y) x v =
      dbarSection E F₁ s x v ⊗ₜ[ℂ] t x + s x ⊗ₜ[ℂ] dbarSection E F₂ t x v := by
  let e₁ := trivializationAt F₁ V₁ x
  let e₂ := trivializationAt F₂ V₂ x
  have hx₁ : x ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hx₂ : x ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine dbarSection_apply₂ (m := fun y (a : V₁ y) (b : V₂ y) ↦ a ⊗ₜ[ℂ] b)
    (ProjectiveTensor.tmulL ℂ F₁ F₂) e₁ e₂ (e₁.tensorProduct ℂ e₂) hx₁ hx₂
    (by rw [Trivialization.baseSet_tensorProduct]; exact ⟨hx₁, hx₂⟩)
    (fun y hy a b ↦ ?_) hs ht v
  simp [Trivialization.tensorProduct_apply_mk_tmul hy]

end TensorProduct

end TauCeti
