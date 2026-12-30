/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# From real to complex tensor products of complex vector bundles

Let `E₁` and `E₂` be complex vector bundles of finite rank over a real manifold `B`. Their fibres
have a real tensor product `E₁ x ⊗[ℝ] E₂ x` and a complex one `E₁ x ⊗[ℂ] E₂ x`, and the complex one
is the quotient of the real one by the relations `(i v) ⊗ w = v ⊗ (i w)`. This file provides the
quotient map

`q : E₁ x ⊗[ℝ] E₂ x → E₁ x ⊗[ℂ] E₂ x`, `v ⊗ w ↦ v ⊗ w`

(`TauCeti.tensorToComplexCLM`, the map `TensorProduct.mapOfCompatibleSMul` with its continuity), and
shows that it is a `C^n` bundle map for every `n` (`TauCeti.contMDiff_tensorToComplexCLM`): in the
tensor-product trivializations induced by those of `E₁` and `E₂` it reads as the constant map
`u ⊗ v ↦ u ⊗ v` between the tensor products of the model fibres, so it needs no regularity of the
bundles. It turns constructions valued in real tensor products, such as the products of
distributional sections, into constructions valued in complex ones.

The quotient map has a complex-linear right inverse

`σ : E₁ x ⊗[ℂ] E₂ x → E₁ x ⊗[ℝ] E₂ x`, `v ⊗ w ↦ (v ⊗ w - (i v) ⊗ (i w)) / 2`

(`TauCeti.tensorOfComplex`), which is also a `C^n` bundle map for every `n`
(`TauCeti.contMDiff_tensorOfComplex`). So every section of the complex tensor product lifts to a
section of the real one of the same regularity.

## Main declarations

* `TauCeti.tensorToComplexCLM`: the quotient map `A ⊗[ℝ] B → A ⊗[ℂ] B` of complex vector spaces.
* `TauCeti.contMDiff_tensorToComplexCLM`: it is a `C^n` bundle map between the tensor product
  bundles.
* `TauCeti.tensorOfComplex`: its right inverse `a ⊗ b ↦ (a ⊗ b - (i a) ⊗ (i b)) / 2`.
* `TauCeti.contMDiff_tensorOfComplex`: the right inverse is a `C^n` bundle map.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

section Fibre

variable (A B : Type*) [AddCommGroup A] [Module ℝ A] [Module ℂ A] [IsScalarTower ℝ ℂ A]
  [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace (A ⊗[ℝ] B)] [IsModuleTopology ℝ (A ⊗[ℝ] B)]
  [TopologicalSpace (A ⊗[ℂ] B)] [IsModuleTopology ℂ (A ⊗[ℂ] B)]

/-- The quotient map `v ⊗ w ↦ v ⊗ w` from the real to the complex tensor product of two complex
vector spaces, as a continuous real-linear map for the module topologies. -/
def tensorToComplexCLM : A ⊗[ℝ] B →L[ℝ] A ⊗[ℂ] B :=
  ⟨TensorProduct.mapOfCompatibleSMul ℂ ℝ ℝ A B, IsModuleTopology.continuous_of_linearMap _⟩

variable {A B}

/-- The quotient map sends the pure tensor `a ⊗ b` over `ℝ` to `a ⊗ b` over `ℂ`. -/
@[simp]
theorem tensorToComplexCLM_tmul (a : A) (b : B) :
    tensorToComplexCLM A B (a ⊗ₜ b) = a ⊗ₜ[ℂ] b :=
  TensorProduct.mapOfCompatibleSMul_tmul ..

end Fibre

section RightInverse

variable (A B : Type*) [AddCommGroup A] [Module ℝ A] [Module ℂ A] [IsScalarTower ℝ ℂ A]
  [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]

/-- The map `a ⊗ b ↦ (a ⊗ b - (i a) ⊗ (i b)) / 2` from the complex to the real tensor product of two
complex vector spaces. It is complex-linear for the action of `ℂ` on the first factor of
`A ⊗[ℝ] B`, and it is a right inverse of the quotient map `A ⊗[ℝ] B → A ⊗[ℂ] B`
(`TauCeti.tensorToComplexCLM_tensorOfComplex`): its image is the subspace on which multiplication
by `i` in the first factor agrees with multiplication by `i` in the second. -/
def tensorOfComplex : A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℝ] B :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b ↦ (2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b - (Complex.I • a) ⊗ₜ[ℝ] (Complex.I • b)))
    (fun a a' b ↦ by simp only [smul_add, TensorProduct.add_tmul]; module)
    (fun c a b ↦ by
      rw [smul_comm Complex.I c a, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
        ← smul_sub, smul_comm])
    (fun a b b' ↦ by simp only [smul_add, TensorProduct.tmul_add]; module)
    (fun c a b ↦ by
      -- On `a ⊗ b - (i a) ⊗ (i b)`, multiplication by `i` in the second factor is multiplication
      -- by `i` in the first.
      rw [← Complex.re_smul_add_im_smul c b, ← Complex.re_smul_add_im_smul c ((2⁻¹ : ℝ) • _)]
      simp only [smul_add, smul_sub, smul_comm Complex.I (_ : ℝ),
        TensorProduct.smul_tmul' Complex.I, smul_smul Complex.I Complex.I, Complex.I_mul_I,
        neg_smul, one_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_neg,
        TensorProduct.neg_tmul]
      module)

variable {A B}

/-- The map `tensorOfComplex` sends `a ⊗ b` to `(a ⊗ b - (i a) ⊗ (i b)) / 2`. -/
theorem tensorOfComplex_tmul (a : A) (b : B) :
    tensorOfComplex A B (a ⊗ₜ b) =
      (2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b - (Complex.I • a) ⊗ₜ[ℝ] (Complex.I • b)) :=
  TensorProduct.lift.tmul ..

/-- The map `tensorOfComplex` is a right inverse of the quotient map from the real to the complex
tensor product. -/
@[simp]
theorem tensorToComplexCLM_tensorOfComplex [TopologicalSpace (A ⊗[ℝ] B)]
    [IsModuleTopology ℝ (A ⊗[ℝ] B)] [TopologicalSpace (A ⊗[ℂ] B)] [IsModuleTopology ℂ (A ⊗[ℂ] B)]
    (z : A ⊗[ℂ] B) : tensorToComplexCLM A B (tensorOfComplex A B z) = z := by
  induction z with
  | tmul a b =>
    rw [tensorOfComplex_tmul, map_smul, map_sub, tensorToComplexCLM_tmul, tensorToComplexCLM_tmul,
      TensorProduct.smul_tmul_smul, Complex.I_mul_I, neg_one_smul]
    module
  | add z w hz hw => rw [map_add, map_add, hz, hw]

end RightInverse

section Bundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [VectorBundle ℂ F₂ E₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℝ] E₂ x)] [∀ x, IsModuleTopology ℝ (E₁ x ⊗[ℝ] E₂ x)]

/-- In the preferred trivializations at `a`, the quotient map over `x` sends the pure model tensor
`u ⊗ v` over `ℝ` to `u ⊗ v` over `ℂ`. -/
private theorem inCoordinates_tensorToComplexCLM_tmul {a x : B}
    (h₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet) (h₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet)
    (u : F₁) (v : F₂) :
    ContinuousLinearMap.inCoordinates (ProjectiveTensor ℝ F₁ F₂) (fun x ↦ E₁ x ⊗[ℝ] E₂ x)
        (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) a x a x
        (tensorToComplexCLM (E₁ x) (E₂ x)) ⟨u ⊗ₜ v⟩ = ⟨u ⊗ₜ[ℂ] v⟩ := by
  have h₃ : x ∈ (trivializationAt (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) a).baseSet :=
    (tensorProduct_trivializationAt_baseSet (𝕜 := ℂ) a).symm.subset ⟨h₁, h₂⟩
  rw [inCoordinates_apply_tmul (𝕜 := ℝ) h₁ h₂ h₃, tensorToComplexCLM_tmul,
    Trivialization.linearEquivAt_apply, tensorProduct_trivializationAt,
    Trivialization.tensorProduct_apply_mk_tmul ⟨h₁, h₂⟩, Trivialization.linearEquivAt_symm_apply,
    Trivialization.linearEquivAt_symm_apply, Trivialization.apply_mk_symm _ h₁,
    Trivialization.apply_mk_symm _ h₂]

/-- **The quotient map from the real to the complex tensor product is a `C^n` bundle map** between
the tensor products of two complex vector bundles over a real manifold, for every `n`. In the
preferred trivializations at each point it is the constant map `u ⊗ v ↦ u ⊗ v`, so no regularity of
the bundles is needed. -/
theorem contMDiff_tensorToComplexCLM :
    ContMDiff IB (IB.prod 𝓘(ℝ, ProjectiveTensor ℝ F₁ F₂ →L[ℝ] ProjectiveTensor ℂ F₁ F₂)) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F₁ F₂ →L[ℝ] ProjectiveTensor ℂ F₁ F₂)
        (E := fun x ↦ E₁ x ⊗[ℝ] E₂ x →L[ℝ] E₁ x ⊗[ℂ] E₂ x) x
        (tensorToComplexCLM (E₁ x) (E₂ x))) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun a ↦ ContinuousLinearMap.inCoordinates (ProjectiveTensor ℝ F₁ F₂)
      (fun x ↦ E₁ x ⊗[ℝ] E₂ x) (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) a a a a
      (tensorToComplexCLM (E₁ a) (E₂ a)))
    fun a _ hx _ ↦ ProjectiveTensor.continuousLinearMap_ext fun u v ↦
      have hx' :=
        (tensorProduct_trivializationAt_baseSet (𝕜 := ℝ) (E₁ := E₁) (E₂ := E₂) a).subset hx
      (inCoordinates_tensorToComplexCLM_tmul hx'.1 hx'.2 u v).trans
        (inCoordinates_tensorToComplexCLM_tmul (mem_baseSet_trivializationAt F₁ E₁ a)
          (mem_baseSet_trivializationAt F₂ E₂ a) u v).symm

/-- **The right inverse of the quotient map from the real to the complex tensor product is a `C^n`
bundle map** between the tensor products of two complex vector bundles over a real manifold, for
every `n`. In the preferred trivializations at each point it is the constant map
`u ⊗ v ↦ (u ⊗ v - (i u) ⊗ (i v)) / 2`, so no regularity of the bundles is needed. -/
theorem contMDiff_tensorOfComplex :
    ContMDiff (IB.prod 𝓘(ℝ, ProjectiveTensor ℂ F₁ F₂)) (IB.prod 𝓘(ℝ, ProjectiveTensor ℝ F₁ F₂)) n
      (fun p : TotalSpace (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) ↦
        TotalSpace.mk' (ProjectiveTensor ℝ F₁ F₂) (E := fun x ↦ E₁ x ⊗[ℝ] E₂ x) p.proj
          (tensorOfComplex (E₁ p.proj) (E₂ p.proj) p.snd)) := by
  let A : ProjectiveTensor ℂ F₁ F₂ →ₗ[ℝ] ProjectiveTensor ℝ F₁ F₂ :=
    (ProjectiveTensor.linearEquiv ℝ F₁ F₂).symm.toLinearMap ∘ₗ
      (tensorOfComplex F₁ F₂).restrictScalars ℝ ∘ₗ
        (ProjectiveTensor.linearEquiv ℂ F₁ F₂).toLinearMap.restrictScalars ℝ
  refine contMDiff_bundleMap_of_contMDiffOn_symm (fun x ↦ tensorOfComplex (E₁ x) (E₂ x))
    fun a ↦ ⟨fun _ ↦ LinearMap.toContinuousLinearMap A, contMDiffOn_const, ?_⟩
  rintro x ⟨hx, hx'⟩ ⟨u⟩
  obtain ⟨h₁, h₂⟩ :=
    (tensorProduct_trivializationAt_baseSet (𝕜 := ℂ) (E₁ := E₁) (E₂ := E₂) a).subset hx
  rw [← Trivialization.symmL_apply (R := ℝ) _ hx', ← Trivialization.symmL_apply (R := ℂ) _ hx]
  induction u with
  | tmul u v =>
    have hI₁ : (trivializationAt F₁ E₁ a).symm x (Complex.I • u) =
        Complex.I • (trivializationAt F₁ E₁ a).symm x u := by
      simpa only [Trivialization.symmL_apply _ h₁] using
        map_smul ((trivializationAt F₁ E₁ a).symmL ℂ x) Complex.I u
    have hI₂ : (trivializationAt F₂ E₂ a).symm x (Complex.I • v) =
        Complex.I • (trivializationAt F₂ E₂ a).symm x v := by
      simpa only [Trivialization.symmL_apply _ h₂] using
        map_smul ((trivializationAt F₂ E₂ a).symmL ℂ x) Complex.I v
    have hA : A ⟨u ⊗ₜ v⟩ = (2⁻¹ : ℝ) • ((⟨u ⊗ₜ[ℝ] v⟩ : ProjectiveTensor ℝ F₁ F₂) -
        ⟨(Complex.I • u) ⊗ₜ[ℝ] (Complex.I • v)⟩) := by
      simp [A, tensorOfComplex_tmul]
    rw [LinearMap.coe_toContinuousLinearMap', hA, map_smul, map_sub,
      Trivialization.symmL_apply _ hx', Trivialization.symmL_apply _ hx',
      Trivialization.symmL_apply _ hx, tensorProduct_trivializationAt_symm_apply_tmul h₁ h₂,
      tensorProduct_trivializationAt_symm_apply_tmul h₁ h₂,
      tensorProduct_trivializationAt_symm_apply_tmul h₁ h₂, hI₁, hI₂, tensorOfComplex_tmul]
  | add u v hu hv => rw [ProjectiveTensor.mk_add, map_add, map_add, hu, hv, map_add, map_add]

end Bundle

end TauCeti
