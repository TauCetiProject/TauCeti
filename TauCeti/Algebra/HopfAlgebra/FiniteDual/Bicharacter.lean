/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Bicharacter
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.LinearAlgebra.Coevaluation
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Bicharacters and the finite dual

Let `A` and `B` be bialgebras over a commutative semiring `k`. When `A` is finite projective,
contraction of the second factor turns the bicharacters in `B ⊗[k] A` (`TauCeti.IsBicharacter`)
into bialgebra morphisms from the convolution dual of `A` to `B`, and every such morphism arises
from a unique bicharacter. The morphism of a bicharacter `θ` is bijective, which means that the
pairing is perfect, exactly when `θ` is the unit of a duality between the underlying modules. No
commutativity of `A` or `B` is needed.

The legs `θ₁₂`, `θ₁₃` and `θ₂₃` of a tensor are those of `TauCeti.Algebra.Bialgebra.Bicharacter`.

## Main definitions

* `TauCeti.ConvolutionDual.contractionEquiv`: tensors in `B ⊗[k] A` as linear maps from the
  convolution dual of `A` to `B`.
* `TauCeti.IsBicharacter.toBialgHom`: the bialgebra morphism of a bicharacter.
* `TauCeti.bicharacterEquiv`: bicharacters correspond to bialgebra morphisms from the dual.

## Main results

* `TauCeti.ConvolutionDual.contractionEquiv_mul_iff`, `contractionEquiv_one_iff`,
  `contractionEquiv_comul_iff` and `contractionEquiv_counit_iff`: each equation of a bicharacter
  is one compatibility of the contraction.
* `TauCeti.IsBicharacter.toBialgHom_map`: naturality in both bialgebras.
* `TauCeti.IsBicharacter.bijective_toBialgHom_iff_exists_evaluation` and
  `TauCeti.IsBicharacter.bijective_toBialgHom_iff_exists_exactPairing`: the morphism of `θ` is
  bijective if and only if `θ` is the unit of a duality.

## References

* J. Lurie, *Elliptic Cohomology I: Spectral Abelian Varieties*, Section 3.8, for Cartier duality
  of bialgebras through dualizable objects.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace TauCeti

namespace ConvolutionDual

section Contraction

variable {k M A : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M] [AddCommMonoid A]
  [Module k A] [Module.Finite k A] [Module.Projective k A]

/-- For a finite projective module `A`, tensors in `M ⊗[k] A` are the linear maps from the
convolution dual of `A` to `M`, by contraction of the second factor. This is
`LinearMap.tensorComponentEquiv` across the convolution wrapper. -/
noncomputable def contractionEquiv : M ⊗[k] A ≃ₗ[k] (ConvolutionDual k A →ₗ[k] M) :=
  LinearMap.tensorComponentEquiv ≪≫ₗ
    LinearEquiv.arrowCongr (WithConv.linearEquiv k (Module.Dual k A)).symm (.refl k M)

/-- The linear map of a tensor contracts its second factor. -/
@[simp]
theorem contractionEquiv_apply (θ : M ⊗[k] A) (φ : ConvolutionDual k A) :
    contractionEquiv θ φ = LinearMap.tensorComponent φ.ofConv θ := by
  simp [contractionEquiv, LinearEquiv.arrowCongr_apply]

/-- Contracting the tensor of a linear map evaluates the map. -/
@[simp]
theorem tensorComponent_contractionEquiv_symm (f : ConvolutionDual k A →ₗ[k] M)
    (φ : ConvolutionDual k A) :
    LinearMap.tensorComponent φ.ofConv (contractionEquiv.symm f) = f φ := by
  rw [← contractionEquiv_apply, LinearEquiv.apply_symm_apply]

end Contraction

section Bialgebra

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]

/-- The contraction of `θ` is unital if and only if `(id ⊗ ε) θ = 1`. -/
theorem contractionEquiv_one_iff [Bialgebra k A] [Bialgebra k B] [Module.Finite k A]
    [Module.Projective k A] (θ : B ⊗[k] A) :
    contractionEquiv θ 1 = 1 ↔ Bialgebra.TensorProduct.projectLeft (R := k) θ = 1 := by
  have h : contractionEquiv θ 1 = Bialgebra.TensorProduct.projectLeft (R := k) θ := by
    rw [contractionEquiv_apply, LinearMap.ofConv_one_eq_counit, LinearMap.tensorComponent_def]
    exact (LinearMap.congr_fun Bialgebra.TensorProduct.projectLeft_toLinearMap θ).symm
  rw [h]

/-- The contraction of `θ` is multiplicative for the convolution product if and only if
`(id ⊗ Δ) θ = θ₁₂ θ₁₃`. -/
theorem contractionEquiv_mul_iff [Bialgebra k A] [Algebra k B] [Module.Finite k A]
    [Module.Projective k A] (θ : B ⊗[k] A) :
    (∀ φ ψ : ConvolutionDual k A,
      contractionEquiv θ (φ * ψ) = contractionEquiv θ φ * contractionEquiv θ ψ) ↔
      Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
        Algebra.TensorProduct.map (AlgHom.id k B) (includeLeft : A →ₐ[k] A ⊗[k] A) θ *
          Algebra.TensorProduct.map (AlgHom.id k B) (includeRight : A →ₐ[k] A ⊗[k] A) θ := by
  have hl (φ ψ : ConvolutionDual k A) (x : B ⊗[k] A) :
      LinearMap.tensorComponent (dualDistribEquiv k A (φ ⊗ₜ[k] ψ))
          (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) x) =
        contractionEquiv x (φ * ψ) := by
    have hd : dualDistribEquiv k A (φ ⊗ₜ[k] ψ) =
        LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv :=
      TensorProduct.ext' fun a a' ↦ by simp
    have hc : dualDistribEquiv k A (φ ⊗ₜ[k] ψ) ∘ₗ (Bialgebra.comulAlgHom k A).toLinearMap =
        (φ * ψ).ofConv :=
      LinearMap.ext fun a ↦ by simp [hd, LinearMap.convMul_apply]
    rw [← AlgHom.lTensor_toLinearMap_apply, LinearMap.tensorComponent_lTensor, hc,
      contractionEquiv_apply]
  have hr (φ ψ : ConvolutionDual k A) (x y : B ⊗[k] A) :
      LinearMap.tensorComponent (dualDistribEquiv k A (φ ⊗ₜ[k] ψ))
          (Algebra.TensorProduct.map (AlgHom.id k B) (includeLeft : A →ₐ[k] A ⊗[k] A) x *
            Algebra.TensorProduct.map (AlgHom.id k B) (includeRight : A →ₐ[k] A ⊗[k] A) y) =
        contractionEquiv x φ * contractionEquiv y ψ := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, add_mul, LinearMap.add_apply, hx, hx']
    | tmul b a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [map_add, mul_add, LinearMap.add_apply, hy, hy']
      | tmul b' a' => simp [smul_smul, mul_comm]
  refine ⟨fun h ↦ TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun F ↦ ?_,
    fun h φ ψ ↦ by rw [← hl, h, hr]⟩
  -- Pure tensors of functionals span the functionals on `A ⊗ A`.
  obtain ⟨w, rfl⟩ := (dualDistribEquiv k A).surjective F
  induction w using TensorProduct.inductionOn with
  | tmul φ ψ => rw [hl, hr, h]
  | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']

/-- The contraction of `θ` preserves counits if and only if `(ε ⊗ id) θ = 1`. -/
theorem contractionEquiv_counit_iff [Bialgebra k A] [Bialgebra k B] [Module.Finite k A]
    [Module.Projective k A] (θ : B ⊗[k] A) :
    (∀ φ : ConvolutionDual k A,
      Coalgebra.counit (R := k) (contractionEquiv θ φ) = Coalgebra.counit (R := k) φ) ↔
      Bialgebra.TensorProduct.projectRight (R := k) θ = 1 := by
  have h (φ : ConvolutionDual k A) : Coalgebra.counit (R := k) (contractionEquiv θ φ) =
      φ.ofConv (Bialgebra.TensorProduct.projectRight (R := k) θ) := by
    rw [contractionEquiv_apply]
    exact (LinearMap.congr_fun (LinearMap.comp_tensorComponent Coalgebra.counit φ.ofConv) θ).trans
      (congrArg φ.ofConv
        (LinearMap.congr_fun Bialgebra.TensorProduct.projectRight_toLinearMap θ).symm)
  simp only [h, counit_apply]
  exact ⟨fun hθ ↦ Module.eval_apply_injective k
    (LinearMap.ext fun φ ↦ hθ (WithConv.toConv φ)), fun hθ φ ↦ by rw [hθ]⟩

/-- The contraction of `θ` preserves comultiplications if and only if
`(Δ ⊗ id) θ = θ₁₃ θ₂₃`. -/
theorem contractionEquiv_comul_iff [Algebra k A] [Bialgebra k B] [Module.Finite k A]
    [Module.Projective k A] (θ : B ⊗[k] A) :
    (∀ φ : ConvolutionDual k A, Coalgebra.comul (R := k) (contractionEquiv θ φ) =
      TensorProduct.map (contractionEquiv θ) (contractionEquiv θ) (Coalgebra.comul φ)) ↔
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) θ =
        Algebra.TensorProduct.map (includeLeft : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ *
          Algebra.TensorProduct.map (includeRight : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ := by
  have hl (φ : ConvolutionDual k A) (x : B ⊗[k] A) :
      LinearMap.tensorComponent φ.ofConv
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) x) =
        Coalgebra.comul (contractionEquiv x φ) := by
    rw [← AlgHom.rTensor_toLinearMap_apply, LinearMap.tensorComponent_rTensor,
      Bialgebra.toLinearMap_comulAlgHom, contractionEquiv_apply]
  -- For pure tensors `x` and `y` the right side evaluates `w` at the two factors in `A`.
  have hw (b b' : B) (a a' : A) (w : ConvolutionDual k A ⊗[k] ConvolutionDual k A) :
      TensorProduct.map (contractionEquiv (b ⊗ₜ[k] a)) (contractionEquiv (b' ⊗ₜ[k] a')) w =
        dualDistribEquiv k A w (a ⊗ₜ[k] a') • (b ⊗ₜ[k] b') := by
    induction w using TensorProduct.inductionOn with
    | tmul φ ψ => simp [← TensorProduct.smul_tmul', smul_smul, mul_comm]
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, add_smul, hw, hw']
  have hr (φ : ConvolutionDual k A) (x y : B ⊗[k] A) :
      LinearMap.tensorComponent φ.ofConv
          (Algebra.TensorProduct.map (includeLeft : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) x *
            Algebra.TensorProduct.map (includeRight : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) y) =
        TensorProduct.map (contractionEquiv x) (contractionEquiv y) (Coalgebra.comul φ) := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      simp only [map_add, add_mul, TensorProduct.map_add_left, LinearMap.add_apply, hx, hx']
    | tmul b a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' =>
        simp only [map_add, mul_add, TensorProduct.map_add_right, LinearMap.add_apply, hy, hy']
      | tmul b' a' =>
        rw [hw, dualDistribEquiv_comul_apply]
        simp
  refine ⟨fun h ↦ TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_,
    fun h φ ↦ by rw [← hl, h, hr]⟩
  have := h (WithConv.toConv φ)
  rwa [← hl, ← hr] at this

end Bialgebra

end ConvolutionDual

section Equivalence

open ConvolutionDual

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B]
  [Bialgebra k B] [Module.Finite k A] [Module.Projective k A]

/-- The bialgebra morphism from the convolution dual of `A` to `B` given by a bicharacter in
`B ⊗[k] A`: contraction of the second factor. -/
noncomputable def IsBicharacter.toBialgHom {θ : B ⊗[k] A} (h : IsBicharacter θ) :
    ConvolutionDual k A →ₐc[k] B :=
  .ofAlgHom
    (.ofLinearMap (contractionEquiv θ) ((contractionEquiv_one_iff θ).2 h.counit_right)
      ((contractionEquiv_mul_iff θ).2 h.comul_right))
    (AlgHom.ext ((contractionEquiv_counit_iff θ).2 h.counit_left))
    (AlgHom.ext fun φ ↦ ((contractionEquiv_comul_iff θ).2 h.comul_left φ).symm)

/-- The morphism of a bicharacter contracts its second factor. -/
@[simp]
theorem IsBicharacter.toBialgHom_apply {θ : B ⊗[k] A} (h : IsBicharacter θ)
    (φ : ConvolutionDual k A) :
    h.toBialgHom φ = LinearMap.tensorComponent φ.ofConv θ :=
  contractionEquiv_apply θ φ

/-- The tensor of a bialgebra morphism from the convolution dual is a bicharacter. -/
theorem isBicharacter_contractionEquiv_symm (f : ConvolutionDual k A →ₐc[k] B) :
    IsBicharacter (contractionEquiv.symm (f : ConvolutionDual k A →ₐ[k] B).toLinearMap) where
  comul_left := (contractionEquiv_comul_iff _).1 fun φ ↦ by
    rw [LinearEquiv.apply_symm_apply]
    exact (CoalgHomClass.map_comp_comul_apply f φ).symm
  comul_right := (contractionEquiv_mul_iff _).1 fun φ ψ ↦ by
    rw [LinearEquiv.apply_symm_apply]
    exact map_mul f φ ψ
  counit_left := (contractionEquiv_counit_iff _).1 fun φ ↦ by
    rw [LinearEquiv.apply_symm_apply]
    exact CoalgHomClass.counit_comp_apply f φ
  counit_right := (contractionEquiv_one_iff _).1 <| by
    rw [LinearEquiv.apply_symm_apply]
    exact map_one f

/-- **Bicharacters are bialgebra morphisms from the dual.** For a finite projective bialgebra `A`
and any bialgebra `B`, contraction of the second factor is a bijection from the bicharacters in
`B ⊗[k] A` to the bialgebra morphisms from the convolution dual of `A` to `B`. -/
noncomputable def bicharacterEquiv :
    {θ : B ⊗[k] A // IsBicharacter θ} ≃ (ConvolutionDual k A →ₐc[k] B) where
  toFun θ := θ.property.toBialgHom
  invFun f := ⟨_, isBicharacter_contractionEquiv_symm f⟩
  left_inv θ := Subtype.ext <| contractionEquiv.injective <| LinearMap.ext fun φ ↦ by simp
  right_inv f := BialgHom.ext fun φ ↦ by simp

/-- The correspondence sends a bicharacter to its contraction. -/
@[simp]
theorem bicharacterEquiv_apply (θ : {θ : B ⊗[k] A // IsBicharacter θ}) :
    bicharacterEquiv θ = θ.property.toBialgHom :=
  (rfl)

/-- The bicharacter of a bialgebra morphism `f` is characterized by its contractions, which are
the values of `f`. -/
@[simp]
theorem tensorComponent_bicharacterEquiv_symm (f : ConvolutionDual k A →ₐc[k] B)
    (φ : ConvolutionDual k A) :
    LinearMap.tensorComponent φ.ofConv (bicharacterEquiv.symm f).val = f φ :=
  tensorComponent_contractionEquiv_symm _ φ

/-- **Naturality of the correspondence.** The image of a bicharacter under `f ⊗ g` corresponds to
the composite of its morphism with `f` and the dual of `g`. -/
theorem IsBicharacter.toBialgHom_map {A' B' : Type*} [Semiring A'] [Bialgebra k A'] [Semiring B']
    [Bialgebra k B'] [Module.Finite k A'] [Module.Projective k A'] {θ : B ⊗[k] A}
    (h : IsBicharacter θ) (f : B →ₐc[k] B') (g : A →ₐc[k] A') :
    (h.map f g).toBialgHom = f.comp (h.toBialgHom.comp (ConvolutionDual.map k g)) := by
  ext φ
  have hφ : φ.ofConv ∘ₗ (g : A →ₐ[k] A').toLinearMap = (ConvolutionDual.map k g φ).ofConv :=
    LinearMap.ext fun a ↦ by simp
  rw [toBialgHom_apply, ← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, LinearMap.tensorComponent_map, hφ]
  simp

/-- The morphism of a bicharacter is bijective if and only if contraction of the underlying
tensor is a bijection on the linear dual. -/
theorem IsBicharacter.bijective_toBialgHom_iff {θ : B ⊗[k] A} (h : IsBicharacter θ) :
    Function.Bijective h.toBialgHom ↔
      Function.Bijective (fun φ : Module.Dual k A ↦ LinearMap.tensorComponent φ θ) := by
  have hcomp : ⇑h.toBialgHom = (fun φ : Module.Dual k A ↦ LinearMap.tensorComponent φ θ) ∘
      WithConv.linearEquiv k (Module.Dual k A) :=
    funext fun φ ↦ by simp
  rw [hcomp, Function.Bijective.of_comp_iff _ (WithConv.linearEquiv k _).bijective]

/-- **Perfect bicharacters are units of a duality.** The bialgebra morphism of a bicharacter `θ`
is bijective if and only if there is an evaluation `e : A ⊗ B → k` that satisfies the two triangle
identities with `θ`. -/
theorem IsBicharacter.bijective_toBialgHom_iff_exists_evaluation {θ : B ⊗[k] A}
    (h : IsBicharacter θ) :
    Function.Bijective h.toBialgHom ↔
      ∃ e : A ⊗[k] B →ₗ[k] k,
        (∀ b : B, TensorProduct.rid k B
          (e.lTensor B (TensorProduct.assoc k B A B (θ ⊗ₜ[k] b))) = b) ∧
        ∀ a : A, TensorProduct.lid k A
          (e.rTensor A ((TensorProduct.assoc k A B A).symm (a ⊗ₜ[k] θ))) = a :=
  h.bijective_toBialgHom_iff.trans
    (TensorProduct.bijective_tensorComponent_iff_exists_evaluation θ)

end Equivalence

section ExactPairing

open CategoryTheory MonoidalCategory

universe u

-- The monoidal category `ModuleCat.{u} k` needs `k` in the universe of the modules.
variable {k A B : Type u} [CommRing k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]
  [Module.Finite k A] [Module.Projective k A]

/-- **Perfect bicharacters, in the monoidal category of modules.** The bialgebra morphism of a
bicharacter `θ` in `B ⊗ A` is bijective if and only if `θ` is the coevaluation of an exact pairing
of `B` and `A` in `ModuleCat k`. -/
theorem IsBicharacter.bijective_toBialgHom_iff_exists_exactPairing {θ : B ⊗[k] A}
    (h : IsBicharacter θ) :
    Function.Bijective h.toBialgHom ↔
      ∃ _ : ExactPairing (ModuleCat.of k B) (ModuleCat.of k A),
        (η_ (ModuleCat.of k B) (ModuleCat.of k A)).hom (1 : k) = θ :=
  h.bijective_toBialgHom_iff.trans
    (ModuleCat.exists_exactPairing_coevaluation_eq_iff_bijective
      (M := ModuleCat.of k B) (N := ModuleCat.of k A) θ).symm

end ExactPairing

end TauCeti
