/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorProduct
public import TauCeti.Algebra.Category.ModuleCat.ExactPairing
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Duality

/-!
# Bicharacters and the finite dual

Let `A` and `B` be bialgebras over a commutative semiring `k`. A pairing of the monoid schemes
`Spec B` and `Spec A` with values in the multiplicative monoid of the affine line is a function on
their product, that is a tensor `θ : B ⊗[k] A`, which is multiplicative and unital in each
variable. These tensors are the bicharacters of this file.

When `A` is finite projective, contraction of the second factor turns bicharacters into bialgebra
morphisms from the convolution dual of `A` to `B`, and every such morphism arises from a unique
bicharacter. The pairing is perfect, which means that this morphism is an isomorphism, exactly
when `θ` is the unit of a duality between the underlying modules. No commutativity of `A` or `B`
is needed.

For `θ = Σ bᵢ ⊗ aᵢ` the legs in the triple tensor products are images of `θ` under Mathlib's
`Algebra.TensorProduct.map`, `includeLeft` and `includeRight`, as for `TauCeti.RMatrix`:

* `θ₁₃ = Σ (bᵢ ⊗ 1) ⊗ aᵢ` and `θ₂₃ = Σ (1 ⊗ bᵢ) ⊗ aᵢ` in `(B ⊗[k] B) ⊗[k] A`;
* `θ₁₂ = Σ bᵢ ⊗ (aᵢ ⊗ 1)` and `θ₁₃ = Σ bᵢ ⊗ (1 ⊗ aᵢ)` in `B ⊗[k] (A ⊗[k] A)`.

## Main definitions

* `TauCeti.IsBicharacter`: tensors that are multiplicative and unital in both variables.
* `TauCeti.ConvolutionDual.contractionEquiv`: tensors in `B ⊗[k] A` as linear maps from the
  convolution dual of `A` to `B`.
* `TauCeti.IsBicharacter.toBialgHom`: the bialgebra morphism of a bicharacter.
* `TauCeti.bicharacterEquiv`: bicharacters correspond to bialgebra morphisms from the dual.

## Main results

* `TauCeti.isBicharacter_comm_iff` and `TauCeti.IsBicharacter.map`: exchange of the variables,
  and images under bialgebra morphisms.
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

section Defs

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B]
  [Bialgebra k B]

/-- A tensor `θ : B ⊗[k] A` is a **bicharacter** if it is multiplicative and unital in each
variable: `(Δ ⊗ id) θ = θ₁₃ θ₂₃`, `(id ⊗ Δ) θ = θ₁₂ θ₁₃`, `(ε ⊗ id) θ = 1` and
`(id ⊗ ε) θ = 1`. As a function on `Spec B × Spec A`, it is then a pairing of monoid schemes with
values in the multiplicative monoid of the affine line. -/
structure IsBicharacter (θ : B ⊗[k] A) : Prop where
  /-- `(Δ ⊗ id) θ = θ₁₃ θ₂₃` in `(B ⊗[k] B) ⊗[k] A`. -/
  comul_left :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) θ =
      Algebra.TensorProduct.map (includeLeft : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ *
        Algebra.TensorProduct.map (includeRight : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ
  /-- `(id ⊗ Δ) θ = θ₁₂ θ₁₃` in `B ⊗[k] (A ⊗[k] A)`. -/
  comul_right :
    Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
      Algebra.TensorProduct.map (AlgHom.id k B) (includeLeft : A →ₐ[k] A ⊗[k] A) θ *
        Algebra.TensorProduct.map (AlgHom.id k B) (includeRight : A →ₐ[k] A ⊗[k] A) θ
  /-- `(ε ⊗ id) θ = 1`. -/
  counit_left : Bialgebra.TensorProduct.projectRight (R := k) θ = 1
  /-- `(id ⊗ ε) θ = 1`. -/
  counit_right : Bialgebra.TensorProduct.projectLeft (R := k) θ = 1

/-- The unit of `B ⊗[k] A` is a bicharacter: the trivial pairing. -/
theorem isBicharacter_one : IsBicharacter (1 : B ⊗[k] A) where
  comul_left := by simp only [map_one, mul_one]
  comul_right := by simp only [map_one, mul_one]
  counit_left := map_one _
  counit_right := map_one _

/-- **Bicharacters are symmetric in the two variables.** Exchanging the factors of a bicharacter
gives a bicharacter. -/
theorem IsBicharacter.comm {θ : B ⊗[k] A} (h : IsBicharacter θ) :
    IsBicharacter (Algebra.TensorProduct.comm k B A θ) where
  comul_left := by
    rw [← Algebra.TensorProduct.comm_comp_map_apply, h.comul_right, map_mul,
      Algebra.TensorProduct.comm_comp_map_apply, Algebra.TensorProduct.comm_comp_map_apply]
  comul_right := by
    rw [← Algebra.TensorProduct.comm_comp_map_apply, h.comul_left, map_mul,
      Algebra.TensorProduct.comm_comp_map_apply, Algebra.TensorProduct.comm_comp_map_apply]
  counit_left := by
    rw [← h.counit_right]
    clear h
    induction θ using TensorProduct.inductionOn with
    | tmul b a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  counit_right := by
    rw [← h.counit_left]
    clear h
    induction θ using TensorProduct.inductionOn with
    | tmul b a => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- A tensor is a bicharacter if and only if the tensor with exchanged factors is one. -/
@[simp]
theorem isBicharacter_comm_iff {θ : B ⊗[k] A} :
    IsBicharacter (Algebra.TensorProduct.comm k B A θ) ↔ IsBicharacter θ := by
  refine ⟨fun h ↦ ?_, IsBicharacter.comm⟩
  have hθ : Algebra.TensorProduct.comm k A B (Algebra.TensorProduct.comm k B A θ) = θ :=
    (Algebra.TensorProduct.comm k B A).symm_apply_apply θ
  exact hθ ▸ h.comm

variable {A' B' : Type*} [Semiring A'] [Bialgebra k A'] [Semiring B'] [Bialgebra k B']

/-- The image of a bicharacter under a bialgebra morphism of the left factor. -/
private theorem IsBicharacter.map_left {θ : B ⊗[k] A} (h : IsBicharacter θ) (f : B →ₐc[k] B') :
    IsBicharacter (Algebra.TensorProduct.map (f : B →ₐ[k] B') (AlgHom.id k A) θ) where
  comul_left := by
    let F : B →ₐ[k] B' := f
    -- `f ⊗ f` commutes with the comultiplication and with both inclusions of the factors.
    have hcomp {u : B →ₐ[k] B ⊗[k] B} {u' : B' →ₐ[k] B' ⊗[k] B'}
        (hu : (Algebra.TensorProduct.map F F).comp u = u'.comp F) (z : B ⊗[k] A) :
        Algebra.TensorProduct.map u' (AlgHom.id k A)
            (Algebra.TensorProduct.map F (AlgHom.id k A) z) =
          Algebra.TensorProduct.map (Algebra.TensorProduct.map F F) (AlgHom.id k A)
            (Algebra.TensorProduct.map u (AlgHom.id k A) z) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
        ← Algebra.TensorProduct.map_comp, hu]
    have hcomul : (Algebra.TensorProduct.map F F).comp (Bialgebra.comulAlgHom k B) =
        (Bialgebra.comulAlgHom k B').comp F :=
      AlgHom.ext fun b ↦ CoalgHomClass.map_comp_comul_apply f b
    rw [hcomp hcomul, h.comul_left, map_mul,
      ← hcomp (Algebra.TensorProduct.map_comp_includeLeft F F),
      ← hcomp (Algebra.TensorProduct.map_comp_includeRight F F)]
  comul_right := by
    have hcomp (u : A →ₐ[k] A ⊗[k] A) (z : B ⊗[k] A) :
        Algebra.TensorProduct.map (AlgHom.id k B') u
            (Algebra.TensorProduct.map (f : B →ₐ[k] B') (AlgHom.id k A) z) =
          Algebra.TensorProduct.map (f : B →ₐ[k] B') (AlgHom.id k (A ⊗[k] A))
            (Algebra.TensorProduct.map (AlgHom.id k B) u z) := by
      simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
        AlgHom.comp_id]
    rw [hcomp, h.comul_right, map_mul, ← hcomp, ← hcomp]
  counit_left := by
    rw [← h.counit_left]
    clear h
    induction θ using TensorProduct.inductionOn with
    | tmul b a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  counit_right := by
    rw [← map_one f, ← h.counit_right]
    clear h
    induction θ using TensorProduct.inductionOn with
    | tmul b a => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Bialgebra morphisms of the two factors send bicharacters to bicharacters. -/
theorem IsBicharacter.map {θ : B ⊗[k] A} (h : IsBicharacter θ) (f : B →ₐc[k] B')
    (g : A →ₐc[k] A') :
    IsBicharacter (Algebra.TensorProduct.map (f : B →ₐ[k] B') (g : A →ₐ[k] A') θ) := by
  have hg := ((h.map_left f).comm.map_left g).comm
  rw [Algebra.TensorProduct.comm_comp_map_apply] at hg
  have hcomm (z : B' ⊗[k] A) :
      Algebra.TensorProduct.comm k A B' (Algebra.TensorProduct.comm k B' A z) = z :=
    (Algebra.TensorProduct.comm k B' A).symm_apply_apply z
  rwa [hcomm, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
    AlgHom.comp_id] at hg

end Defs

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

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B]
  [Bialgebra k B] [Module.Finite k A] [Module.Projective k A]

/-- The contraction of `θ` is unital if and only if `(id ⊗ ε) θ = 1`. -/
theorem contractionEquiv_one_iff (θ : B ⊗[k] A) :
    contractionEquiv θ 1 = 1 ↔ Bialgebra.TensorProduct.projectLeft (R := k) θ = 1 := by
  have h : contractionEquiv θ 1 = Bialgebra.TensorProduct.projectLeft (R := k) θ := by
    rw [contractionEquiv_apply]
    induction θ using TensorProduct.inductionOn with
    | tmul b a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h]

/-- The contraction of `θ` is multiplicative for the convolution product if and only if
`(id ⊗ Δ) θ = θ₁₂ θ₁₃`. -/
theorem contractionEquiv_mul_iff (θ : B ⊗[k] A) :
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
    induction x using TensorProduct.inductionOn with
    | tmul b a => simp [hd, LinearMap.convMul_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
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
theorem contractionEquiv_counit_iff (θ : B ⊗[k] A) :
    (∀ φ : ConvolutionDual k A,
      Coalgebra.counit (R := k) (contractionEquiv θ φ) = Coalgebra.counit (R := k) φ) ↔
      Bialgebra.TensorProduct.projectRight (R := k) θ = 1 := by
  have h (φ : ConvolutionDual k A) : Coalgebra.counit (R := k) (contractionEquiv θ φ) =
      φ.ofConv (Bialgebra.TensorProduct.projectRight (R := k) θ) := by
    rw [contractionEquiv_apply]
    induction θ using TensorProduct.inductionOn with
    | tmul b a => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [h, counit_apply]
  exact ⟨fun hθ ↦ Module.eval_apply_injective k
    (LinearMap.ext fun φ ↦ hθ (WithConv.toConv φ)), fun hθ φ ↦ by rw [hθ]⟩

/-- The contraction of `θ` preserves comultiplications if and only if
`(Δ ⊗ id) θ = θ₁₃ θ₂₃`. -/
theorem contractionEquiv_comul_iff (θ : B ⊗[k] A) :
    (∀ φ : ConvolutionDual k A, Coalgebra.comul (R := k) (contractionEquiv θ φ) =
      TensorProduct.map (contractionEquiv θ) (contractionEquiv θ) (Coalgebra.comul φ)) ↔
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) θ =
        Algebra.TensorProduct.map (includeLeft : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ *
          Algebra.TensorProduct.map (includeRight : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ := by
  have hl (φ : ConvolutionDual k A) (x : B ⊗[k] A) :
      LinearMap.tensorComponent φ.ofConv
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) x) =
        Coalgebra.comul (contractionEquiv x φ) := by
    induction x using TensorProduct.inductionOn with
    | tmul b a => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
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
  simp only [BialgHom.coe_comp, Function.comp_apply, toBialgHom_apply]
  clear h
  induction θ using TensorProduct.inductionOn with
  | tmul b a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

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
