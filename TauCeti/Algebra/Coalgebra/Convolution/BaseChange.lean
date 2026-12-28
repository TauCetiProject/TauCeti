/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Convolution over a base-changed coalgebra

Let `C` be a coalgebra over `R` and `S` a commutative `R`-algebra, so that `S ⊗[R] C` is a
coalgebra over `S` with `Δ (1 ⊗ c) = ∑ (1 ⊗ c₁) ⊗ (1 ⊗ c₂)`. Restricting `S`-linear maps out of
`S ⊗[R] C` along `c ↦ 1 ⊗ c` therefore turns their convolution product into the convolution
product over `C` of the restrictions.

The statement reads the values through a ring homomorphism `ψ`, so that the two convolution
algebras may use different copies of the value ring, for instance type synonyms carrying
different module structures.

## Main results

* `LinearMap.map_convMul_apply_one_tmul`: restriction along `c ↦ 1 ⊗ c` is multiplicative for
  convolution.
* `LinearMap.apply_tensorComponent_comul_one_tmul`: the same for functionals, with the convolution
  over `S ⊗[R] C` written as two successive contractions of the comultiplication.
* `LinearMap.toConv_baseChange_convMul`: scalar extension `f ↦ S ⊗ f` is multiplicative for
  convolution.
-/

public section

open scoped TensorProduct
open WithConv

namespace LinearMap

variable {R S C B₁ B₂ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Semiring B₁] [Algebra S B₁] [Semiring B₂] [Algebra R B₂]

/-- **Convolution commutes with restriction along `c ↦ 1 ⊗ c`.** If `ψ` carries the values of
`F₁` and `F₂` on `1 ⊗ c` to those of `G₁` and `G₂` on `c`, it carries the value of the
convolution `F₁ * F₂` on `1 ⊗ c` to that of `G₁ * G₂` on `c`. -/
theorem map_convMul_apply_one_tmul (ψ : B₁ →+* B₂)
    (F₁ F₂ : WithConv (S ⊗[R] C →ₗ[S] B₁)) (G₁ G₂ : WithConv (C →ₗ[R] B₂))
    (h₁ : ∀ c, ψ (F₁ (1 ⊗ₜ c)) = G₁ c) (h₂ : ∀ c, ψ (F₂ (1 ⊗ₜ c)) = G₂ c) (c : C) :
    ψ ((F₁ * F₂) (1 ⊗ₜ c)) = (G₁ * G₂) c := by
  rw [convMul_apply, convMul_apply, TensorProduct.comul_tmul, CommSemiring.comul_apply]
  induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul a b => simp [h₁, h₂]

/-- **Successive contractions restrict to convolution along `c ↦ 1 ⊗ c`.** If the functionals `F₁`
and `F₂` on `S ⊗ C` have the values of `G₁` and `G₂` on `1 ⊗ c`, then contracting the
comultiplication of `1 ⊗ c` with `F₂` and then with `F₁` gives the value of the convolution
`G₁ * G₂` on `c`. -/
theorem apply_tensorComponent_comul_one_tmul (F₁ F₂ : S ⊗[R] C →ₗ[S] S)
    (G₁ G₂ : WithConv (C →ₗ[R] S)) (h₁ : ∀ c, F₁ (1 ⊗ₜ c) = G₁ c) (h₂ : ∀ c, F₂ (1 ⊗ₜ c) = G₂ c)
    (c : C) :
    F₁ (tensorComponent F₂ (Coalgebra.comul (1 ⊗ₜ[R] c))) = (G₁ * G₂) c := by
  have h := map_convMul_apply_one_tmul (RingHom.id S) (toConv F₁) (toConv F₂) G₁ G₂
    (fun c ↦ by rw [RingHom.id_apply, ofConv_toConv, h₁])
    (fun c ↦ by rw [RingHom.id_apply, ofConv_toConv, h₂]) c
  rwa [RingHom.id_apply, convMul_eq_comp_tensorComponent, ofConv_toConv, ofConv_toConv,
    LinearMap.comp_apply, LinearMap.comp_apply] at h

/-- **Scalar extension of linear maps is multiplicative for convolution.** -/
@[simp]
theorem toConv_baseChange_convMul {R C A : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C] [Semiring A] [Algebra R A]
    (f g : WithConv (C →ₗ[R] A)) :
    toConv ((f * g).ofConv.baseChange S) =
      toConv (f.ofConv.baseChange S) * toConv (g.ofConv.baseChange S) := by
  refine ofConv_injective (TensorProduct.AlgebraTensorModule.ext fun s c ↦ ?_)
  simp [convMul_def, ← (Coalgebra.Repr.arbitrary R c).eq, TensorProduct.tmul_sum]

end LinearMap
