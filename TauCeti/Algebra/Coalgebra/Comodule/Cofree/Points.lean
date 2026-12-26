/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction

/-!
# The cofree comodule as a comodule of functions

Let `C` be a bialgebra over a commutative semiring `R`, the coordinate algebra of an affine monoid
scheme `G` when `C` is commutative, and let `M` be an `R`-module. A tensor `F : M ⊗[R] C` is an
`M`-valued regular function on `G`: its value at a point `g : C →ₐ[R] A` is
`TauCeti.Comodule.pointCochain M g F : A ⊗[R] M`, obtained by pushing the `C`-factor of `F` through
`g`. This file reads the structure of the cofree comodule `TauCeti.Comodule.cofree R C M` on
`M ⊗[R] C` in these terms:

* the counit projection `TauCeti.Comodule.cofreeCounit` is evaluation at the identity point;
* a point `a` acts by right translation, `(a • F)(g) = F(g a)`.

Neither statement needs a hypothesis on `M`, and both hold for points with values in every
commutative `R`-algebra, not only in `R`. Right translation passes to every comodule `N` with a
comodule morphism `ι : N → M ⊗[R] C`, in particular to the subcomodules of `M ⊗[R] C`: such a
morphism is a family of functions on which the points of `G` act by right translation.

Over a Hopf algebra, the antipode replaces a function `F` by `F'(g) = F(g⁻¹)`, the value of
`(id ⊗ S) F` (`TauCeti.Comodule.pointCochain_lTensor_antipode`), and right translation becomes
left translation by the inverse, `(a • F')(g) = F'(a⁻¹ g)`.

## Main declarations

* `TauCeti.Comodule.pointCochain_convOne`: the value of `F` at the identity point
  is `1 ⊗ (id ⊗ ε) F`.
* `TauCeti.Comodule.pointCochain_ofId_comp` and
  `TauCeti.Comodule.liftBaseChange_pointCochain_ofId_comp`: the value at the image in `A` of an
  `R`-valued point.
* `TauCeti.Comodule.liftBaseChange_pointCochain_comp_endOfPoint_cofree`: evaluating at `g` after
  acting by a point `a` is evaluating at `g * a`.
* `TauCeti.Comodule.Hom.liftBaseChange_pointCochain_comp_endOfPoint`: the same for a comodule
  with a morphism to the cofree comodule.
* `TauCeti.Comodule.Hom.liftBaseChange_pointCochain_lTensor_antipode_comp_endOfPoint`: over a
  Hopf algebra, points act on the functions with inverted argument by left translation by the
  inverse.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.3.3.
-/

public section

open scoped TensorProduct
open WithConv

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.Comodule

variable {R C A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable (M : Type*) [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- **Values at base-valued points.** The value of an `M`-valued function `F : M ⊗[R] C` at the
image in `A` of a point `s` with values in `R` is `1 ⊗ F(s)`, where `F(s)` is read in
`R ⊗[R] M ≃ M`. -/
theorem pointCochain_ofId_comp [Semiring C] [Algebra R C] (s : C →ₐ[R] R) (F : M ⊗[R] C) :
    pointCochain M ((Algebra.ofId R A).comp s) F =
      1 ⊗ₜ[R] TensorProduct.lid R M (pointCochain M s F) := by
  induction F with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  | tmul m c => simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **Values of a family of functions at base-valued points.** Let `u : N → M ⊗[R] C` be a family of
`M`-valued functions. Evaluation at the image in `A` of a point `s` with values in `R`, extended to
`A ⊗[R] N`, is the base change to `A` of the evaluation at `s`. -/
theorem liftBaseChange_pointCochain_ofId_comp [Semiring C] [Algebra R C] (s : C →ₐ[R] R)
    (u : N →ₗ[R] M ⊗[R] C) :
    (pointCochain M ((Algebra.ofId R A).comp s) ∘ₗ u).liftBaseChange A =
      ((TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s ∘ₗ u).baseChange A := by
  refine TensorProduct.AlgebraTensorModule.ext fun a n ↦ ?_
  simp [pointCochain_ofId_comp, TensorProduct.smul_tmul']

section Bialgebra

variable [Semiring C] [Bialgebra R C]

/-- **Evaluation at the identity.** The value of an `M`-valued function `F : M ⊗[R] C` at the
identity point is its counit projection `(id ⊗ ε) F`, extended to the value algebra. -/
@[simp]
theorem pointCochain_convOne (F : M ⊗[R] C) :
    pointCochain M (1 : WithConv (C →ₐ[R] A)).ofConv F = 1 ⊗ₜ[R] cofreeCounit R C M F := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  | tmul m c =>
    rw [pointCochain_tmul, cofreeCounit_tmul, AlgHom.convOne_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **Right translation.** A point `a` acts on the cofree comodule `M ⊗[R] C` of `M`-valued
functions by right translation: evaluating at a point `g` after acting by `a` is evaluating at
the product `g * a`. -/
theorem liftBaseChange_pointCochain_comp_endOfPoint_cofree (g a : WithConv (C →ₐ[R] A)) :
    (pointCochain M g.ofConv).liftBaseChange A ∘ₗ endOfPoint (M ⊗[R] C) a.ofConv =
      (pointCochain M (g * a).ofConv).liftBaseChange A := by
  refine TensorProduct.AlgebraTensorModule.ext fun r F ↦ ?_
  rw [LinearMap.comp_apply, endOfPoint_tmul, map_smul, LinearMap.liftBaseChange_tmul,
    pointCochain_convMul]
  congr 1
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul m c =>
    rw [cofree_coact_tmul, LinearMap.lTensor_tmul]
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul x y => simp [TensorProduct.smul_tmul', mul_comm]

variable {M} [Comodule R C N]

/-- **Right translation of a family of functions.** A comodule morphism `ι : N → M ⊗[R] C` to the
cofree comodule reads the elements of `N` as `M`-valued functions, on which a point `a` acts by
right translation: evaluating at a point `g` after acting by `a` is evaluating at the product
`g * a`. -/
theorem Hom.liftBaseChange_pointCochain_comp_endOfPoint (ι : Hom R C N (M ⊗[R] C))
    (g a : WithConv (C →ₐ[R] A)) :
    (pointCochain M g.ofConv ∘ₗ ι.toLinearMap).liftBaseChange A ∘ₗ endOfPoint N a.ofConv =
      (pointCochain M (g * a).ofConv ∘ₗ ι.toLinearMap).liftBaseChange A := by
  rw [LinearMap.liftBaseChange_comp, LinearMap.comp_assoc, baseChange_comp_endOfPoint,
    ← LinearMap.comp_assoc, liftBaseChange_pointCochain_comp_endOfPoint_cofree,
    ← LinearMap.liftBaseChange_comp]

end Bialgebra

section HopfAlgebra

variable {M} [Semiring C] [HopfAlgebra R C] [Comodule R C N]

/-- **Left translation of the functions with inverted argument.** Over a Hopf algebra, let a
comodule morphism `ι : N → M ⊗[R] C` to the cofree comodule read the elements of `N` as
`M`-valued functions `F`, and let `F'(g) = F(g⁻¹)` be the value of `(id ⊗ S) F`. A point `a`
acts on the functions `F'` by left translation by its inverse: `(a • F')(g) = F'(a⁻¹ g)`. -/
theorem Hom.liftBaseChange_pointCochain_lTensor_antipode_comp_endOfPoint
    (ι : Hom R C N (M ⊗[R] C)) (g a : WithConv (C →ₐ[R] A)) :
    (pointCochain M g.ofConv ∘ₗ (HopfAlgebra.antipode R (A := C)).lTensor M ∘ₗ
          ι.toLinearMap).liftBaseChange A ∘ₗ endOfPoint N a.ofConv =
      (pointCochain M (a⁻¹ * g).ofConv ∘ₗ (HopfAlgebra.antipode R (A := C)).lTensor M ∘ₗ
        ι.toLinearMap).liftBaseChange A := by
  have key (p : WithConv (C →ₐ[R] A)) :
      pointCochain M p.ofConv ∘ₗ (HopfAlgebra.antipode R (A := C)).lTensor M =
        pointCochain M (p⁻¹).ofConv :=
    LinearMap.ext (pointCochain_lTensor_antipode M p)
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, key, key, mul_inv_rev, inv_inv]
  exact ι.liftBaseChange_pointCochain_comp_endOfPoint g⁻¹ a

end HopfAlgebra

end TauCeti.Comodule
