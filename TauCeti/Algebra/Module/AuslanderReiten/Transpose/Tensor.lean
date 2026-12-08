/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Transpose.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightExactness
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Tensoring the Auslander--Reiten transpose

Let `p : P₁ → P₀` be a map of finitely generated projective left modules over a possibly
noncommutative `k`-algebra `A`, and let `Tr p` be its Auslander--Reiten transpose, the cokernel of
`Hom_A(P₀, A) → Hom_A(P₁, A)`, a right `A`-module. For every left `A`-module `M`, tensoring with
`M` commutes with this cokernel, and `Hom_A(P, A) ⊗_A M = Hom_A(P, M)` for a finitely generated
projective `P`. Hence

`Tr p ⊗_A M ≃ Hom_A(P₁, M) ⧸ range (Hom_A(P₀, M) → Hom_A(P₁, M))`

(`TauCeti.AuslanderReitenTranspose.tensorEquiv`), sending `[φ] ⊗ m` to the class of
`x ↦ φ(x) • m`. When `0 → P₁ → P₀ → X → 0` is exact, the right-hand side is `Ext¹_A(X, M)`, so
`Ext¹_A(X, M) ≃ Tr p ⊗_A M` with `Tr p ≃ Ext¹_A(X, A)` (`TauCeti.transposeTensorEquivExt`). Over a
hereditary Artin algebra the dual `X = D A` of the regular module has such a resolution, and this
gives the description `τ⁻ M ≃ Ext¹_A(D A, A) ⊗_A M` of the inverse Auslander--Reiten translate.

## Main definitions

* `TauCeti.AuslanderReitenTranspose.tensorEquiv`: the identification of `Tr p ⊗_A M` with the
  cokernel of restriction `Hom_A(P₀, M) → Hom_A(P₁, M)` along `p`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section IV.2.
* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
-/

public section

namespace TauCeti

namespace AuslanderReitenTranspose

open BalancedTensorProduct

variable {A : Type*} [Ring A] (k : Type*) [CommRing k] [Algebra k A]
  {P₀ P₁ : Type*} [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
  (p : P₁ →ₗ[A] P₀) (M : Type*) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- The quotient map onto the transpose is a cokernel of restriction along `p`. -/
theorem exact_lcomp_mk : Function.Exact (p.lcomp Aᵐᵒᵖ A) (mk p) :=
  LinearMap.exact_iff.2 (ker_mk p)

/-- **Tensoring the transpose.** For a map `p : P₁ → P₀` of finitely generated projective left
`A`-modules and a left `A`-module `M`, the tensor product of the Auslander--Reiten transpose of `p`
with `M` is the cokernel of restriction `Hom_A(P₀, M) → Hom_A(P₁, M)` along `p`. The class of
`[φ] ⊗ m` goes to the class of `x ↦ φ(x) • m` (`TauCeti.AuslanderReitenTranspose.tensorEquiv_tmul`).
When `0 → P₁ → P₀ → X → 0` is exact, the cokernel is `Ext¹_A(X, M)`. -/
noncomputable def tensorEquiv [Module.Finite A P₀] [Module.Projective A P₀]
    [Module.Finite A P₁] [Module.Projective A P₁] :
    BalancedTensorProduct k A (AuslanderReitenTranspose p) M ≃ₗ[k]
      (P₁ →ₗ[A] M) ⧸ LinearMap.range (p.lcomp k M) :=
  ((rTensor_exact k M (exact_lcomp_mk p) (mk_surjective p)).linearEquivOfSurjective
      (rTensor_surjective k M (mk_surjective p))).symm.trans
    (Submodule.Quotient.equiv _ _ (balancedDualTensorHomEquiv k A P₁ M)
      (LinearMap.map_range_eq_range_of_comp_eq _ (balancedDualTensorHomEquiv k A P₀ M).surjective
        (BalancedTensorProduct.hom_ext fun φ m ↦ by ext x; simp)))

/-- The class of `[φ] ⊗ m` is sent to the class of `x ↦ φ(x) • m`. -/
@[simp]
theorem tensorEquiv_tmul [Module.Finite A P₀] [Module.Projective A P₀]
    [Module.Finite A P₁] [Module.Projective A P₁] (φ : Module.Dual A P₁) (m : M) :
    tensorEquiv k p M (tmul k A (mk p φ) m) = Submodule.Quotient.mk (φ.smulRight m) := by
  have h : balancedDualTensorHom k A P₁ M (tmul k A φ m) = φ.smulRight m := by
    ext x
    simp
  rw [← rTensor_tmul (k := k) (mk p) φ m]
  simp [tensorEquiv, Function.Exact.linearEquivOfSurjective_symm_apply, h, -rTensor_tmul]

end AuslanderReitenTranspose

end TauCeti
