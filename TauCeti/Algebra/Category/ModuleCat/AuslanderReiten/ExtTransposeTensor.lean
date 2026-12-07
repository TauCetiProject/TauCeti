/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.Module.AuslanderReiten.TransposeTensor
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# `Ext¹` as a tensor product with the transpose

Let `0 → P₁ → P₀ → X → 0` be a short exact sequence of left modules over a `k`-algebra `A`, with
`P₀` and `P₁` finitely generated projective, and let `Tr X` be the Auslander--Reiten transpose of
`P₁ → P₀`, a right `A`-module. For every left `A`-module `M`,

`Ext¹_A(X, M) ≃ Tr X ⊗_A M`

(`TauCeti.transposeTensorEquivExt`), sending `[φ] ⊗ m` to the pushout of the sequence along
`x ↦ φ(x) • m`, naturally in `M` (`TauCeti.transposeTensorEquivExt_lTensor`). Taking `M = A`
identifies `Tr X` with `Ext¹_A(X, A)`, so `Ext¹_A(X, -)` is computed by `Ext¹_A(X, A) ⊗_A -` on such
modules `X`. Both sides are computed by the cokernel of
restriction `Hom_A(P₀, M) → Hom_A(P₁, M)`: the left by `TauCeti.homCokernelEquivExt`, the right by
`TauCeti.AuslanderReitenTranspose.tensorEquiv`.

Over a hereditary algebra every finitely generated module has such a resolution. For the dual
`X = D A` of the regular module this gives the description `τ⁻ ≅ Ext¹_A(D A, A) ⊗_A -` of the
inverse Auslander--Reiten translate.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section IV.2.
* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian
open scoped ModuleCat.Algebra

universe u v w

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (k : Type w) [CommRing k] {A : Type u} [Ring A] [Algebra k A] [Small.{v} A]
  {S : ShortComplex (ModuleCat.{v} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]

/-- Morphisms out of the terms of `S` are linear maps: this carries the cokernel of restriction
along the underlying linear map of `S.f` to the Hom cokernel of `S.f`. -/
private noncomputable def linearHomCokernelEquiv (M : ModuleCat.{v} A) :
    ((S.X₁ →ₗ[A] M) ⧸ LinearMap.range (S.f.hom.lcomp k M)) ≃ₗ[k] HomCokernel k S.f M :=
  Submodule.Quotient.equiv _ _
    (ModuleCat.homLinearEquivOfLinearEquiv k (LinearEquiv.refl A M) S.X₁).symm
    (LinearMap.map_range_eq_range_of_comp_eq _
      (ModuleCat.homLinearEquivOfLinearEquiv k (LinearEquiv.refl A M) S.X₂).symm.surjective
      (ModuleCat.homLinearEquivOfLinearEquiv_symm_comp_lcomp k (LinearEquiv.refl A M) S.f).symm)

/-- **`Ext¹` is a tensor product with the transpose.** For a short exact sequence
`0 → P₁ → P₀ → X → 0` of left `A`-modules with `P₀` and `P₁` finitely generated projective, and a
left `A`-module `M`, the tensor product of the Auslander--Reiten transpose of `P₁ → P₀` with `M`
is `Ext¹_A(X, M)`. The class of `[φ] ⊗ m` goes to the pushout of the sequence along
`x ↦ φ(x) • m` (`TauCeti.transposeTensorEquivExt_tmul`). -/
noncomputable def transposeTensorEquivExt (M : ModuleCat.{v} A) :
    BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M ≃ₗ[k] Ext S.X₃ M 1 :=
  (AuslanderReitenTranspose.tensorEquiv k S.f.hom M).trans
    ((linearHomCokernelEquiv k M).trans (homCokernelEquivExt k hS M))

/-- The class of `[φ] ⊗ m` is the pushout of the sequence along `x ↦ φ(x) • m`. -/
@[simp]
theorem transposeTensorEquivExt_tmul (M : ModuleCat.{v} A) (φ : Module.Dual A S.X₁) (m : M) :
    transposeTensorEquivExt k hS M
        (BalancedTensorProduct.tmul k A (AuslanderReitenTranspose.mk S.f.hom φ) m) =
      hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (φ.smulRight m))) (add_zero 1) := by
  simp [transposeTensorEquivExt, linearHomCokernelEquiv]

/-- The comparison is natural in the module `M`: tensoring with a morphism `g : M ⟶ M'`
corresponds to pushing extensions forward along `g`. -/
theorem transposeTensorEquivExt_lTensor {M M' : ModuleCat.{v} A} (g : M ⟶ M')
    (z : BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M) :
    transposeTensorEquivExt k hS M'
        (BalancedTensorProduct.lTensor k (AuslanderReitenTranspose S.f.hom) g.hom z) =
      (transposeTensorEquivExt k hS M z).comp (Ext.mk₀ g) (add_zero 1) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x m =>
    induction x using AuslanderReitenTranspose.induction_on with
    | h φ =>
      have hg : ModuleCat.ofHom (φ.smulRight m) ≫ g = ModuleCat.ofHom (φ.smulRight (g m)) := by
        ext x
        simp
      rw [BalancedTensorProduct.lTensor_tmul, transposeTensorEquivExt_tmul,
        transposeTensorEquivExt_tmul, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hg]
  | ha x y hx hy => simp only [map_add, hx, hy, Ext.add_comp]

end TauCeti
