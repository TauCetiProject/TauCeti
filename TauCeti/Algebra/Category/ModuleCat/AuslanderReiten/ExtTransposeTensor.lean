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
public import TauCeti.Algebra.Module.AuslanderReiten.TensorCokernel
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Defect.Basic

/-!
# `Ext¹` as a tensor product with the transpose

Let `0 → P₁ → P₀ → X → 0` be a short exact sequence of left modules over a `k`-algebra `A`, with
`P₀` and `P₁` finitely generated projective, and let `Tr X` be the Auslander--Reiten transpose of
`P₁ → P₀`, a right `A`-module. For every left `A`-module `M`,

`Ext¹_A(X, M) ≃ Tr X ⊗_A M`

(`TauCeti.transposeTensorEquivExt`), sending `[φ] ⊗ m` to the pushout of the sequence along
`x ↦ φ(x) • m`, naturally in `M` (`TauCeti.transposeTensorEquivExt_lTensor`). Taking `M = A` gives a
`k`-linear identification of `Tr X ⊗_A A` with `Ext¹_A(X, A)`. Both sides are computed by the
cokernel of restriction `Hom_A(P₀, M) → Hom_A(P₁, M)`: the left by `TauCeti.homCokernelEquivExt`,
the right by `LinearMap.auslanderReitenTransposeTensorEquivCokernel`. With the right action of `A`
on `Ext¹_A(X, A)` through right multiplication on `A`, the comparison gives the resolution-free
form `Ext¹_A(X, M) ≃ Ext¹_A(X, A) ⊗_A M` (`TauCeti.regularExtTensorEquivExt`, in
`TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.RegularExtTensor`).

Over a hereditary Artin algebra every finitely generated module has such a resolution
(`TauCeti.FiniteProjectivePresentation.exists_injective_p_of_hasProjectiveDimensionLE_one`). For
the dual `X = D A` of the regular module this gives, for each finitely generated module `M`, an
equivalence `τ⁻ M ≃ Tr (D A) ⊗_A M` with the inverse Auslander--Reiten translate of `M`.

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

/-- **`Ext¹` is a tensor product with the transpose.** For a short exact sequence
`0 → P₁ → P₀ → X → 0` of left `A`-modules with `P₀` and `P₁` finitely generated projective, and a
left `A`-module `M`, the tensor product of the Auslander--Reiten transpose of `P₁ → P₀` with `M`
is `Ext¹_A(X, M)`. The class of `[φ] ⊗ m` goes to the pushout of the sequence along
`x ↦ φ(x) • m` (`TauCeti.transposeTensorEquivExt_tmul`). -/
noncomputable def transposeTensorEquivExt (M : ModuleCat.{v} A) :
    BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M ≃ₗ[k] Ext S.X₃ M 1 :=
  (LinearMap.auslanderReitenTransposeTensorEquivCokernel S.f.hom).trans
    ((ModuleCat.covariantDefectEquivHomQuotient k (LinearEquiv.refl A M) S.f).trans
      (homCokernelEquivExt k hS M))

/-- The class of `[φ] ⊗ m` is the pushout of the sequence along `x ↦ φ(x) • m`. -/
@[simp]
theorem transposeTensorEquivExt_tmul (M : ModuleCat.{v} A) (φ : Module.Dual A S.X₁) (m : M) :
    transposeTensorEquivExt k hS M
        (BalancedTensorProduct.tmul k A (AuslanderReitenTranspose.mk S.f.hom φ) m) =
      hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (φ.smulRight m))) (add_zero 1) := by
  have h : balancedDualTensorHom k A S.X₁ M (BalancedTensorProduct.tmul k A φ m) =
      φ.smulRight m := by
    ext x
    simp
  simp [transposeTensorEquivExt, h]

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
      simp [hg]
  | ha x y hx hy => simp only [map_add, hx, hy, Ext.add_comp]

end TauCeti
