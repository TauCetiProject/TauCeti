/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Etale
public import TauCeti.Algebra.AlgebraicGroup.Distribution.TripleProduct
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion

/-!
# Triangular factorization of distributions on a dynamic big cell

For a cocharacter of a smooth affine group over a field, multiplication from the opposite
unipotent group, the centralizer and the unipotent group identifies the jets at the identity.
Push-forward of exterior products of distributions multiplies their images in the distribution
algebra of the group, in that order. The resulting triangular factorization is a linear
isomorphism. It gives coordinates for distributions even when the group is disconnected.
-/

public section

open AlgebraicGeometry TensorProduct WithConv
open TauCeti TauCeti.Bialgebra TauCeti.Cocharacter

universe u

namespace BialgHom

section Ring

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

local notation "Q₁" => Bialgebra.Quotient.mkBialgHom
  l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
local notation "Q₂" => Bialgebra.Quotient.mkBialgHom (HopfIdeal.toIdeal (leviDefiningHopfIdeal l))
local notation "Q₃" => Bialgebra.Quotient.mkBialgHom l.unipotentDefiningHopfIdeal.toIdeal

private theorem mulTensor_tripleBigCellCoordinateMap (μ₁ : ConvolutionDual R
    (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
    (μ₂ : ConvolutionDual R (H ⧸ (leviDefiningHopfIdeal l).toIdeal))
    (μ₃ : ConvolutionDual R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) (a : H) :
    (mulTensor (mulTensor μ₁ μ₂) μ₃).ofConv (l.tripleBigCellCoordinateMap a) =
      ((toConv (μ₁.ofConv ∘ₗ (Q₁).toLinearMap) *
        toConv (μ₂.ofConv ∘ₗ (Q₂).toLinearMap)) *
        toConv (μ₃.ofConv ∘ₗ (Q₃).toLinearMap)).ofConv a := by
  rw [← AlgHom.toLinearMap_apply, tripleBigCellCoordinateMap_toLinearMap]
  simp only [LinearMap.comp_apply, LinearMap.convMul_def, ofConv_toConv]
  generalize Coalgebra.comul (R := R) a = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, ofConv_mulTensor,
      TensorProduct.dualDistrib_apply, LinearMap.comp_apply]
    congr 1
    generalize Coalgebra.comul (R := R) x = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl

/-- The identity of the product maps to the identity of the group under big-cell multiplication. -/
@[simp]
theorem counitAlgHom_comp_tripleBigCellCoordinateMap :
    (Bialgebra.counitAlgHom R l.TripleBigCellRing).comp l.tripleBigCellCoordinateMap =
      Bialgebra.counitAlgHom R H := by
  have h (C : Type u) [CommRing C] [Bialgebra R C] (q : H →ₐc[R] C) :
      toConv ((1 : ConvolutionDual R C).ofConv ∘ₗ q.toLinearMap) =
        (1 : ConvolutionDual R H) := by
    apply ofConv_injective
    simpa only [ofConv_toConv, LinearMap.ofConv_one_eq_counit] using q.counit_comp
  ext a
  have he := l.mulTensor_tripleBigCellCoordinateMap 1 1 1 a
  rw [h, h, h] at he
  simpa only [mulTensor_one_one, one_mul, LinearMap.ofConv_one_eq_counit,
    AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] using he

end Ring

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

local notation "U₋" => H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
local notation "Z" => H ⧸ (HopfIdeal.toIdeal (leviDefiningHopfIdeal l))
local notation "U₊" => H ⧸ l.unipotentDefiningHopfIdeal.toIdeal

private theorem formallyEtale_tripleBigCellCoordinateMap :
    @Algebra.FormallyEtale H l.TripleBigCellRing _ _
      l.tripleBigCellCoordinateMap.toRingHom.toAlgebra := by
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  have h : Etale (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) :=
    inferInstance
  have he : @RingHom.Etale H l.TripleBigCellRing _ _ l.tripleBigCellCoordinateMap.toRingHom := by
    simpa only [CommRingCat.hom_ofHom] using (HasRingHomProperty.Spec_iff (P := @Etale)).mp h
  exact @Algebra.Etale.formallyEtale H l.TripleBigCellRing _
    Algebra.TensorProduct.instCommRing _ he.toAlgebra

/-- The identity jets of the group and of its dynamic big cell agree in every order. -/
noncomputable def tripleBigCellJetEquiv (n : ℕ) :
    (H ⧸ (Bialgebra.AugmentationIdeal k H ^ (n + 1))) ≃ₐ[k]
      (l.TripleBigCellRing ⧸ (Bialgebra.AugmentationIdeal k l.TripleBigCellRing ^ (n + 1))) :=
  l.tripleBigCellCoordinateMap.augmentationJetEquiv l.counitAlgHom_comp_tripleBigCellCoordinateMap
    l.formallyEtale_tripleBigCellCoordinateMap n

@[simp]
theorem tripleBigCellJetEquiv_mk (n : ℕ) (a : H) :
    l.tripleBigCellJetEquiv n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (l.tripleBigCellCoordinateMap a) :=
  AlgHom.augmentationJetEquiv_mk ..

/-- Push-forward from the big cell identifies the distributions of order at most `n`. -/
noncomputable def tripleBigCellDistributionsEquiv (n : ℕ) :
    distributions k l.TripleBigCellRing n ≃ₗ[k] distributions k H n :=
  l.tripleBigCellCoordinateMap.distributionsEquiv l.counitAlgHom_comp_tripleBigCellCoordinateMap
    l.formallyEtale_tripleBigCellCoordinateMap n

@[simp]
theorem ofConv_tripleBigCellDistributionsEquiv_apply (n : ℕ)
    (μ : distributions k l.TripleBigCellRing n) (a : H) :
    (l.tripleBigCellDistributionsEquiv n μ).val.ofConv a =
      μ.val.ofConv (l.tripleBigCellCoordinateMap a) :=
  AlgHom.ofConv_distributionsEquiv_apply ..

/-- The triangular factorization maps exterior products on the three factors of the dynamic big
cell to distributions on the group. -/
noncomputable def tripleBigCellDistributionEquiv :
    ((distributionAlgebra k U₋ ⊗[k] distributionAlgebra k Z) ⊗[k] distributionAlgebra k U₊)
      ≃ₗ[k] distributionAlgebra k H :=
  (distributionAlgebraTripleTensorEquiv k U₋ Z U₊).trans
    (l.tripleBigCellCoordinateMap.distributionLinearEquiv
      l.counitAlgHom_comp_tripleBigCellCoordinateMap l.formallyEtale_tripleBigCellCoordinateMap)

/-- On a pure tensor, triangular factorization multiplies the push-forwards along the three
subgroup inclusions in the order opposite unipotent, centralizer, unipotent. -/
@[simp]
theorem tripleBigCellDistributionEquiv_tmul (μ₁ : distributionAlgebra k U₋)
    (μ₂ : distributionAlgebra k Z) (μ₃ : distributionAlgebra k U₊) :
    l.tripleBigCellDistributionEquiv ((μ₁ ⊗ₜ[k] μ₂) ⊗ₜ[k] μ₃) =
      (Bialgebra.Quotient.mkBialgHom
        l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal).distributionAlgebraMap μ₁ *
      (Bialgebra.Quotient.mkBialgHom
        (leviDefiningHopfIdeal l).toIdeal).distributionAlgebraMap μ₂ *
      (Bialgebra.Quotient.mkBialgHom
        l.unipotentDefiningHopfIdeal.toIdeal).distributionAlgebraMap μ₃ := by
  apply Subtype.ext
  apply ofConv_injective
  ext a
  simp only [tripleBigCellDistributionEquiv, LinearEquiv.trans_apply,
    AlgHom.ofConv_distributionLinearEquiv_apply, coe_distributionAlgebraTripleTensorEquiv_tmul]
  have hpush {D : Type u} [CommRing D] [Bialgebra k D] (q : H →ₐc[k] D)
      (μ : distributionAlgebra k D) :
      (q.distributionAlgebraMap μ).val = toConv (μ.val.ofConv ∘ₗ q.toLinearMap) :=
    ofConv_injective (LinearMap.ext (q.ofConv_distributionAlgebraMap_apply μ))
  simpa only [Subalgebra.coe_mul, hpush] using
    l.mulTensor_tripleBigCellCoordinateMap μ₁.val μ₂.val μ₃.val a

end Field

end BialgHom
