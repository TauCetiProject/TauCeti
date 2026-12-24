/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Etale
public import TauCeti.Algebra.AlgebraicGroup.Distribution.Product
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion

/-!
# Triangular factorization of distributions on a dynamic big cell

For a cocharacter of a smooth affine group over a field, multiplication from the opposite
unipotent group, the centralizer and the unipotent group identifies the jets at the identity.
Push-forward of exterior products of distributions multiplies their images in the distribution
algebra of the group, in that order. The resulting triangular factorization is a linear
isomorphism. It gives coordinates for distributions even when the group is disconnected.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.12,
  for the classical triangular factorization of distributions for split reductive groups.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015),
  Proposition 2.1.8(3), for the dynamic big-cell open immersion.
-/

public section

open AlgebraicGeometry TensorProduct WithConv
open TauCeti TauCeti.Bialgebra TauCeti.Cocharacter

universe u

namespace BialgHom

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

local notation "U₋" => H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
local notation "Z" => H ⧸ (HopfIdeal.toIdeal (leviDefiningHopfIdeal l))
local notation "U₊" => H ⧸ l.unipotentDefiningHopfIdeal.toIdeal

/-- The identity jets of the group and of its dynamic big cell agree in every order. -/
noncomputable def tripleBigCellJetEquiv (n : ℕ) :
    (H ⧸ (Bialgebra.AugmentationIdeal k H ^ (n + 1))) ≃ₐ[k]
      (l.TripleBigCellRing ⧸ (Bialgebra.AugmentationIdeal k l.TripleBigCellRing ^ (n + 1))) :=
  l.tripleBigCellCoordinateMap.augmentationJetEquiv l.counitAlgHom_comp_tripleBigCellCoordinateMap
    (@Algebra.Etale.formallyEtale H l.TripleBigCellRing _
      Algebra.TensorProduct.instCommRing _ l.etale_tripleBigCellCoordinateMap.toAlgebra) n

@[simp]
theorem tripleBigCellJetEquiv_mk (n : ℕ) (a : H) :
    l.tripleBigCellJetEquiv n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (l.tripleBigCellCoordinateMap a) :=
  AlgHom.augmentationJetEquiv_mk ..

/-- Push-forward from the big cell identifies the distributions of order at most `n`. -/
noncomputable def tripleBigCellDistributionsEquiv (n : ℕ) :
    distributions k l.TripleBigCellRing n ≃ₗ[k] distributions k H n :=
  l.tripleBigCellCoordinateMap.distributionsEquiv l.counitAlgHom_comp_tripleBigCellCoordinateMap
    (@Algebra.Etale.formallyEtale H l.TripleBigCellRing _
      Algebra.TensorProduct.instCommRing _ l.etale_tripleBigCellCoordinateMap.toAlgebra) n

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
      ≃ₗ[k] distributionAlgebra k H := by
  let : IsNoetherianRing U₋ := Algebra.FiniteType.isNoetherianRing k U₋
  let : IsNoetherianRing Z := Algebra.FiniteType.isNoetherianRing k Z
  let : ∀ n, Module.Finite k (U₋ ⧸ (AugmentationIdeal k U₋ ^ (n + 1))) :=
    fun n ↦ moduleFinite_quotient_augmentationIdeal_pow (IsNoetherian.noetherian _) (n + 1)
  let : ∀ n, Module.Finite k (Z ⧸ (AugmentationIdeal k Z ^ (n + 1))) :=
    fun n ↦ moduleFinite_quotient_augmentationIdeal_pow (IsNoetherian.noetherian _) (n + 1)
  let : Ring (distributionAlgebra k U₋) := inferInstance
  let : Ring (distributionAlgebra k Z) := inferInstance
  let : Ring (distributionAlgebra k U₊) := inferInstance
  let : Ring (distributionAlgebra k U₋ ⊗[k] distributionAlgebra k Z) := inferInstance
  let : Ring ((distributionAlgebra k U₋ ⊗[k] distributionAlgebra k Z) ⊗[k]
      distributionAlgebra k U₊) := inferInstance
  exact (distributionAlgebraTripleTensorEquiv k U₋ Z U₊).toLinearEquiv.trans
    (l.tripleBigCellCoordinateMap.distributionLinearEquiv
      l.counitAlgHom_comp_tripleBigCellCoordinateMap
      (@Algebra.Etale.formallyEtale H l.TripleBigCellRing _
        Algebra.TensorProduct.instCommRing _ l.etale_tripleBigCellCoordinateMap.toAlgebra))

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
    AlgEquiv.toLinearEquiv_apply, AlgHom.distributionLinearEquiv_apply,
    AlgHom.ofConv_distributionLinearMap_apply, coe_distributionAlgebraTripleTensorEquiv_tmul]
  have hpush {D : Type u} [CommRing D] [Bialgebra k D] (q : H →ₐc[k] D)
      (μ : distributionAlgebra k D) :
      (q.distributionAlgebraMap μ).val = toConv (μ.val.ofConv ∘ₗ q.toLinearMap) :=
    ofConv_injective (LinearMap.ext (q.ofConv_distributionAlgebraMap_apply μ))
  simpa only [Subalgebra.coe_mul, hpush] using
    l.mulTensor_tripleBigCellCoordinateMap μ₁.val μ₂.val μ₃.val a

end Field

end BialgHom
