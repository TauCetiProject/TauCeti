/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorProduct

/-!
# The weight decomposition of a contracted product

Let `G` be a group and `R` a commutative semiring. When `G` is abelian and `R` is a commutative
ring, the group algebra `R[G]` is the coordinate ring of the diagonalizable group `D(G)`.
The algebraic formula below holds for any group `G`.

A comodule algebra `A` and a comodule `V` over `R[G]` are the direct
sums of their weight spaces. This file computes the contracted product `(A ⊗ V)^{co R[G]}` from the
weight spaces: it is the direct sum of the modules `A_g ⊗ V_{g⁻¹}`, because only opposite weights
give coinvariants.

For a comodule `V` of one weight `g`, only the
weight space `A_{g⁻¹}` of the algebra occurs.

## Main definitions and results

* `TauCeti.ComoduleAlgebra.restrictScalars_contractedProduct_eq_weightSpace_one`:
  the contracted product is the space of weight `1` of `A ⊗ V`.
* `TauCeti.ComoduleAlgebra.weightContractedProductEquiv`: the isomorphism
  `⨁ g, A_g ⊗ V_{g⁻¹} ≃ (A ⊗ V)^{co R[G]}`.
* `TauCeti.ComoduleAlgebra.restrictScalars_contractedProduct_eq_map₂_of_weightSpace_eq_top`:
  the contracted product with a comodule of one weight `g` consists of the sums of tensors
  `a ⊗ v` with `a` of weight `g⁻¹`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §§2.11 and 5.8.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.ComoduleAlgebra

open Comodule (weightSpace weightProj)

attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

section Monoid

variable {R G A : Type*} (B V : Type*) [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R G) A] [CommSemiring B] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
  (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R (MonoidAlgebra R G) A)

/-- The contracted product over `R[G]` is the space of weight `1` of `A ⊗ V`. -/
theorem restrictScalars_contractedProduct_eq_weightSpace_one :
    (contractedProduct B V hB).restrictScalars R = weightSpace R G (A ⊗[R] V) 1 := by
  ext x
  rw [Submodule.restrictScalars_mem, mem_contractedProduct, Comodule.mem_weightSpace,
    Comodule.tensor_coact, MonoidAlgebra.one_def]

end Monoid

section Group

variable {R G A : Type*} (B V : Type*) [CommSemiring R] [Group G] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R G) A] [CommSemiring B] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
  (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R (MonoidAlgebra R G) A)

/-- The contracted product over `R[G]` is the sum over `g` of the tensors `a ⊗ v` with `a` of
weight `g` and `v` of weight `g⁻¹`. -/
theorem restrictScalars_contractedProduct_eq_iSup :
    (contractedProduct B V hB).restrictScalars R =
      ⨆ g : G, Submodule.map₂ (TensorProduct.mk R A V)
        (weightSpace R G A g) (weightSpace R G V g⁻¹) := by
  simp only [restrictScalars_contractedProduct_eq_weightSpace_one,
    Comodule.weightSpace_tensor_eq_iSup, mul_one]

variable {V} in
/-- The tensor of two vectors of opposite weights lies in the contracted product. -/
theorem tmul_mem_contractedProduct {g : G} {a : A} (ha : a ∈ weightSpace R G A g) {v : V}
    (hv : v ∈ weightSpace R G V g⁻¹) : a ⊗ₜ[R] v ∈ contractedProduct B V hB := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_contractedProduct_eq_weightSpace_one]
  simpa only [mul_inv_cancel] using Comodule.tmul_mem_weightSpace_tensor ha hv

/-- If every vector of `V` has weight `g`, then the contracted product consists of the sums of
tensors `a ⊗ v` with `a` of weight `g⁻¹`. -/
theorem restrictScalars_contractedProduct_eq_map₂_of_weightSpace_eq_top {g : G}
    (hV : weightSpace R G V g = ⊤) :
    (contractedProduct B V hB).restrictScalars R =
      Submodule.map₂ (TensorProduct.mk R A V) (weightSpace R G A g⁻¹) ⊤ := by
  rw [restrictScalars_contractedProduct_eq_iSup]
  refine le_antisymm (iSup_le fun h ↦ ?_) (le_iSup_of_le g⁻¹ (by rw [inv_inv, hV]))
  by_cases hg : h = g⁻¹
  · exact hg ▸ Submodule.map₂_le_map₂_right le_top
  · refine Submodule.map₂_le.mpr fun a _ v hv ↦ ?_
    have hv0 : v = 0 := by
      rw [← Comodule.weightProj_of_mem (hV ▸ Submodule.mem_top : v ∈ weightSpace R G V g)]
      exact Comodule.weightProj_of_mem_of_ne (fun h' ↦ hg (by rw [h', inv_inv])) hv
    rw [hv0, map_zero]
    exact zero_mem _


variable [DecidableEq G]

section

variable (w : G → G)

private noncomputable def weightEquivAux (hw : w = fun g ↦ g⁻¹ * 1) :
    (⨁ g : G, weightSpace R G A g ⊗[R] weightSpace R G V (w g)) ≃ₗ[R]
      (contractedProduct B V hB).restrictScalars R := by
  subst w
  exact (Comodule.weightTensorEquiv R G A V 1).trans
    (LinearEquiv.ofEq _ _ (restrictScalars_contractedProduct_eq_weightSpace_one B V hB).symm)

variable (hw : w = fun g ↦ g⁻¹ * 1)

private theorem coe_weightEquivAux_lof_tmul (g : G) (a : weightSpace R G A g)
    (v : weightSpace R G V (w g)) :
    (weightEquivAux B V hB w hw
      (DirectSum.lof R G (fun g ↦ weightSpace R G A g ⊗[R] weightSpace R G V (w g)) g (a ⊗ₜ v)) :
        A ⊗[R] V) = (a : A) ⊗ₜ (v : V) := by
  subst w
  simpa only [weightEquivAux, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply] using
    (Comodule.coe_weightTensorEquiv_lof_tmul R G A V 1 g a v)

private theorem weightEquivAux_symm_apply
    (x : (contractedProduct B V hB).restrictScalars R) (g : G) :
    (weightEquivAux B V hB w hw).symm x g =
      TensorProduct.map ((weightProj R G A g).codRestrict _ (Comodule.weightProj_mem_weightSpace g))
        ((weightProj R G V (w g)).codRestrict _ (Comodule.weightProj_mem_weightSpace _)) x.val := by
  subst w
  simp only [weightEquivAux, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    Comodule.weightTensorEquiv_symm_apply, LinearEquiv.coe_ofEq_apply]

end

/-- **The weight decomposition of a contracted product.** The contracted product of a comodule
algebra `A` and a comodule `V` over `R[G]` is the direct sum of the modules `A_g ⊗ V_{g⁻¹}`. -/
noncomputable def weightContractedProductEquiv :
    (⨁ g : G, weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹) ≃ₗ[R] contractedProduct B V hB :=
  weightEquivAux B V hB Inv.inv (funext fun g ↦ (mul_one g⁻¹).symm)

/-- The equivalence includes each summand into the ambient tensor product. -/
@[simp]
theorem coe_weightContractedProductEquiv_lof_tmul (g : G) (a : weightSpace R G A g)
    (v : weightSpace R G V g⁻¹) :
    (weightContractedProductEquiv B V hB
      (DirectSum.lof R G (fun g ↦ weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹) g (a ⊗ₜ v)) :
        A ⊗[R] V) = (a : A) ⊗ₜ (v : V) := by
  exact coe_weightEquivAux_lof_tmul B V hB Inv.inv (funext fun g ↦ (mul_one g⁻¹).symm) g a v

/-- The inverse equivalence extracts the corresponding tensor of weight projections. -/
@[simp]
theorem weightContractedProductEquiv_symm_apply (x : contractedProduct B V hB) (g : G) :
    (weightContractedProductEquiv B V hB).symm x g =
      TensorProduct.map ((weightProj R G A g).codRestrict _ (Comodule.weightProj_mem_weightSpace g))
        ((weightProj R G V g⁻¹).codRestrict _ (Comodule.weightProj_mem_weightSpace _)) x.val := by
  exact weightEquivAux_symm_apply B V hB Inv.inv (funext fun g ↦ (mul_one g⁻¹).symm) x g

end Group

end TauCeti.ComoduleAlgebra
