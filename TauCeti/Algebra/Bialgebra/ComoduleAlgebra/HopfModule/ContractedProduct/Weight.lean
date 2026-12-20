/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorProduct

/-!
# The weight decomposition of a contracted product

Let `G` be a group and `R` a commutative semiring. When `G` is abelian and `R` is a commutative
ring, the group algebra `R[G]` is the coordinate ring of the diagonalizable group with character
group `G`. The algebraic formula below holds for any group `G`.

A comodule algebra `A` and a comodule `V` over `R[G]` are the direct
sums of their weight spaces. This file computes the contracted product `(A ⊗ V)^{co R[G]}` from the
weight spaces: it is the direct sum of the modules `A_g ⊗ V_{g⁻¹}`, because only opposite weights
give coinvariants.

For a comodule `V` of one weight `g`, only the
weight space `A_{g⁻¹}` of the algebra occurs.

## Main definitions and results

* `TauCeti.ComoduleAlgebra.restrictScalars_contractedProduct`: the contracted product is the space
  of weight `1` of `A ⊗ V`.
* `TauCeti.ComoduleAlgebra.weightContractedProductEquiv`: the isomorphism
  `⨁ g, A_g ⊗ V_{g⁻¹} ≃ (A ⊗ V)^{co R[G]}`.
* `TauCeti.ComoduleAlgebra.contractedProduct_of_weightSpace_eq_top`: the contracted product with a
  comodule of one weight `g` consists of the sums of tensors `a ⊗ v` with `a` of weight `g⁻¹`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §§2.11 and 5.8.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.ComoduleAlgebra

open Comodule (weightSpace weightProj)

attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

variable {R G A : Type*} (B V : Type*) [CommSemiring R] [Group G] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R G) A] [CommSemiring B] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]
  (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R (MonoidAlgebra R G) A)

/-- The contracted product over `R[G]` is the space of weight `1` of `A ⊗ V`. -/
theorem restrictScalars_contractedProduct :
    (contractedProduct B V hB).restrictScalars R = weightSpace R G (A ⊗[R] V) 1 := by
  ext x
  rw [Submodule.restrictScalars_mem, mem_contractedProduct, Comodule.mem_weightSpace,
    Comodule.tensor_coact, MonoidAlgebra.one_def]

/-- The contracted product over `R[G]` is the sum over `g` of the tensors `a ⊗ v` with `a` of
weight `g` and `v` of weight `g⁻¹`. -/
theorem restrictScalars_contractedProduct_eq_iSup :
    (contractedProduct B V hB).restrictScalars R =
      ⨆ g : G, Submodule.map₂ (TensorProduct.mk R A V)
        (weightSpace R G A g) (weightSpace R G V g⁻¹) := by
  simp only [restrictScalars_contractedProduct, Comodule.weightSpace_tensor_eq_iSup, mul_one]

variable {V} in
/-- The tensor of two vectors of opposite weights lies in the contracted product. -/
theorem tmul_mem_contractedProduct {g : G} {a : A} (ha : a ∈ weightSpace R G A g) {v : V}
    (hv : v ∈ weightSpace R G V g⁻¹) : a ⊗ₜ[R] v ∈ contractedProduct B V hB := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_contractedProduct, ← mul_inv_cancel g]
  exact Comodule.tmul_mem_weightSpace_tensor ha hv

/-- If every vector of `V` has weight `g`, then the contracted product consists of the sums of
tensors `a ⊗ v` with `a` of weight `g⁻¹`. -/
theorem contractedProduct_of_weightSpace_eq_top {g : G} (hV : weightSpace R G V g = ⊤) :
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

/-- The inclusion of `A_g ⊗ V_{g⁻¹}` into the contracted product. -/
private noncomputable def weightInclusion (g : G) :
    weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹ →ₗ[R] contractedProduct B V hB where
  toFun x := ⟨TensorProduct.map (weightSpace R G A g).subtype (weightSpace R G V g⁻¹).subtype x, by
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a v => exact tmul_mem_contractedProduct B hB a.property v.property⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' r x := Subtype.ext (map_smul _ r x)

/-- The projection of `A ⊗ V` to `A_g ⊗ V_{g⁻¹}`. -/
private noncomputable def weightProjection (g : G) :
    A ⊗[R] V →ₗ[R] weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹ :=
  TensorProduct.map ((weightProj R G A g).codRestrict _ (Comodule.weightProj_mem_weightSpace g))
    ((weightProj R G V g⁻¹).codRestrict _ (Comodule.weightProj_mem_weightSpace g⁻¹))

private theorem weightProjection_weightInclusion_self (g : G)
    (x : weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹) :
    weightProjection V g (weightInclusion B V hB g x : A ⊗[R] V) = x := by
  induction x with
  | add x y hx hy => rw [map_add, Submodule.coe_add, map_add, hx, hy]
  | tmul a v =>
    exact congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext (Comodule.weightProj_of_mem a.property))
      (Subtype.ext (Comodule.weightProj_of_mem v.property))

private theorem weightProjection_weightInclusion_of_ne {g h : G} (hgh : g ≠ h)
    (x : weightSpace R G A h ⊗[R] weightSpace R G V h⁻¹) :
    weightProjection V g (weightInclusion B V hB h x : A ⊗[R] V) = 0 := by
  induction x with
  | add x y hx hy => rw [map_add, Submodule.coe_add, map_add, hx, hy, add_zero]
  | tmul a v =>
    exact (congrArg (· ⊗ₜ[R] _) (Subtype.ext
      (Comodule.weightProj_of_mem_of_ne hgh a.property))).trans (TensorProduct.zero_tmul _ _)

variable [DecidableEq G]

private theorem bijective_toModule_weightInclusion :
    Function.Bijective (DirectSum.toModule R G _ (weightInclusion B V hB)) := by
  have key (g : G) (x : ⨁ g, weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹) :
      weightProjection V g (DirectSum.toModule R G _ (weightInclusion B V hB) x : A ⊗[R] V) =
        x g := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, Submodule.coe_add, map_add, hx, hy, DirectSum.add_apply]
    | of h x =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      obtain rfl | hgh := eq_or_ne g h
      · rw [weightProjection_weightInclusion_self, DirectSum.lof_apply]
      · rw [weightProjection_weightInclusion_of_ne B V hB hgh, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ hgh]
  refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact (key g x).symm.trans ((congrArg (fun z ↦ weightProjection V g z.val) hxy).trans (key g y))
  · have hx' := hx
    rw [← Submodule.restrictScalars_mem R, restrictScalars_contractedProduct_eq_iSup] at hx'
    suffices h : x ∈ LinearMap.range (((contractedProduct B V hB).restrictScalars R).subtype ∘ₗ
        DirectSum.toModule R G _ (weightInclusion B V hB)) from
      h.imp fun _ ↦ Subtype.ext
    refine (iSup_le fun g ↦ Submodule.map₂_le.mpr fun a ha v hv ↦ ?_ : _ ≤ _) hx'
    exact ⟨DirectSum.lof R G _ g (⟨a, ha⟩ ⊗ₜ ⟨v, hv⟩),
      congrArg Subtype.val (DirectSum.toModule_lof R g _)⟩

/-- **The weight decomposition of a contracted product.** The contracted product of a comodule
algebra `A` and a comodule `V` over `R[G]` is the direct sum of the modules `A_g ⊗ V_{g⁻¹}`. -/
noncomputable def weightContractedProductEquiv :
    (⨁ g : G, weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹) ≃ₗ[R] contractedProduct B V hB :=
  LinearEquiv.ofBijective _ (bijective_toModule_weightInclusion B V hB)

/-- `TauCeti.ComoduleAlgebra.weightContractedProductEquiv` is the inclusion into `A ⊗ V` on each
summand. -/
@[simp]
theorem coe_weightContractedProductEquiv_lof_tmul (g : G) (a : weightSpace R G A g)
    (v : weightSpace R G V g⁻¹) :
    (weightContractedProductEquiv B V hB
      (DirectSum.lof R G (fun g ↦ weightSpace R G A g ⊗[R] weightSpace R G V g⁻¹) g (a ⊗ₜ v)) :
        A ⊗[R] V) = (a : A) ⊗ₜ (v : V) :=
  congrArg Subtype.val (DirectSum.toModule_lof R g _)

end TauCeti.ComoduleAlgebra
