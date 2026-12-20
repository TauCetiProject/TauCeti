/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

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

namespace TauCeti.Comodule

attribute [local instance] Comodule.tensor

variable (R G U V : Type*) [CommSemiring R] [Group G]
  [AddCommMonoid U] [Module R U] [Comodule R (MonoidAlgebra R G) U]
  [AddCommMonoid V] [Module R V] [Comodule R (MonoidAlgebra R G) V]

private noncomputable def weightTensorInclusion (k g : G) :
    weightSpace R G U g ⊗[R] weightSpace R G V (g⁻¹ * k) →ₗ[R]
      weightSpace R G (U ⊗[R] V) k :=
  (TensorProduct.mapIncl _ _).codRestrict _ (by
    intro x
    have hx : TensorProduct.mapIncl (weightSpace R G U g)
        (weightSpace R G V (g⁻¹ * k)) x ∈
          LinearMap.range (TensorProduct.mapIncl (weightSpace R G U g)
            (weightSpace R G V (g⁻¹ * k))) := ⟨x, rfl⟩
    rw [TensorProduct.range_mapIncl] at hx
    refine (Submodule.map₂_le.mpr ?_) hx
    intro a ha b hb
    change a ⊗ₜ[R] b ∈ weightSpace R G (U ⊗[R] V) k
    simpa only [mul_inv_cancel_left] using (tmul_mem_weightSpace_tensor ha hb))

private theorem weightTensorInclusion_tmul (k g : G)
    (a : weightSpace R G U g) (b : weightSpace R G V (g⁻¹ * k)) :
    ((weightTensorInclusion R G U V k g (a ⊗ₜ[R] b) : weightSpace R G (U ⊗[R] V) k) :
      U ⊗[R] V) = (a : U) ⊗ₜ[R] (b : V) := by
  change TensorProduct.mapIncl _ _ (a ⊗ₜ[R] b) = _
  simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply]

private noncomputable def weightTensorProjection (k g : G) :
    U ⊗[R] V →ₗ[R] weightSpace R G U g ⊗[R] weightSpace R G V (g⁻¹ * k) :=
  TensorProduct.map ((weightProj R G U g).codRestrict _ (weightProj_mem_weightSpace g))
    ((weightProj R G V (g⁻¹ * k)).codRestrict _ (weightProj_mem_weightSpace _))

private theorem weightTensorProjection_tmul (k g : G) (a : U) (b : V) :
    weightTensorProjection R G U V k g (a ⊗ₜ[R] b) =
      (⟨weightProj R G U g a, weightProj_mem_weightSpace (R := R) (G := G) (V := U) g a⟩ :
        weightSpace R G U g) ⊗ₜ[R]
      (⟨weightProj R G V (g⁻¹ * k) b, weightProj_mem_weightSpace (R := R) (G := G) (V := V) _ b⟩ :
        weightSpace R G V (g⁻¹ * k)) := by
  exact TensorProduct.map_tmul _ _ _ _

private theorem weightTensorProjection_inclusion (k g : G)
    (x : weightSpace R G U g ⊗[R] weightSpace R G V (g⁻¹ * k)) :
    weightTensorProjection R G U V k g (weightTensorInclusion R G U V k g x) = x := by
  induction x with
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy
  | tmul a b =>
    rw [weightTensorInclusion_tmul, weightTensorProjection_tmul]
    exact congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext (weightProj_of_mem a.property))
      (Subtype.ext (weightProj_of_mem b.property))

private theorem weightTensorProjection_inclusion_ne (k : G) {g h : G} (hne : g ≠ h)
    (x : weightSpace R G U h ⊗[R] weightSpace R G V (h⁻¹ * k)) :
    weightTensorProjection R G U V k g (weightTensorInclusion R G U V k h x) = 0 := by
  induction x with
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, add_zero]
  | tmul a b =>
    rw [weightTensorInclusion_tmul, weightTensorProjection_tmul]
    have ha : (⟨weightProj R G U g a, weightProj_mem_weightSpace (R := R) (G := G) (V := U) g a⟩ :
        weightSpace R G U g) = 0 := Subtype.ext (weightProj_of_mem_of_ne hne a.property)
    rw [ha, TensorProduct.zero_tmul]

variable [DecidableEq G]

private theorem weightTensorProjection_toModule (k g : G)
    (x : ⨁ h, weightSpace R G U h ⊗[R] weightSpace R G V (h⁻¹ * k)) :
      weightTensorProjection R G U V k g
        (DirectSum.toModule R G _ (weightTensorInclusion R G U V k) x) = x g := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, Submodule.coe_add, map_add, hx, hy, DirectSum.add_apply]
  | of h x =>
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    obtain rfl | hgh := eq_or_ne g h
    · rw [weightTensorProjection_inclusion, DirectSum.lof_apply]
    · rw [weightTensorProjection_inclusion_ne _ _ _ _ _ hgh, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ hgh]

private theorem bijective_toModule_weightTensorInclusion (k : G) :
    Function.Bijective (DirectSum.toModule R G _ (weightTensorInclusion R G U V k)) := by
  have key := weightTensorProjection_toModule R G U V k
  refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact (key g x).symm.trans ((congrArg (fun z ↦ weightTensorProjection R G U V k g z.val)
      hxy).trans (key g y))
  · have hx' : x ∈ ⨆ g : G, Submodule.map₂ (TensorProduct.mk R U V)
        (weightSpace R G U g) (weightSpace R G V (g⁻¹ * k)) := by
      rw [← weightSpace_tensor_eq_iSup R G U V k]
      exact hx
    suffices h : x ∈ LinearMap.range ((weightSpace R G (U ⊗[R] V) k).subtype ∘ₗ
        DirectSum.toModule R G _ (weightTensorInclusion R G U V k)) from
      h.imp fun _ ↦ Subtype.ext
    refine (iSup_le fun g ↦ Submodule.map₂_le.mpr fun a ha b hb ↦ ?_ : _ ≤ _) hx'
    exact ⟨DirectSum.lof R G _ g (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩),
      (congrArg Subtype.val (DirectSum.toModule_lof R g _)).trans
        (weightTensorInclusion_tmul R G U V k g ⟨a, ha⟩ ⟨b, hb⟩)⟩

/-- The weight-`k` space of a tensor product is the direct sum of the tensor products
with weights `g` and `g⁻¹ * k`. -/
noncomputable def weightTensorEquiv (k : G) :
    (⨁ g, weightSpace R G U g ⊗[R] weightSpace R G V (g⁻¹ * k)) ≃ₗ[R]
      weightSpace R G (U ⊗[R] V) k :=
  LinearEquiv.ofBijective _ (bijective_toModule_weightTensorInclusion R G U V k)

@[simp]
theorem coe_weightTensorEquiv_lof_tmul (k g : G)
    (a : weightSpace R G U g) (b : weightSpace R G V (g⁻¹ * k)) :
    ((weightTensorEquiv R G U V k
      (DirectSum.lof R G _ g (a ⊗ₜ[R] b)) : weightSpace R G (U ⊗[R] V) k) :
        U ⊗[R] V) = (a : U) ⊗ₜ[R] (b : V) := by
  rw [weightTensorEquiv, LinearEquiv.ofBijective_apply, DirectSum.toModule_lof]
  exact weightTensorInclusion_tmul R G U V k g a b

@[simp]
theorem weightTensorEquiv_symm_apply (k g : G) (x : weightSpace R G (U ⊗[R] V) k) :
    (weightTensorEquiv R G U V k).symm x g =
      TensorProduct.map ((weightProj R G U g).codRestrict _ (weightProj_mem_weightSpace g))
        ((weightProj R G V (g⁻¹ * k)).codRestrict _ (weightProj_mem_weightSpace _)) x.val := by
  change _ = weightTensorProjection R G U V k g x.val
  have key := weightTensorProjection_toModule R G U V k g
  have key' (y : ⨁ h, weightSpace R G U h ⊗[R] weightSpace R G V (h⁻¹ * k)) :
      weightTensorProjection R G U V k g (weightTensorEquiv R G U V k y).val = y g := by
    simpa only [weightTensorEquiv, LinearEquiv.ofBijective_apply] using key y
  simpa only [LinearEquiv.apply_symm_apply] using (key' ((weightTensorEquiv R G U V k).symm x)).symm

end TauCeti.Comodule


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
theorem restrictScalars_contractedProduct :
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
  simp only [restrictScalars_contractedProduct, Comodule.weightSpace_tensor_eq_iSup, mul_one]

variable {V} in
/-- The tensor of two vectors of opposite weights lies in the contracted product. -/
theorem tmul_mem_contractedProduct {g : G} {a : A} (ha : a ∈ weightSpace R G A g) {v : V}
    (hv : v ∈ weightSpace R G V g⁻¹) : a ⊗ₜ[R] v ∈ contractedProduct B V hB := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_contractedProduct]
  simpa only [mul_inv_cancel] using Comodule.tmul_mem_weightSpace_tensor ha hv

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


variable [DecidableEq G]

section

variable (w : G → G)

private noncomputable def weightEquivAux (hw : w = fun g ↦ g⁻¹ * 1) :
    (⨁ g : G, weightSpace R G A g ⊗[R] weightSpace R G V (w g)) ≃ₗ[R] contractedProduct B V hB := by
  subst w
  exact (Comodule.weightTensorEquiv R G A V 1).trans
    (LinearEquiv.ofEq _ _ (restrictScalars_contractedProduct B V hB).symm)

variable (hw : w = fun g ↦ g⁻¹ * 1)

private theorem coe_weightEquivAux_lof_tmul (g : G) (a : weightSpace R G A g)
    (v : weightSpace R G V (w g)) :
    (weightEquivAux B V hB w hw
      (DirectSum.lof R G (fun g ↦ weightSpace R G A g ⊗[R] weightSpace R G V (w g)) g (a ⊗ₜ v)) :
        A ⊗[R] V) = (a : A) ⊗ₜ (v : V) := by
  subst w
  exact Comodule.coe_weightTensorEquiv_lof_tmul R G A V 1 g a v

private theorem weightEquivAux_symm_apply (x : contractedProduct B V hB) (g : G) :
    (weightEquivAux B V hB w hw).symm x g =
      TensorProduct.map ((weightProj R G A g).codRestrict _ (Comodule.weightProj_mem_weightSpace g))
        ((weightProj R G V (w g)).codRestrict _ (Comodule.weightProj_mem_weightSpace _)) x.val := by
  subst w
  exact Comodule.weightTensorEquiv_symm_apply R G A V 1 g
    ⟨x.val, (restrictScalars_contractedProduct B V hB).le x.property⟩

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
