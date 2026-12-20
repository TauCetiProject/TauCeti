/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Weight spaces of a tensor product of comodules over a monoid algebra

For a monoid `G`, the diagonal coaction makes `V ⊗[R] W` a comodule over `R[G]` when `V` and `W`
are comodules over `R[G]`. This file computes the weight spaces of `V ⊗ W`: the `g`-weight space
is the sum of the spans of pure tensors of weights `h` and `k` with `h * k = g`. For a group `G`,
the sum runs over `h`, with `k = h⁻¹ * g`.

The weight spaces of a comodule over `R[G]` form a `G`-grading of it
(`TauCeti.Comodule.isInternal_weightSpace`). The formula says that this grading is compatible
with tensor products: the grading of `V ⊗ W` is the convolution of the gradings of `V` and `W`.

## Main results

* `TauCeti.Comodule.weightSpace_tensor_eq_iSup_mul`: the `g`-weight space of `V ⊗ W` is the sum
  of the spans of pure tensors of weights `h` and `k` with `h * k = g`.
* `TauCeti.Comodule.weightSpace_tensor_eq_iSup`: for a group `G`, the `g`-weight space of `V ⊗ W`
  is the sum over `h` of the spans of pure tensors of weights `h` and `h⁻¹ * g`.

* `TauCeti.Comodule.weightTensorEquiv`: the weight-`k` space is the direct sum of the tensor
  products of the weight spaces at `g` and `g⁻¹ * k`. The inverse tensors the weight projections.

## Implementation notes

The weight decompositions of `V` and `W`, reindexed by `Additive G`, are internal gradings
(`TauCeti.InternalGrading`). Their tensor product `TauCeti.InternalGrading.tensorProduct` groups
the pure tensors of weights `h` and `k` by `h * k`. Each of its pieces lies in the weight space of
the same weight (`TauCeti.Comodule.tmul_mem_weightSpace_tensor`), so it is the weight
decomposition of `V ⊗ W`. `TauCeti.InternalGrading.tensorProduct_piece_le_of_add_eq` then bounds
each piece by the displayed sum. The proof uses decidable equality on `G`, which it obtains
classically.

These results are kept out of `TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic`, so that the
imports of their proofs do not enter the dependency closure of that file.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

variable (R : Type*) (G : Type*) (V : Type*)
variable [CommSemiring R] [AddCommMonoid V] [Module R V]

attribute [local instance] Comodule.tensor

section Monoid

variable [Monoid G] [Comodule R (MonoidAlgebra R G) V]
variable (W : Type*) [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

/-- The `g`-weight space of a tensor product is the sum of the submodules spanned by
pure tensors of weights `h` and `k` with `h * k = g`. -/
theorem weightSpace_tensor_eq_iSup_mul (g : G) :
    weightSpace R G (V ⊗[R] W) g =
      ⨆ (h : G) (k : G) (_ : h * k = g),
        Submodule.map₂ (TensorProduct.mk R V W)
          (weightSpace R G V h) (weightSpace R G W k) := by
  classical
  -- The weight gradings, indexed by `Additive G`: degrees add where weights multiply. By
  -- definition, `A.piece p` is `weightSpace R G V p.toMul`.
  let A : InternalGrading R V (Additive G) :=
    ⟨weightSpace R G V ∘ Additive.toMul, (isInternal_weightSpace R G V).comp_equiv _⟩
  let B : InternalGrading R W (Additive G) :=
    ⟨weightSpace R G W ∘ Additive.toMul, (isInternal_weightSpace R G W).comp_equiv _⟩
  let := (A.tensorProduct B).isInternal.chooseDecomposition
  let := (isInternal_weightSpace R G (V ⊗[R] W)).chooseDecomposition
  -- Each piece of the total grading lies in the weight space of the same weight, so the two
  -- decompositions agree.
  have heq := DirectSum.Decomposition.eq_of_subset_shift (A.tensorProduct B).piece
    (weightSpace R G (V ⊗[R] W)) Additive.toMul.injective
    (fun _ _ hx ↦ InternalGrading.tensorProduct_piece_le_of_add_eq A B
      (fun p q hpq _ hv _ hw ↦ by
        rw [← hpq, toMul_add]
        exact tmul_mem_weightSpace_tensor hv hw) hx) (.ofMul g)
  rw [toMul_ofMul] at heq
  rw [← heq]
  refine le_antisymm (InternalGrading.tensorProduct_piece_le_of_add_eq A B
    fun p q hpq v hv w hw ↦ ?_) ?_
  · refine Submodule.mem_iSup_of_mem p.toMul <| Submodule.mem_iSup_of_mem q.toMul <|
      Submodule.mem_iSup_of_mem (by rw [← toMul_add, hpq, toMul_ofMul]) ?_
    exact Submodule.apply_mem_map₂ (TensorProduct.mk R V W) hv hw
  · rw [heq]
    exact iSup_le fun h ↦ iSup₂_le fun k hk ↦
      Submodule.map₂_le.mpr fun _ hv _ hw ↦ hk ▸ tmul_mem_weightSpace_tensor hv hw

end Monoid

section Group

variable [Group G] [Comodule R (MonoidAlgebra R G) V]
variable (W : Type*) [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

/-- For a group, the `g`-weight space of a tensor product is the sum over weights `h`
of the submodules spanned by pure tensors of weights `h` and `h⁻¹ * g`. -/
theorem weightSpace_tensor_eq_iSup (g : G) :
    weightSpace R G (V ⊗[R] W) g =
      ⨆ h : G, Submodule.map₂ (TensorProduct.mk R V W)
        (weightSpace R G V h) (weightSpace R G W (h⁻¹ * g)) := by
  rw [weightSpace_tensor_eq_iSup_mul]
  simp only [← eq_inv_mul_iff_mul_eq, iSup_iSup_eq_left]

private noncomputable def weightTensorInclusion (k g : G) :
    weightSpace R G V g ⊗[R] weightSpace R G W (g⁻¹ * k) →ₗ[R]
      weightSpace R G (V ⊗[R] W) k :=
  (TensorProduct.mapIncl _ _).codRestrict _ (by
    intro x
    have hx : TensorProduct.mapIncl (weightSpace R G V g)
        (weightSpace R G W (g⁻¹ * k)) x ∈
          LinearMap.range (TensorProduct.mapIncl (weightSpace R G V g)
            (weightSpace R G W (g⁻¹ * k))) := ⟨x, rfl⟩
    rw [TensorProduct.range_mapIncl] at hx
    refine (Submodule.map₂_le.mpr ?_) hx
    intro a ha b hb
    simpa only [TensorProduct.mk_apply, mul_inv_cancel_left] using
      (tmul_mem_weightSpace_tensor ha hb))

private theorem weightTensorInclusion_tmul (k g : G)
    (a : weightSpace R G V g) (b : weightSpace R G W (g⁻¹ * k)) :
    ((weightTensorInclusion R G V W k g (a ⊗ₜ[R] b) : weightSpace R G (V ⊗[R] W) k) :
      V ⊗[R] W) = (a : V) ⊗ₜ[R] (b : W) := by
  simp only [weightTensorInclusion, LinearMap.codRestrict_apply, TensorProduct.mapIncl,
    TensorProduct.map_tmul, Submodule.subtype_apply]

private noncomputable def weightTensorProjection (k g : G) :
    V ⊗[R] W →ₗ[R] weightSpace R G V g ⊗[R] weightSpace R G W (g⁻¹ * k) :=
  TensorProduct.map ((weightProj R G V g).codRestrict _ (weightProj_mem_weightSpace g))
    ((weightProj R G W (g⁻¹ * k)).codRestrict _ (weightProj_mem_weightSpace _))

private theorem weightTensorProjection_tmul (k g : G) (a : V) (b : W) :
    weightTensorProjection R G V W k g (a ⊗ₜ[R] b) =
      (⟨weightProj R G V g a, weightProj_mem_weightSpace (R := R) (G := G) (V := V) g a⟩ :
        weightSpace R G V g) ⊗ₜ[R]
      (⟨weightProj R G W (g⁻¹ * k) b, weightProj_mem_weightSpace (R := R) (G := G) (V := W) _ b⟩ :
        weightSpace R G W (g⁻¹ * k)) := by
  exact TensorProduct.map_tmul _ _ _ _

variable [DecidableEq G]

private theorem weightTensorProjection_comp_toModule (k g : G) :
    (weightTensorProjection R G V W k g).comp
      ((weightSpace R G (V ⊗[R] W) k).subtype.comp
        (DirectSum.toModule R G _ (weightTensorInclusion R G V W k))) =
      DirectSum.component R G _ g := by
  apply DirectSum.linearMap_ext R
  intro h
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof, Submodule.subtype_apply,
    weightTensorInclusion_tmul, weightTensorProjection_tmul]
  obtain rfl | hne := eq_or_ne g h
  · rw [DirectSum.component.lof_self]
    exact congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext (weightProj_of_mem a.property))
      (Subtype.ext (weightProj_of_mem b.property))
  · rw [← DirectSum.apply_eq_component, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne]
    have ha : (⟨weightProj R G V g a, weightProj_mem_weightSpace (R := R) (G := G) (V := V) g a⟩ :
        weightSpace R G V g) = 0 := Subtype.ext (weightProj_of_mem_of_ne hne a.property)
    rw [ha, TensorProduct.zero_tmul]

private theorem weightTensorProjection_toModule (k g : G)
    (x : ⨁ h, weightSpace R G V h ⊗[R] weightSpace R G W (h⁻¹ * k)) :
    weightTensorProjection R G V W k g
      (DirectSum.toModule R G _ (weightTensorInclusion R G V W k) x) = x g := by
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, ← DirectSum.apply_eq_component] using
    LinearMap.congr_fun (weightTensorProjection_comp_toModule R G V W k g) x

private theorem bijective_toModule_weightTensorInclusion (k : G) :
    Function.Bijective (DirectSum.toModule R G _ (weightTensorInclusion R G V W k)) := by
  have key := weightTensorProjection_toModule R G V W k
  refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact (key g x).symm.trans ((congrArg (fun z ↦ weightTensorProjection R G V W k g z.val)
      hxy).trans (key g y))
  · have hx' : x ∈ ⨆ g : G, Submodule.map₂ (TensorProduct.mk R V W)
        (weightSpace R G V g) (weightSpace R G W (g⁻¹ * k)) := by
      rw [← weightSpace_tensor_eq_iSup R G V W k]
      exact hx
    suffices h : x ∈ LinearMap.range ((weightSpace R G (V ⊗[R] W) k).subtype ∘ₗ
        DirectSum.toModule R G _ (weightTensorInclusion R G V W k)) from
      h.imp fun _ ↦ Subtype.ext
    refine (iSup_le fun g ↦ Submodule.map₂_le.mpr fun a ha b hb ↦ ?_ : _ ≤ _) hx'
    exact ⟨DirectSum.lof R G _ g (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩),
      (congrArg Subtype.val (DirectSum.toModule_lof R g _)).trans
        (weightTensorInclusion_tmul R G V W k g ⟨a, ha⟩ ⟨b, hb⟩)⟩

/-- The weight-`k` space of a tensor product is the direct sum of the tensor products
with weights `g` and `g⁻¹ * k`. -/
noncomputable def weightTensorEquiv (k : G) :
    (⨁ g, weightSpace R G V g ⊗[R] weightSpace R G W (g⁻¹ * k)) ≃ₗ[R]
      weightSpace R G (V ⊗[R] W) k :=
  LinearEquiv.ofBijective _ (bijective_toModule_weightTensorInclusion R G V W k)

@[simp]
theorem coe_weightTensorEquiv_lof_tmul (k g : G)
    (a : weightSpace R G V g) (b : weightSpace R G W (g⁻¹ * k)) :
    ((weightTensorEquiv R G V W k
      (DirectSum.lof R G _ g (a ⊗ₜ[R] b)) : weightSpace R G (V ⊗[R] W) k) :
        V ⊗[R] W) = (a : V) ⊗ₜ[R] (b : W) := by
  rw [weightTensorEquiv, LinearEquiv.ofBijective_apply, DirectSum.toModule_lof]
  exact weightTensorInclusion_tmul R G V W k g a b

/-- The `g`-component of the inverse is the tensor of the weight projections at `g`
and `g⁻¹ * k`. -/
@[simp]
theorem weightTensorEquiv_symm_apply (k g : G) (x : weightSpace R G (V ⊗[R] W) k) :
    (weightTensorEquiv R G V W k).symm x g =
      TensorProduct.map ((weightProj R G V g).codRestrict _ (weightProj_mem_weightSpace g))
        ((weightProj R G W (g⁻¹ * k)).codRestrict _ (weightProj_mem_weightSpace _)) x.val := by
  have key := weightTensorProjection_toModule R G V W k g
  have key' (y : ⨁ h, weightSpace R G V h ⊗[R] weightSpace R G W (h⁻¹ * k)) :
      weightTensorProjection R G V W k g (weightTensorEquiv R G V W k y).val = y g := by
    simpa only [weightTensorEquiv, LinearEquiv.ofBijective_apply] using key y
  simpa only [LinearEquiv.apply_symm_apply, weightTensorProjection] using
    (key' ((weightTensorEquiv R G V W k).symm x)).symm

end Group

end TauCeti.Comodule
