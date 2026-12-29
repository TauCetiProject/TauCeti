/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External.Basic
import TauCeti.LinearAlgebra.TensorProduct.Evaluation
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Hom spaces of external tensor products

Over a commutative semiring `k`, tensoring module maps identifies the tensor product of
`Hom_A(M, P)` and `Hom_B(N, Q)` with the Hom space between the external products. We assume
that `M` and `N` are finitely generated over their respective algebras and that `P` and
`Hom_B(N, Q)` are projective over `k`. Over a field the projectivity conditions are automatic.

This computes maps between external products of standard modules. For endomorphisms the
comparison respects composition, giving the corresponding algebra for a product of generators.

## References

* A. Chan, *Some homological properties of tensor and wreath products of quasi-hereditary
  algebras*, §2, for the tensor-product application to standard modules.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.Algebra.TensorProduct.External

variable {k A B M N P Q : Type*} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P]
  [AddCommMonoid N] [Module k N] [Module B N] [IsScalarTower k B N]
  [AddCommMonoid Q] [Module k Q] [Module B Q] [IsScalarTower k B Q]

local notation "C" => A ⊗[k] B
local notation "ιA" => LinearMap.restrictScalarsₗ k A M P k
local notation "ιB" => LinearMap.restrictScalarsₗ k B N Q k

/-- Tensor products of module maps intertwine the external actions even for arbitrary sources. -/
theorem _root_.TensorProduct.homTensorHomMap_map_restrictScalars_apply_smul
    (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (c : C) (x : M ⊗[k] N) :
    homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) (c • x) =
      c • homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) x := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, smul_add, hs, ht]
  | tmul f g =>
    simp only [TensorProduct.map_tmul, homTensorHomMap_apply, LinearMap.restrictScalarsₗ_apply,
      BialgebraModule.smul_eq_tensorPairAction]
    exact BialgebraModule.tensorPairAction_natural k f g c x

variable [Module.Finite A M] [Module.Finite B N]

section Hom

variable [Module.Projective k P]

local notation "evA" => LinearMap.applyₗ' (R := A) (M := M) (M₂ := P) k
local notation "evB" => LinearMap.applyₗ' (R := B) (M := N) (M₂ := Q) k

omit [Module.Finite A M] in
private theorem _root_.LinearMap.liftExternalRight
    (u : M ⊗[k] N →ₗ[C] P ⊗[k] Q) (m : M) :
    ∃ t : P ⊗[k] (N →ₗ[B] Q), ∀ n : N, (evB n).lTensor P t = u (m ⊗ₜ[k] n) := by
  let v := (TensorProduct.comm k P Q).toLinearMap ∘ₗ u.restrictScalars k ∘ₗ
    TensorProduct.mk k M N m
  obtain ⟨t, ht⟩ := LinearMap.exists_rTensor_apply_of_finite (A := B) v (by
    intro b n
    have h := u.map_smul ((1 : A) ⊗ₜ[k] b) (m ⊗ₜ[k] n)
    rw [tmul_smul_tmul, one_smul] at h
    simp only [v, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, h]
    rw [BialgebraModule.smul_eq_tensorPairAction, ← AlgebraTensorModule.smul_eq_lsmul_rTensor]
    exact BialgebraModule.comm_tensorPairAction_one_tmul k P Q b _)
  refine ⟨TensorProduct.comm k _ _ t, fun n ↦ ?_⟩
  rw [LinearMap.lTensor_comm, ht]
  simp only [v, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.restrictScalars_apply, TensorProduct.mk_apply, TensorProduct.comm_comm]

variable [Module.Projective k (N →ₗ[B] Q)]

private theorem _root_.LinearMap.liftExternalBoth (u : M ⊗[k] N →ₗ[C] P ⊗[k] Q) :
    ∃ t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q), ∀ (m : M) (n : N),
      (evB n).lTensor P ((evA m).rTensor _ t) = u (m ⊗ₜ[k] n) := by
  choose v hv using u.liftExternalRight
  let w : M →ₗ[k] P ⊗[k] (N →ₗ[B] Q) :=
    { toFun := v
      map_add' := fun x y ↦ ext_lTensor_apply fun n ↦ by
        rw [map_add, hv, hv, hv, add_tmul, map_add]
      map_smul' := fun r x ↦ ext_lTensor_apply fun n ↦ by
        rw [RingHom.id_apply, map_smul, hv, hv, ← LinearMap.restrictScalars_apply k u,
          ← smul_tmul', map_smul, LinearMap.restrictScalars_apply] }
  obtain ⟨t, ht⟩ := LinearMap.exists_rTensor_apply_of_finite (A := A) w (by
    intro a m
    apply ext_lTensor_apply
    intro n
    have h := u.map_smul (a ⊗ₜ[k] (1 : B)) (m ⊗ₜ[k] n)
    rw [tmul_smul_tmul, one_smul] at h
    rw [LinearMap.lTensor_rTensor_comm]
    simp only [w, LinearMap.coe_mk, AddHom.coe_mk, hv, h]
    rw [BialgebraModule.smul_eq_tensorPairAction, ← AlgebraTensorModule.smul_eq_lsmul_rTensor]
    exact BialgebraModule.tensorPairAction_tmul_one k P Q a _)
  exact ⟨t, fun m n ↦ by rw [ht]; exact hv m n⟩

variable (k A B M N P Q)

/-- For `M` finite over `A`, `N` finite over `B` and `P` and `Hom_B(N, Q)` projective over `k`,
the `k`-linear equivalence
`Hom_A(M, P) ⊗ Hom_B(N, Q) ≃ Hom_{A ⊗ B}(M ⊗ N, P ⊗ Q)` sending `f ⊗ g` to the tensor
product of the two maps. -/
def homEquiv : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q) ≃ₗ[k] (M ⊗[k] N →ₗ[C] P ⊗[k] Q) :=
  let e := homTensorHomMap (.id k) M N P Q ∘ₗ TensorProduct.map ιA ιB
  let f : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q) →ₗ[k] (M ⊗[k] N →ₗ[C] P ⊗[k] Q) :=
    { toFun := fun t ↦ { (e t).toAddHom with
        toFun := e t
        map_smul' := homTensorHomMap_map_restrictScalars_apply_smul t }
      map_add' := fun s t ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun (e.map_add s t) x
      map_smul' := fun r t ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun (e.map_smul r t) x }
  LinearEquiv.ofBijective f <| by
    have eval (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (m : M) (n : N) :
        f t (m ⊗ₜ[k] n) = (evB n).lTensor P ((evA m).rTensor _ t) := by
      simp only [f, e, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        homTensorHomMap_map_restrictScalars_tmul]
    constructor
    · intro s t h
      refine ext_rTensor_apply fun m ↦ ext_lTensor_apply fun n ↦ ?_
      rw [← eval, ← eval, h]
    · intro u
      obtain ⟨t, ht⟩ := u.liftExternalBoth
      refine ⟨t, LinearMap.restrictScalars_injective k (TensorProduct.ext' fun m n ↦ ?_)⟩
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, eval, ht]

variable {k A B M N P Q} in
/-- On arbitrary tensors the comparison is the usual tensor of maps after restricting scalars. -/
theorem _root_.TensorProduct.externalHomEquiv_apply
    (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (x : M ⊗[k] N) :
    homEquiv k A B M N P Q t x =
      homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) x := by
  simp only [homEquiv, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply]

/-- On elementary tensors the Hom comparison applies each map to its own argument. -/
@[simp] theorem homEquiv_tmul_apply (f : M →ₗ[A] P) (g : N →ₗ[B] Q) (m : M) (n : N) :
    homEquiv k A B M N P Q (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := by
  simp only [externalHomEquiv_apply, TensorProduct.map_tmul, homTensorHomMap_apply,
    LinearMap.restrictScalarsₗ_apply, LinearMap.restrictScalars_apply]

end Hom

variable (k A B M N) [Module.Projective k M] [Module.Projective k (Module.End B N)]

/-- For `M` finite over `A`, `N` finite over `B` and `M` and `End_B(N)` projective over `k`,
the `k`-algebra isomorphism
`End_A(M) ⊗ End_B(N) ≃ End_{A ⊗ B}(M ⊗ N)`. Multiplication is composition, taken
factorwise on the left. -/
def endAlgEquiv : (Module.End A M) ⊗[k] (Module.End B N) ≃ₐ[k] Module.End C (M ⊗[k] N) :=
  _root_.Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (homEquiv k A B M N M N)
    (by
      intro f f' g g'
      apply LinearMap.restrictScalars_injective k
      exact TensorProduct.ext' fun m n ↦ by
        simp only [LinearMap.restrictScalars_apply, mul_apply_eq_comp, homEquiv_tmul_apply])
    (by
      apply LinearMap.restrictScalars_injective k
      exact TensorProduct.ext' fun m n ↦ by
        simp only [LinearMap.restrictScalars_apply, one_apply_eq_self, homEquiv_tmul_apply])

variable {k A B M N} in
/-- The algebra comparison specializes the Hom comparison. -/
theorem _root_.TensorProduct.externalEndAlgEquiv_apply
    (t : Module.End A M ⊗[k] Module.End B N) :
    endAlgEquiv k A B M N t = homEquiv k A B M N M N t := by
  rw [endAlgEquiv, _root_.Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply]

/-- Evaluation of the endomorphism algebra comparison on pure tensors. -/
@[simp] theorem endAlgEquiv_tmul_apply (f : Module.End A M) (g : Module.End B N) (m : M) (n : N) :
    endAlgEquiv k A B M N (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := by
  rw [externalEndAlgEquiv_apply, homEquiv_tmul_apply]

end TauCeti.Algebra.TensorProduct.External
