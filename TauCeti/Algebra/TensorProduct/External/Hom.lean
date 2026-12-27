/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Hom spaces of external tensor products

Over a field, tensoring module maps identifies the tensor product of two Hom spaces with
the Hom space of external products when the source modules are finitely generated over
their respective algebras. Neither the targets nor the algebras need be finite-dimensional.

This computes maps between external products of standard modules. For endomorphisms the
comparison respects composition, giving the corresponding algebra for a product of generators.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.Algebra.TensorProduct.External

section Semiring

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
  | tmul f g => exact BialgebraModule.tensorPairAction_natural k f g c x

end Semiring

/-- An intertwiner into a tensor product with a trivial second action is a finite
sum of intertwiners tensored with vectors, for a finitely generated source. -/
theorem _root_.LinearMap.exists_rTensor_apply_of_finite {k A M P Y : Type*}
    [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M]
    [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Y] [Module k Y] [Module.Finite A M]
    (u : M →ₗ[k] P ⊗[k] Y)
    (h : ∀ (a : A) m, u (a • m) = (Algebra.lsmul k k P a).rTensor Y (u m)) :
    ∃ t : (M →ₗ[A] P) ⊗[k] Y, ∀ m : M,
      ((LinearMap.applyₗ' (R := A) (M := M) (M₂ := P) k m).rTensor Y) t = u m := by
  classical
  let b := Module.Free.chooseBasis k Y
  let e := equivFinsuppOfBasisRight (M := P) b
  let g (i) : M →ₗ[A] P :=
    { toFun := fun m ↦ e (u m) i
      map_add' := fun x y ↦ by rw [map_add, map_add, add_apply]
      map_smul' := fun a m ↦ by
        simp only [h, e, equivFinsuppOfBasisRight_apply_eq_tensorComponent,
          LinearMap.tensorComponent_rTensor]
        rfl }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let t := s.biUnion fun m ↦ (e (u m)).support
  have support (m : M) : (e (u m)).support ⊆ t := by
    intro i hi
    by_contra ht
    have hg : g i = 0 := by
      refine LinearMap.ext_on hs fun x hx ↦ ?_
      exact Finsupp.notMem_support_iff.mp fun hix ↦ ht (Finset.mem_biUnion.mpr ⟨x, hx, hix⟩)
    exact Finsupp.mem_support_iff.mp hi (DFunLike.congr_fun hg m)
  refine ⟨∑ i ∈ t, g i ⊗ₜ[k] b i, fun m ↦ ?_⟩
  rw [map_sum]
  conv_rhs => rw [← e.symm_apply_apply (u m), show e.symm (e (u m)) = _ from
    equivFinsuppOfBasisRight_symm_apply b (e (u m)),
    Finsupp.sum_of_support_subset _ (support m) _ (by simp)]
  -- Evaluating each summand recovers the corresponding basis coefficient of `u m`.
  rfl

variable {k A B M N P Q : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
  [AddCommGroup Q] [Module k Q] [Module B Q] [IsScalarTower k B Q]

local notation "C" => A ⊗[k] B
local notation "ιA" => LinearMap.restrictScalarsₗ k A M P k
local notation "ιB" => LinearMap.restrictScalarsₗ k B N Q k

local notation "evA" => LinearMap.applyₗ' (R := A) (M := M) (M₂ := P) k
local notation "evB" => LinearMap.applyₗ' (R := B) (M := N) (M₂ := Q) k

omit [Module k M] [IsScalarTower k A M] in
/-- Evaluation on the module factor detects equality after tensoring over a field. -/
theorem ext_lTensor_apply {Y : Type*} [AddCommGroup Y] [Module k Y]
    {s t : Y ⊗[k] (M →ₗ[A] P)} (h : ∀ m : M, (evA m).lTensor Y s = (evA m).lTensor Y t) :
    s = t := by
  have he : (⨅ m : M, LinearMap.ker (evA m)) = ⊥ := by
    refine eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun m ↦ ?_
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf m)
  have hz := (forall_lTensor_eq_zero_iff_mem_range evA (s - t)).mp
    (fun m ↦ by rw [map_sub, h, sub_self])
  rw [he] at hz
  obtain ⟨z, hz⟩ := hz
  exact sub_eq_zero.mp (hz.symm.trans (by rw [Subsingleton.elim z 0, map_zero]))

omit [Module k M] [IsScalarTower k A M] in
private theorem ext_rTensor_apply {Y : Type*} [AddCommGroup Y] [Module k Y]
    {s t : (M →ₗ[A] P) ⊗[k] Y} (h : ∀ m : M, (evA m).rTensor Y s = (evA m).rTensor Y t) :
    s = t := by
  apply (TensorProduct.comm k _ _).injective
  apply ext_lTensor_apply
  intro m
  rw [LinearMap.lTensor_comm, LinearMap.lTensor_comm, h]

variable [Module.Finite A M] [Module.Finite B N]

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
    exact BialgebraModule.comm_tensorPairAction_one_tmul k P Q b _)
  refine ⟨TensorProduct.comm k _ _ t, fun n ↦ ?_⟩
  rw [LinearMap.lTensor_comm, ht]
  exact (TensorProduct.comm k P Q).symm_apply_apply _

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
    rw [← LinearMap.comp_apply _ _ (w m), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    simp only [w, LinearMap.coe_mk, AddHom.coe_mk, hv, h]
    exact BialgebraModule.tensorPairAction_tmul_one k P Q a _)
  exact ⟨t, fun m n ↦ by rw [ht]; exact hv m n⟩

omit [Module.Finite A M] [Module.Finite B N] in
private theorem _root_.TensorProduct.homTensorHomMap_apply_eq
    (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (m : M) (n : N) :
    homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) (m ⊗ₜ[k] n) =
      (evB n).lTensor P ((evA m).rTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g => rfl
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

variable (k A B M N P Q)

/-- For finitely generated `A`- and `B`-modules `M` and `N`, the `k`-linear equivalence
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
    constructor
    · intro s t h
      refine ext_rTensor_apply fun m ↦ ext_lTensor_apply fun n ↦ ?_
      rw [← homTensorHomMap_apply_eq, ← homTensorHomMap_apply_eq]
      exact DFunLike.congr_fun h (m ⊗ₜ[k] n)
    · intro u
      obtain ⟨t, ht⟩ := u.liftExternalBoth
      refine ⟨t, LinearMap.restrictScalars_injective k (TensorProduct.ext' fun m n ↦ ?_)⟩
      exact (homTensorHomMap_apply_eq t m n).trans (ht m n)

variable {k A B M N P Q} in
/-- On arbitrary tensors the comparison is the usual tensor of maps after restricting scalars. -/
theorem _root_.TensorProduct.externalHomEquiv_apply
    (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (x : M ⊗[k] N) :
    homEquiv k A B M N P Q t x =
      homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) x := (rfl)

/-- On elementary tensors the Hom comparison applies each map to its own argument. -/
@[simp] theorem homEquiv_tmul_apply (f : M →ₗ[A] P) (g : N →ₗ[B] Q) (m : M) (n : N) :
    homEquiv k A B M N P Q (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := (rfl)

/-- For `M` finite over `A` and `N` finite over `B`, the `k`-algebra isomorphism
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
    endAlgEquiv k A B M N t = homEquiv k A B M N M N t := (rfl)

/-- Evaluation of the endomorphism algebra comparison on pure tensors. -/
@[simp] theorem endAlgEquiv_tmul_apply (f : Module.End A M) (g : Module.End B N) (m : M) (n : N) :
    endAlgEquiv k A B M N (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := (rfl)

end TauCeti.Algebra.TensorProduct.External
