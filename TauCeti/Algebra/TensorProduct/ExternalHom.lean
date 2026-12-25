/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Hom spaces of external tensor products

Over a field, for finite-dimensional sources, tensoring module maps identifies the tensor
product of the two Hom spaces with the Hom space over the tensor product algebra. For
endomorphisms this identification respects composition.

We start with the vector-space comparison and impose the two intertwining conditions in
succession. Expanding in a basis of the untouched factor shows that every coefficient
intertwines the action. The targets and the acting algebras can be infinite-dimensional.
-/

public section

noncomputable section

open TensorProduct

open TauCeti.Algebra.TensorProduct.External

namespace TensorProduct.External

variable {k A B M N P Q : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
  [AddCommGroup Q] [Module k Q] [Module B Q] [IsScalarTower k B Q]

private theorem liftLeft {Y : Type*} [AddCommGroup Y] [Module k Y]
    (z : (M →ₗ[k] P) ⊗[k] Y)
    (h : ∀ a : A,
      ((Algebra.lsmul k k M a).lcomp k P).rTensor Y z =
      ((Algebra.lsmul k k P a).compRight k (M := M)).rTensor Y z) :
    ∃ w : (M →ₗ[A] P) ⊗[k] Y, (LinearMap.restrictScalarsₗ k A M P k).rTensor Y w = z := by
  classical
  let b := Module.Free.chooseBasis k Y
  let e := equivFinsuppOfBasisRight (M := M →ₗ[k] P) b
  have coeff (f : (M →ₗ[k] P) →ₗ[k] (M →ₗ[k] P)) (i) :
      e (f.rTensor Y z) i = f (e z i) := by
    clear h
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [e]
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  have linear (i) (a : A) (m : M) : e z i (a • m) = a • e z i m := by
    have hi := congrArg (fun t ↦ e t i) (h a)
    simp only [coeff] at hi
    exact DFunLike.congr_fun hi m
  let g (i) : M →ₗ[A] P := { (e z i).toAddHom with
    toFun := e z i
    map_smul' := linear i }
  refine ⟨∑ i ∈ (e z).support, g i ⊗ₜ[k] b i, ?_⟩
  conv_rhs => rw [← e.symm_apply_apply z, show e.symm (e z) = _ from
    equivFinsuppOfBasisRight_symm_apply b (e z)]
  simp only [map_sum, LinearMap.rTensor_tmul]
  rfl

variable [FiniteDimensional k M] [FiniteDimensional k N]

private theorem liftIntertwiner {Y : Type*} [AddCommGroup Y] [Module k Y]
    (j : Y →ₗ[k] (N →ₗ[k] Q)) (hj : Function.Injective j)
    (z : (M →ₗ[k] P) ⊗[k] Y)
    (h : ∀ (a : A) m n,
      homTensorHomEquiv k M N P Q (j.lTensor _ z) ((a • m) ⊗ₜ[k] n) =
      (Algebra.lsmul k k P a).rTensor Q
        (homTensorHomEquiv k M N P Q (j.lTensor _ z) (m ⊗ₜ[k] n))) :
    ∃ w : (M →ₗ[A] P) ⊗[k] Y, (LinearMap.restrictScalarsₗ k A M P k).rTensor Y w = z := by
  apply liftLeft
  intro a
  apply _root_.Module.Flat.lTensor_preserves_injective_linearMap (M := M →ₗ[k] P) j hj
  apply (homTensorHomEquiv k M N P Q).injective
  apply TensorProduct.ext'
  intro m n
  let e := (homTensorHomEquiv k M N P Q).toLinearMap ∘ₗ j.lTensor (M →ₗ[k] P)
  have pre (s : (M →ₗ[k] P) ⊗[k] Y) :
      e (((Algebra.lsmul k k M a).lcomp k P).rTensor Y s) (m ⊗ₜ[k] n) =
        e s ((a • m) ⊗ₜ[k] n) := by
    induction s using TensorProduct.inductionOn with
    | tmul f y => rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have post (s : (M →ₗ[k] P) ⊗[k] Y) :
      e (((Algebra.lsmul k k P a).compRight k (M := M)).rTensor Y s) (m ⊗ₜ[k] n) =
        (Algebra.lsmul k k P a).rTensor Q (e s (m ⊗ₜ[k] n)) := by
    induction s using TensorProduct.inductionOn with
    | tmul f y => rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  exact (pre z).trans ((h a m n).trans (post z).symm)

local notation "C" => A ⊗[k] B
local notation "ιA" => LinearMap.restrictScalarsₗ k A M P k
local notation "ιB" => LinearMap.restrictScalarsₗ k B N Q k

private theorem liftBoth (u : M ⊗[k] N →ₗ[C] P ⊗[k] Q) :
    ∃ t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q),
      homTensorHomEquiv k M N P Q (TensorProduct.map ιA ιB t) = u.restrictScalars k := by
  obtain ⟨z, hz⟩ := (homTensorHomEquiv k M N P Q).surjective (u.restrictScalars k)
  obtain ⟨w, hw⟩ := liftIntertwiner (A := A) (LinearMap.id (M := N →ₗ[k] Q))
    Function.injective_id z (by
      intro a m n
      simp only [LinearMap.lTensor_id, LinearMap.id_apply, hz, LinearMap.restrictScalars_apply]
      have h := u.map_smul (a ⊗ₜ[k] (1 : B)) (m ⊗ₜ[k] n)
      rw [tmul_smul_tmul, one_smul] at h
      rw [h]
      generalize u _ = x
      induction x using TensorProduct.inductionOn with
      | tmul p q => rw [tmul_smul_tmul, one_smul]; rfl
      | add x y hx hy => rw [smul_add, map_add, hx, hy])
  have swap (n : N) (m : M) :
      homTensorHomEquiv k N M Q P ((ιA).lTensor _ (TensorProduct.comm k _ _ w)) (n ⊗ₜ[k] m) =
        TensorProduct.comm k P Q (u (m ⊗ₜ[k] n)) := by
    change _ = TensorProduct.comm k P Q (u.restrictScalars k (m ⊗ₜ[k] n))
    rw [← hz, ← hw]
    clear hw
    induction w using TensorProduct.inductionOn with
    | tmul f g => rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  obtain ⟨v, hv⟩ := liftIntertwiner (A := B) ιA (LinearMap.restrictScalars_injective k)
    (TensorProduct.comm k _ _ w) (by
      intro b n m
      rw [swap, swap]
      have h := u.map_smul ((1 : A) ⊗ₜ[k] b) (m ⊗ₜ[k] n)
      rw [tmul_smul_tmul, one_smul] at h
      rw [h]
      generalize u _ = x
      induction x using TensorProduct.inductionOn with
      | tmul p q => rw [tmul_smul_tmul, one_smul]; rfl
      | add x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy])
  refine ⟨TensorProduct.comm k _ _ v, ?_⟩
  rw [← hz, ← hw, ← (TensorProduct.comm k _ _).symm_apply_apply w, ← hv]
  congr 1
  clear hv
  induction v using TensorProduct.inductionOn with
  | tmul f g => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [FiniteDimensional k M] [FiniteDimensional k N] in
/-- Tensor products of module maps intertwine the external actions even for arbitrary sources. -/
theorem homTensorHomMap_smul (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (c : C) (x : M ⊗[k] N) :
    homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) (c • x) =
      c • homTensorHomMap (.id k) M N P Q (TensorProduct.map ιA ιB t) x := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, smul_add, hs, ht]
  | tmul f g =>
    induction c using TensorProduct.inductionOn with
    | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
    | tmul a b =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
      | tmul m n => simp

variable (k A B M N P Q)

/-- Tensoring maps of left modules gives all maps of external products when the source
modules are finite-dimensional over the ground field. -/
@[expose] def homEquiv : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q) ≃ₗ[k] (M ⊗[k] N →ₗ[C] P ⊗[k] Q) :=
  let e := (homTensorHomEquiv k M N P Q).toLinearMap ∘ₗ TensorProduct.map ιA ιB
  let f : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q) →ₗ[k] (M ⊗[k] N →ₗ[C] P ⊗[k] Q) :=
    { toFun := fun t ↦ { (e t).toAddHom with toFun := e t, map_smul' := homTensorHomMap_smul t }
      map_add' := fun s t ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun (e.map_add s t) x
      map_smul' := fun r t ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun (e.map_smul r t) x }
  LinearEquiv.ofBijective f <| by
    constructor
    · intro s t h
      apply TensorProduct.map_injective_of_flat_flat ιA ιB
        (LinearMap.restrictScalars_injective k) (LinearMap.restrictScalars_injective k)
      apply (homTensorHomEquiv k M N P Q).injective
      exact LinearMap.ext fun x ↦ DFunLike.congr_fun h x
    · intro u
      obtain ⟨t, ht⟩ := liftBoth u
      exact ⟨t, LinearMap.ext fun x ↦ DFunLike.congr_fun ht x⟩

/-- On elementary tensors the Hom comparison applies each map to its own argument. -/
@[simp] theorem homEquiv_tmul_apply (f : M →ₗ[A] P) (g : N →ₗ[B] Q) (m : M) (n : N) :
    homEquiv k A B M N P Q (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := rfl

/-- The comparison for endomorphisms is an algebra isomorphism, with multiplication
given by composition on both sides. -/
@[expose] def endAlgEquiv : (Module.End A M) ⊗[k] (Module.End B N) ≃ₐ[k] Module.End C (M ⊗[k] N) :=
  AlgEquiv.ofLinearEquiv (homEquiv k A B M N M N) <| by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | tmul f g =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | tmul f' g' =>
        rw [_root_.Algebra.TensorProduct.tmul_mul_tmul]
        apply LinearMap.ext
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul m n => rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Evaluation of the endomorphism algebra comparison on pure tensors. -/
@[simp] theorem endAlgEquiv_tmul_apply (f : Module.End A M) (g : Module.End B N) (m : M) (n : N) :
    endAlgEquiv k A B M N (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := rfl

end TensorProduct.External
