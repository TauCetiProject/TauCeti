/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct

/-!
# Actions of triple tensors on tensor products of modules

Let `A` be a bialgebra over a commutative semiring `k`, and let `M`, `N` and `P` be `A`-modules.
This file defines the actions of `A ⊗ (A ⊗ A)` on `M ⊗ (N ⊗ P)` and of `(A ⊗ A) ⊗ A` on
`(M ⊗ N) ⊗ P`, and compares them with the action of `A ⊗ A` on two of the factors. A formula for
the coproduct of one factor of `t ∈ A ⊗ A` becomes a formula for the action of `t` on `M` and
`N ⊗ P`, or on `M ⊗ N` and `P`, where the tensor products carry the action through the coproduct.

## Main definitions

* `TauCeti.BialgebraModule.innerAction`, `TauCeti.BialgebraModule.outerAction`: the actions on the
  first two and on the outer factors of `M ⊗ (N ⊗ P)`.
* `TauCeti.BialgebraModule.innerAction'`, `TauCeti.BialgebraModule.outerAction'`: the actions on the
  last two and on the outer factors of `(M ⊗ N) ⊗ P`.

## Main results

* `TauCeti.BialgebraModule.lTensor_tensorPairAction_eq_sum`,
  `TauCeti.BialgebraModule.rTensor_tensorPairAction_eq_sum`: the action of `t` from a formula for
  `(1 ⊗ Δ) t` or `(Δ ⊗ 1) t`.
* `TauCeti.BialgebraModule.tensorPairAction_algebra_smul`: scalars from a ring over which `k` is an
  algebra come out of the action of `A ⊗ B`.
-/

public section

open TensorProduct

namespace TauCeti

namespace BialgebraModule

/-- If `k` is an algebra over `S`, then `s • t` for `s : S` acts as `t` does, times the image of `s`
in `k`. -/
theorem tensorPairAction_algebra_smul {S k A B M N : Type*} [CommSemiring S] [CommSemiring k]
    [Algebra S k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [Module S (A ⊗[k] B)] [IsScalarTower S k (A ⊗[k] B)]
    [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommMonoid N] [Module k N] [Module B N] [IsScalarTower k B N]
    (s : S) (t : A ⊗[k] B) (x : M ⊗[k] N) :
    tensorPairAction k M N (s • t) x = algebraMap S k s • tensorPairAction k M N t x := by
  rw [← algebraMap_smul k s t, map_smul, LinearMap.smul_apply]

section TripleAction

variable {k A M N P : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P]

variable (k A M N P) in
/-- The action of `A ⊗ (A ⊗ A)` on `M ⊗ (N ⊗ P)`. -/
noncomputable def tripleAction :
    A ⊗[k] (A ⊗[k] A) →ₐ[k] Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M) (tensorPairAction k N P))

/-- On pure tensors `tripleAction` is `(a ⊗ t) (x ⊗ u) = a x ⊗ t u`. -/
theorem tripleAction_tmul (a : A) (t : A ⊗[k] A) (x : M) (u : N ⊗[k] P) :
    tripleAction k A M N P (a ⊗ₜ t) (x ⊗ₜ u) = (a • x) ⊗ₜ tensorPairAction k N P t u := (rfl)

/-- The action of `t` on `M` and the `A`-module `N ⊗ P` is the action of `(1 ⊗ Δ) t` on
`M ⊗ (N ⊗ P)`. -/
theorem lTensor_tensorPairAction (t : A ⊗[k] A) (z : M ⊗[k] Tensor k A N P) :
    (tensorEquiv k A N P).toLinearMap.lTensor M (tensorPairAction k M (Tensor k A N P) t z) =
      tripleAction k A M N P (Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k A) t)
        ((tensorEquiv k A N P).toLinearMap.lTensor M z) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul x u =>
      rw [tensorPairAction_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        Algebra.TensorProduct.map_tmul, tripleAction_tmul, LinearEquiv.coe_toLinearMap,
        tensorEquiv_smul, tensorAction_apply]
      rfl

variable (k A M N P) in
/-- The action of `t ∈ A ⊗ A` on the first two factors of `M ⊗ (N ⊗ P)`. -/
noncomputable def innerAction (t : A ⊗[k] A) : Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  tripleAction k A M N P
    (Algebra.TensorProduct.map (.id k A) Algebra.TensorProduct.includeLeft t)

variable (k A M N P) in
/-- The action of `t ∈ A ⊗ A` on the outer factors of `M ⊗ (N ⊗ P)` after that of `κ` on `N`. -/
noncomputable def outerAction (t : A ⊗[k] A) (κ : A) :
    Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  tripleAction k A M N P
    (Algebra.TensorProduct.map (.id k A) Algebra.TensorProduct.includeRight t *
      (1 ⊗ₜ[k] (κ ⊗ₜ[k] 1)))

/-- `innerAction` is the action of `t` on `M ⊗ N`, moved along the associativity equivalence. -/
theorem innerAction_assoc (t : A ⊗[k] A) (z : (M ⊗[k] N) ⊗[k] P) :
    innerAction k A M N P t (TensorProduct.assoc k M N P z) =
      TensorProduct.assoc k M N P ((tensorPairAction k M N t).rTensor P z) := by
  rw [innerAction]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, LinearMap.rTensor_add, hs, ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul u w =>
      induction u using TensorProduct.inductionOn with
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
      | tmul x y => simp [tripleAction_tmul]

/-- On pure tensors `outerAction` acts by `t` on the outer factors and by `κ` on the middle one. -/
theorem outerAction_tmul (t : A ⊗[k] A) (κ : A) (x : M) (y : N) (w : P) :
    outerAction k A M N P t κ (x ⊗ₜ (y ⊗ₜ w)) =
      (TensorProduct.mk k N P (κ • y)).lTensor M (tensorPairAction k M P t (x ⊗ₜ w)) := by
  rw [outerAction, map_mul, mul_apply_eq_comp, tripleAction_tmul, one_smul,
    tensorPairAction_tmul, one_smul]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp [tripleAction_tmul]

/-- A formula for `(1 ⊗ Δ) t` gives a formula for the action of `t` on `M ⊗ (N ⊗ P)`. -/
theorem lTensor_tensorPairAction_eq_sum {κ : Type*} {s : Finset κ} {t : A ⊗[k] A}
    {a b : κ → A ⊗[k] A} {c : κ → A}
    (h : Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k A) t = ∑ r ∈ s,
      Algebra.TensorProduct.map (.id k A) Algebra.TensorProduct.includeRight (a r) *
        (1 ⊗ₜ[k] (c r ⊗ₜ[k] 1)) *
          Algebra.TensorProduct.map (.id k A) Algebra.TensorProduct.includeLeft (b r))
    (z : M ⊗[k] Tensor k A N P) :
    (tensorEquiv k A N P).toLinearMap.lTensor M (tensorPairAction k M (Tensor k A N P) t z) =
      (∑ r ∈ s, outerAction k A M N P (a r) (c r) * innerAction k A M N P (b r))
        ((tensorEquiv k A N P).toLinearMap.lTensor M z) := by
  rw [lTensor_tensorPairAction, h, map_sum]
  simp only [map_mul, outerAction, innerAction]

variable (k A M N P) in
/-- The action of `(A ⊗ A) ⊗ A` on `(M ⊗ N) ⊗ P`. -/
noncomputable def tripleAction' :
    (A ⊗[k] A) ⊗[k] A →ₐ[k] Module.End k ((M ⊗[k] N) ⊗[k] P) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (tensorPairAction k M N) (Algebra.lsmul k k P))

/-- On pure tensors `tripleAction'` is `(t ⊗ a) (u ⊗ w) = t u ⊗ a w`. -/
theorem tripleAction'_tmul (t : A ⊗[k] A) (a : A) (u : M ⊗[k] N) (w : P) :
    tripleAction' k A M N P (t ⊗ₜ a) (u ⊗ₜ w) = tensorPairAction k M N t u ⊗ₜ (a • w) := (rfl)

/-- The action of `t` on the `A`-module `M ⊗ N` and `P` is the action of `(Δ ⊗ 1) t` on
`(M ⊗ N) ⊗ P`. -/
theorem rTensor_tensorPairAction (t : A ⊗[k] A) (z : Tensor k A M N ⊗[k] P) :
    (tensorEquiv k A M N).toLinearMap.rTensor P (tensorPairAction k (Tensor k A M N) P t z) =
      tripleAction' k A M N P (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (.id k A) t)
        ((tensorEquiv k A M N).toLinearMap.rTensor P z) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul u w =>
      rw [tensorPairAction_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        Algebra.TensorProduct.map_tmul, tripleAction'_tmul, LinearEquiv.coe_toLinearMap,
        tensorEquiv_smul, tensorAction_apply]
      rfl

variable (k A M N P) in
/-- The action of `t ∈ A ⊗ A` on the last two factors of `(M ⊗ N) ⊗ P`. -/
noncomputable def innerAction' (t : A ⊗[k] A) : Module.End k ((M ⊗[k] N) ⊗[k] P) :=
  tripleAction' k A M N P
    (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (.id k A) t)

variable (k A M N P) in
/-- The action of `t ∈ A ⊗ A` on the outer factors of `(M ⊗ N) ⊗ P` after that of `κ` on `N`. -/
noncomputable def outerAction' (t : A ⊗[k] A) (κ : A) :
    Module.End k ((M ⊗[k] N) ⊗[k] P) :=
  tripleAction' k A M N P
    (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (.id k A) t *
      ((1 ⊗ₜ[k] κ) ⊗ₜ[k] 1))

/-- `innerAction'` is the action of `t` on `N ⊗ P`, moved along the associativity equivalence. -/
theorem innerAction'_assoc_symm (t : A ⊗[k] A) (z : M ⊗[k] (N ⊗[k] P)) :
    innerAction' k A M N P t ((TensorProduct.assoc k M N P).symm z) =
      (TensorProduct.assoc k M N P).symm ((tensorPairAction k N P t).lTensor M z) := by
  rw [innerAction']
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, LinearMap.lTensor_add, hs, ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul x u =>
      induction u using TensorProduct.inductionOn with
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul y w => simp [tripleAction'_tmul]

/-- On pure tensors `outerAction'` acts by `t` on the outer factors and by `κ` on the middle one. -/
theorem outerAction'_tmul (t : A ⊗[k] A) (κ : A) (x : M) (y : N) (w : P) :
    outerAction' k A M N P t κ ((x ⊗ₜ y) ⊗ₜ w) =
      ((TensorProduct.mk k M N).flip (κ • y)).rTensor P (tensorPairAction k M P t (x ⊗ₜ w)) := by
  rw [outerAction', map_mul, mul_apply_eq_comp, tripleAction'_tmul, one_smul,
    tensorPairAction_tmul, one_smul]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp [tripleAction'_tmul]

/-- A formula for `(Δ ⊗ 1) t` gives a formula for the action of `t` on `(M ⊗ N) ⊗ P`. -/
theorem rTensor_tensorPairAction_eq_sum {κ : Type*} {s : Finset κ} {t : A ⊗[k] A}
    {a b : κ → A ⊗[k] A} {c : κ → A}
    (h : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (.id k A) t = ∑ r ∈ s,
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (.id k A)
          (a r) * ((1 ⊗ₜ[k] c r) ⊗ₜ[k] 1) *
        Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (.id k A) (b r))
    (z : Tensor k A M N ⊗[k] P) :
    (tensorEquiv k A M N).toLinearMap.rTensor P (tensorPairAction k (Tensor k A M N) P t z) =
      (∑ r ∈ s, outerAction' k A M N P (a r) (c r) * innerAction' k A M N P (b r))
        ((tensorEquiv k A M N).toLinearMap.rTensor P z) := by
  rw [rTensor_tensorPairAction, h, map_sum]
  simp only [map_mul, outerAction', innerAction']

/-- The associativity equivalence of coproduct tensor products is that of native ones. -/
theorem lTensor_tensorEquiv_assoc (z : Tensor k A (Tensor k A M N) P) :
    (tensorEquiv k A N P).toLinearMap.lTensor M
        (tensorEquiv k A M (Tensor k A N P) (assoc k A M N P z)) =
      TensorProduct.assoc k M N P ((tensorEquiv k A M N).toLinearMap.rTensor P
        (tensorEquiv k A (Tensor k A M N) P z)) := by
  rw [tensorEquiv_assoc, LinearMap.lTensor, LinearMap.rTensor, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearEquiv.comp_symm, LinearMap.id_comp, TensorProduct.map_id,
    LinearMap.id_apply]

/-- The inverse of the associativity equivalence of coproduct tensor products is that of native
ones. -/
theorem rTensor_tensorEquiv_assoc_symm (z : Tensor k A M (Tensor k A N P)) :
    (tensorEquiv k A M N).toLinearMap.rTensor P
        (tensorEquiv k A (Tensor k A M N) P ((assoc k A M N P).symm z)) =
      (TensorProduct.assoc k M N P).symm ((tensorEquiv k A N P).toLinearMap.lTensor M
        (tensorEquiv k A M (Tensor k A N P) z)) := by
  rw [LinearEquiv.eq_symm_apply, ← lTensor_tensorEquiv_assoc, LinearEquiv.apply_symm_apply]

end TripleAction

end BialgebraModule

end TauCeti
