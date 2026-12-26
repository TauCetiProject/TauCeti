/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.TensorProduct.External.Basic

/-!
# Actions of triple tensors on tensor products of modules

Let `A`, `B` and `C` be algebras over a commutative semiring `k`, and let `M`, `N` and `P` be
modules over them. The algebra `A ⊗ (B ⊗ C)` acts on `M ⊗ (N ⊗ P)`, and `(A ⊗ B) ⊗ C` acts on
`(M ⊗ N) ⊗ P`. Both actions are cases of `TauCeti.BialgebraModule.tensorPairAction`, where the
tensor product of two of the algebras acts on that of their modules by the external action. This
file restricts them to the subalgebras of tensors which are `1` in one or two of the factors.

If `A` is a bialgebra and `M`, `N` and `P` are `A`-modules, then `N ⊗ P` and `M ⊗ N` are `A`-modules
through the coproduct `Δ`. The action of `t ∈ A ⊗ A` on `M` and `N ⊗ P`, or on `M ⊗ N` and `P`, is
the action of `(1 ⊗ Δ) t` or `(Δ ⊗ 1) t`. If these are sums of products of an element in the outer
factors, one in the middle factor and one in two adjacent factors, so is the action of `t`. The
quasi-R-matrix of a quantized enveloping algebra has coproducts of this form.

## Main definitions

The subscripts say on which of the three factors a map acts.

* `TauCeti.BialgebraModule.action₁₂`, `TauCeti.BialgebraModule.action₁₃`,
  `TauCeti.BialgebraModule.action₂`: the actions of `A ⊗ B`, `A ⊗ C` and `B` on `M ⊗ (N ⊗ P)`.
* `TauCeti.BialgebraModule.action₂₃`, `TauCeti.BialgebraModule.action₁₃'`,
  `TauCeti.BialgebraModule.action₂'`: the actions of `B ⊗ C`, `A ⊗ C` and `B` on `(M ⊗ N) ⊗ P`.

## Main results

* `TauCeti.BialgebraModule.lTensor_tensorPairAction`,
  `TauCeti.BialgebraModule.rTensor_tensorPairAction`: the action of `t` through the coproduct on one
  factor is the action of `(1 ⊗ Δ) t` or `(Δ ⊗ 1) t`.
* `TauCeti.BialgebraModule.lTensor_tensorPairAction_eq_sum`: if `(1 ⊗ Δ) t` is a sum of products
  `a₁₃ * c₂ * b₁₂`, then `t` acts by the sum of the `action₁₃ a * action₂ c * action₁₂ b`.
* `TauCeti.BialgebraModule.rTensor_tensorPairAction_eq_sum`: if `(Δ ⊗ 1) t` is a sum of products
  `a₁₃ * c₂ * b₂₃`, then `t` acts by the sum of the `action₁₃' a * action₂' c * action₂₃ b`.
-/

public section

open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TauCeti.Algebra.TensorProduct.External

namespace TauCeti

namespace BialgebraModule

section Algebra

variable (k A B C M N P : Type*) [CommSemiring k]
  [Semiring A] [Algebra k A] [Semiring B] [Algebra k B] [Semiring C] [Algebra k C]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommMonoid N] [Module k N] [Module B N] [IsScalarTower k B N]
  [AddCommMonoid P] [Module k P] [Module C P] [IsScalarTower k C P]

/-- The action of `A ⊗ B` on the first two factors of `M ⊗ (N ⊗ P)`. -/
noncomputable def action₁₂ : A ⊗[k] B →ₐ[k] Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  (tensorPairAction (B := B ⊗[k] C) k M (N ⊗[k] P)).comp
    (Algebra.TensorProduct.map (.id k A) includeLeft)

/-- The action of `A ⊗ C` on the outer factors of `M ⊗ (N ⊗ P)`. -/
noncomputable def action₁₃ : A ⊗[k] C →ₐ[k] Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  (tensorPairAction (B := B ⊗[k] C) k M (N ⊗[k] P)).comp
    (Algebra.TensorProduct.map (.id k A) includeRight)

/-- The action of `B` on the middle factor of `M ⊗ (N ⊗ P)`. -/
noncomputable def action₂ : B →ₐ[k] Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  (tensorPairAction (A := A) (B := B ⊗[k] C) k M (N ⊗[k] P)).comp (includeRight.comp includeLeft)

/-- The action of `B ⊗ C` on the last two factors of `(M ⊗ N) ⊗ P`. -/
noncomputable def action₂₃ : B ⊗[k] C →ₐ[k] Module.End k ((M ⊗[k] N) ⊗[k] P) :=
  (tensorPairAction (A := A ⊗[k] B) k (M ⊗[k] N) P).comp
    (Algebra.TensorProduct.map includeRight (.id k C))

/-- The action of `A ⊗ C` on the outer factors of `(M ⊗ N) ⊗ P`. -/
noncomputable def action₁₃' : A ⊗[k] C →ₐ[k] Module.End k ((M ⊗[k] N) ⊗[k] P) :=
  (tensorPairAction (A := A ⊗[k] B) k (M ⊗[k] N) P).comp
    (Algebra.TensorProduct.map includeLeft (.id k C))

/-- The action of `B` on the middle factor of `(M ⊗ N) ⊗ P`. -/
noncomputable def action₂' : B →ₐ[k] Module.End k ((M ⊗[k] N) ⊗[k] P) :=
  (tensorPairAction (A := A ⊗[k] B) (B := C) k (M ⊗[k] N) P).comp (includeLeft.comp includeRight)

variable {k A B C M N P}

/-- On `x ⊗ (y ⊗ w)`, `action₁₂` is the action of `t` on `x ⊗ y`. -/
@[simp]
theorem action₁₂_tmul (t : A ⊗[k] B) (x : M) (y : N) (w : P) :
    action₁₂ k A B C M N P t (x ⊗ₜ (y ⊗ₜ w)) =
      TensorProduct.assoc k M N P (tensorPairAction k M N t (x ⊗ₜ y) ⊗ₜ w) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hs, ht]
  | tmul a b => simp [action₁₂]

/-- On `x ⊗ (y ⊗ w)`, `action₁₃` is the action of `t` on `x ⊗ w`, with `y` in the middle. -/
@[simp]
theorem action₁₃_tmul (t : A ⊗[k] C) (x : M) (y : N) (w : P) :
    action₁₃ k A B C M N P t (x ⊗ₜ (y ⊗ₜ w)) =
      (TensorProduct.mk k N P y).lTensor M (tensorPairAction k M P t (x ⊗ₜ w)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a c => simp [action₁₃]

/-- `action₂` acts on the middle factor of `x ⊗ (y ⊗ w)`. -/
@[simp]
theorem action₂_tmul (b : B) (x : M) (y : N) (w : P) :
    action₂ k A B C M N P b (x ⊗ₜ (y ⊗ₜ w)) = x ⊗ₜ ((b • y) ⊗ₜ w) := by
  simp [action₂]

/-- On `(x ⊗ y) ⊗ w`, `action₂₃` is the action of `t` on `y ⊗ w`. -/
@[simp]
theorem action₂₃_tmul (t : B ⊗[k] C) (x : M) (y : N) (w : P) :
    action₂₃ k A B C M N P t ((x ⊗ₜ y) ⊗ₜ w) =
      (TensorProduct.assoc k M N P).symm (x ⊗ₜ tensorPairAction k N P t (y ⊗ₜ w)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hs, ht]
  | tmul b c => simp [action₂₃]

/-- On `(x ⊗ y) ⊗ w`, `action₁₃'` is the action of `t` on `x ⊗ w`, with `y` in the middle. -/
@[simp]
theorem action₁₃'_tmul (t : A ⊗[k] C) (x : M) (y : N) (w : P) :
    action₁₃' k A B C M N P t ((x ⊗ₜ y) ⊗ₜ w) =
      ((TensorProduct.mk k M N).flip y).rTensor P (tensorPairAction k M P t (x ⊗ₜ w)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a c => simp [action₁₃']

/-- `action₂'` acts on the middle factor of `(x ⊗ y) ⊗ w`. -/
@[simp]
theorem action₂'_tmul (b : B) (x : M) (y : N) (w : P) :
    action₂' k A B C M N P b ((x ⊗ₜ y) ⊗ₜ w) = (x ⊗ₜ (b • y)) ⊗ₜ w := by
  simp [action₂']

/-- `action₁₂` is the action of `t` on `M ⊗ N`, moved along the associativity equivalence. -/
theorem action₁₂_assoc (t : A ⊗[k] B) (z : (M ⊗[k] N) ⊗[k] P) :
    action₁₂ k A B C M N P t (TensorProduct.assoc k M N P z) =
      TensorProduct.assoc k M N P ((tensorPairAction k M N t).rTensor P z) := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul u w =>
    induction u using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    | tmul x y => simp

/-- `action₂₃` is the action of `t` on `N ⊗ P`, moved along the associativity equivalence. -/
theorem action₂₃_assoc_symm (t : B ⊗[k] C) (z : M ⊗[k] (N ⊗[k] P)) :
    action₂₃ k A B C M N P t ((TensorProduct.assoc k M N P).symm z) =
      (TensorProduct.assoc k M N P).symm ((tensorPairAction k N P t).lTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul x u =>
    induction u using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul y w => simp

end Algebra

section Bialgebra

variable {k A M N P : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- The action of `t` on `M` and the `A`-module `N ⊗ P` is the action of `(1 ⊗ Δ) t` on
`M ⊗ (N ⊗ P)`. -/
theorem lTensor_tensorPairAction (t : A ⊗[k] A) (z : M ⊗[k] Tensor k A N P) :
    (tensorEquiv k A N P).toLinearMap.lTensor M (tensorPairAction k M (Tensor k A N P) t z) =
      tensorPairAction k M (N ⊗[k] P)
        (Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k A) t)
        ((tensorEquiv k A N P).toLinearMap.lTensor M z) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul x u =>
      rw [tensorPairAction_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        Algebra.TensorProduct.map_tmul, tensorPairAction_tmul, LinearEquiv.coe_toLinearMap,
        tensorEquiv_smul, tensorAction_apply, smul_eq_tensorPairAction, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply]

/-- Suppose that `(1 ⊗ Δ) t` is a sum over `r` of products of `a r` in the outer factors, `c r` in
the middle factor and `b r` in the first two factors. Then `t` acts on `M` and the `A`-module
`N ⊗ P` as the sum of the `action₁₃ (a r) * action₂ (c r) * action₁₂ (b r)`. -/
theorem lTensor_tensorPairAction_eq_sum {κ : Type*} {s : Finset κ} {t : A ⊗[k] A}
    {a b : κ → A ⊗[k] A} {c : κ → A}
    (h : Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k A) t = ∑ r ∈ s,
      Algebra.TensorProduct.map (.id k A) includeRight (a r) * (1 ⊗ₜ[k] (c r ⊗ₜ[k] 1)) *
        Algebra.TensorProduct.map (.id k A) includeLeft (b r))
    (z : M ⊗[k] Tensor k A N P) :
    (tensorEquiv k A N P).toLinearMap.lTensor M (tensorPairAction k M (Tensor k A N P) t z) =
      (∑ r ∈ s, action₁₃ k A A A M N P (a r) * action₂ k A A A M N P (c r) *
        action₁₂ k A A A M N P (b r)) ((tensorEquiv k A N P).toLinearMap.lTensor M z) := by
  rw [lTensor_tensorPairAction, h, map_sum]
  simp only [map_mul, action₁₃, action₂, action₁₂, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

/-- The action of `t` on the `A`-module `M ⊗ N` and `P` is the action of `(Δ ⊗ 1) t` on
`(M ⊗ N) ⊗ P`. -/
theorem rTensor_tensorPairAction (t : A ⊗[k] A) (z : Tensor k A M N ⊗[k] P) :
    (tensorEquiv k A M N).toLinearMap.rTensor P (tensorPairAction k (Tensor k A M N) P t z) =
      tensorPairAction k (M ⊗[k] N) P
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (.id k A) t)
        ((tensorEquiv k A M N).toLinearMap.rTensor P z) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul u w =>
      rw [tensorPairAction_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        Algebra.TensorProduct.map_tmul, tensorPairAction_tmul, LinearEquiv.coe_toLinearMap,
        tensorEquiv_smul, tensorAction_apply, smul_eq_tensorPairAction, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply]

/-- Suppose that `(Δ ⊗ 1) t` is a sum over `r` of products of `a r` in the outer factors, `c r` in
the middle factor and `b r` in the last two factors. Then `t` acts on the `A`-module `M ⊗ N` and `P`
as the sum of the `action₁₃' (a r) * action₂' (c r) * action₂₃ (b r)`. -/
theorem rTensor_tensorPairAction_eq_sum {κ : Type*} {s : Finset κ} {t : A ⊗[k] A}
    {a b : κ → A ⊗[k] A} {c : κ → A}
    (h : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (.id k A) t = ∑ r ∈ s,
      Algebra.TensorProduct.map (includeLeft : A →ₐ[k] A ⊗[k] A) (.id k A) (a r) *
          ((1 ⊗ₜ[k] c r) ⊗ₜ[k] 1) *
        Algebra.TensorProduct.map includeRight (.id k A) (b r))
    (z : Tensor k A M N ⊗[k] P) :
    (tensorEquiv k A M N).toLinearMap.rTensor P (tensorPairAction k (Tensor k A M N) P t z) =
      (∑ r ∈ s, action₁₃' k A A A M N P (a r) * action₂' k A A A M N P (c r) *
        action₂₃ k A A A M N P (b r)) ((tensorEquiv k A M N).toLinearMap.rTensor P z) := by
  rw [rTensor_tensorPairAction, h, map_sum]
  simp only [map_mul, action₁₃', action₂', action₂₃, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

end Bialgebra

end BialgebraModule

end TauCeti
