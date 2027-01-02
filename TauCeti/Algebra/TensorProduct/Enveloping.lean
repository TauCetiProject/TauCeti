/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Algebra.BimoduleCommutator
public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.RingTheory.TensorProduct.Enveloping

/-!
# Tensoring a bimodule with the algebra over the enveloping algebra

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`. An
`A`-bimodule `M` is a left `Aᵉ`-module by `(a ⊗ op b) m = a m b`, which is Mathlib's
`TensorProduct.Algebra.module`, and a right `Aᵉ`-module by `m (a ⊗ op b) = b m a`. The second
structure is the first one restricted along the swap `(Aᵉ)ᵐᵒᵖ ≃ Aᵉ`, `op (a ⊗ op b) ↦ b ⊗ op a`.

Balancing `M ⊗ A` over `Aᵉ` identifies `m ⊗ a` with `m a ⊗ 1` and `m a ⊗ 1` with `a m ⊗ 1`, so

`M ⊗_{Aᵉ} A ≃ M / [A, M]`, `m ⊗ a ↦ [m a]`,

where `[A, M]` is the submodule `TauCeti.bimoduleCommutator` spanned by the commutators `m a - a m`.
For `M = A` this is the cyclic quotient `A / [A, A]` of `TauCeti.cyclicQuotient`.

## Main definitions

* `TauCeti.envelopingOpEquiv`: the swap `(Aᵉ)ᵐᵒᵖ ≃ₐ[k] Aᵉ`.
* `TauCeti.envelopingRightModule`: the right `Aᵉ`-module structure of a bimodule.
* `TauCeti.envelopingRightHom`: a homomorphism of bimodules, as a linear map of right
  `Aᵉ`-modules.
* `TauCeti.balancedTensorEnvelopingEquiv`: the equivalence `M ⊗_{Aᵉ} A ≃ M / [A, M]`.

## Main results

* `TauCeti.envelopingRightModule_smul_def`: the right action of `Aᵉ` is the left action along the
  swap.
* `TauCeti.envelopingRightModule_op_smul_eq_lmulOp_smul`: when `A` is commutative and acts in the
  same way on both sides of `M`, the right action of `Aᵉ` is through its multiplication map to `A`.
* `TauCeti.balancedTensorEnvelopingEquiv_tmul`, `TauCeti.balancedTensorEnvelopingEquiv_symm_mk`:
  the equivalence sends `m ⊗ a` to `[m a]`, and its inverse sends `[m]` to `m ⊗ 1`.

## References

* V. Ginzburg, *Lectures on Noncommutative Geometry*, arXiv:math/0506603, §§4.2, 5.1.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

section Swap

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]

/-- The swap `(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ ≃ₐ[k] A ⊗[k] Aᵐᵒᵖ`, `op (a ⊗ op b) ↦ b ⊗ op a`, of the enveloping
algebra. -/
def envelopingOpEquiv : (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ ≃ₐ[k] A ⊗[k] Aᵐᵒᵖ :=
  (Algebra.TensorProduct.opAlgEquiv k k A Aᵐᵒᵖ).symm.trans <|
    (Algebra.TensorProduct.congr .refl (AlgEquiv.opOp k A).symm).trans
      (Algebra.TensorProduct.comm k Aᵐᵒᵖ A)

variable {k A}

/-- The swap on pure tensors. -/
@[simp]
theorem envelopingOpEquiv_op_tmul (a : A) (b : Aᵐᵒᵖ) :
    envelopingOpEquiv k A (op (a ⊗ₜ b)) = b.unop ⊗ₜ op a := by
  simp [envelopingOpEquiv]

/-- The inverse of the swap on pure tensors. -/
@[simp]
theorem envelopingOpEquiv_symm_tmul (a : A) (b : Aᵐᵒᵖ) :
    (envelopingOpEquiv k A).symm (a ⊗ₜ b) = op (b.unop ⊗ₜ op a) := by
  rw [AlgEquiv.symm_apply_eq, envelopingOpEquiv_op_tmul, unop_op, op_unop]

end Swap

section RightModule

variable (k A M : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- The right module structure `m (a ⊗ op b) = b m a` of an `A`-bimodule over the enveloping
algebra. It is the left structure `TensorProduct.Algebra.module` restricted along the swap
`TauCeti.envelopingOpEquiv`. Like that structure, it is not an instance. -/
abbrev envelopingRightModule : Module (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M :=
  letI : Module (A ⊗[k] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  Module.compHom M (envelopingOpEquiv k A : (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ →+* A ⊗[k] Aᵐᵒᵖ)

variable {A M}

/-- The right action of the enveloping algebra is its left action `TensorProduct.Algebra.module`
along the swap: `m e` is the swap of `e` acting on `m`. -/
theorem envelopingRightModule_smul_def (e : (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ) (m : M) :
    let := envelopingRightModule k A M
    let : Module (A ⊗[k] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
    e • m = envelopingOpEquiv k A e • m :=
  let : Module (A ⊗[k] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  MulAction.compHom_smul_def
    (envelopingOpEquiv k A : (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ →* A ⊗[k] Aᵐᵒᵖ) e m

/-- The right action of a pure tensor of the enveloping algebra is `m (a ⊗ op b) = b m a`. -/
@[simp]
theorem envelopingRightModule_op_tmul_smul (a : A) (b : Aᵐᵒᵖ) (m : M) :
    let := envelopingRightModule k A M
    op (a ⊗ₜ[k] b) • m = b.unop • op a • m := by
  intro
  rw [envelopingRightModule_smul_def, envelopingOpEquiv_op_tmul, TensorProduct.Algebra.smul_def]

/-- If `A` is commutative and its left and right actions on `M` agree, the right action of the
enveloping algebra on `M` is through the multiplication map `Aᵉ → A`. -/
theorem envelopingRightModule_op_smul_eq_lmulOp_smul {A M : Type*} [CommSemiring A] [Algebra k A]
    [AddCommMonoid M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
    [IsScalarTower k Aᵐᵒᵖ M] [IsCentralScalar A M] (e : A ⊗[k] Aᵐᵒᵖ) (m : M) :
    let := envelopingRightModule k A M
    op e • m = Algebra.TensorProduct.lmulOp k A e • m := by
  intro
  induction e using TensorProduct.inductionOn with
  | tmul a b =>
    rw [envelopingRightModule_op_tmul_smul, Algebra.TensorProduct.lmulOp_apply_tmul,
      op_smul_eq_smul, smul_smul, mul_comm]
  | add e e' he he' => rw [op_add, add_smul, he, he', map_add, add_smul]

variable (A M)

/-- The right module structure of a bimodule over the enveloping algebra is compatible with the
`k`-module structure. For the left structure this is
`TauCeti.Algebra.TensorProduct.isScalarTower_module`. -/
theorem isScalarTower_envelopingRightModule :
    let := envelopingRightModule k A M
    IsScalarTower k (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M := by
  let := envelopingRightModule k A M
  let : Module (A ⊗[k] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  have := Algebra.TensorProduct.isScalarTower_module (k := k) (A := A) (B := Aᵐᵒᵖ) M
  refine ⟨fun r e m ↦ ?_⟩
  rw [envelopingRightModule_smul_def, envelopingRightModule_smul_def, map_smul, smul_assoc]

section Hom

variable {A M}
variable {N : Type*} [AddCommMonoid N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

attribute [local instance] envelopingRightModule

variable {k}

/-- A homomorphism of `A`-bimodules, that is, a `k`-linear map commuting with the left and the
right action of `A`, as a linear map of right modules over the enveloping algebra. -/
def envelopingRightHom (f : M →ₗ[k] N) (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op a • f m) : M →ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] N where
  __ := f
  map_smul' e m := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, RingHom.id_apply]
    induction e using MulOpposite.rec' with
    | h e =>
      induction e using TensorProduct.inductionOn with
      | tmul a b =>
        rw [envelopingRightModule_op_tmul_smul, envelopingRightModule_op_tmul_smul, hl, hr]
      | add e e' he he' => rw [op_add, add_smul, add_smul, map_add, he, he']

@[simp]
theorem envelopingRightHom_apply (f : M →ₗ[k] N) (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op a • f m) (m : M) :
    envelopingRightHom f hl hr m = f m :=
  (rfl)

/-- As a `k`-linear map, `envelopingRightHom f` is `f`. -/
@[simp]
theorem restrictScalars_envelopingRightHom
    [LinearMap.CompatibleSMul M N k (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op a • f m) :
    (envelopingRightHom f hl hr).restrictScalars k = f :=
  (rfl)

variable (f : M →ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] N)

/-- A linear map of right modules over the enveloping algebra commutes with the left action
of `A`. -/
theorem _root_.LinearMap.map_smul_left_of_envelopingRightModule (a : A) (m : M) :
    f (a • m) = a • f m := by
  have h := f.map_smul (op (1 ⊗ₜ[k] op a)) m
  simpa only [envelopingRightModule_op_tmul_smul, unop_op, op_one, one_smul] using h

/-- A linear map of right modules over the enveloping algebra commutes with the right action
of `A`. -/
theorem _root_.LinearMap.map_smul_right_of_envelopingRightModule (a : A) (m : M) :
    f (op a • m) = op a • f m := by
  have h := f.map_smul (op (a ⊗ₜ[k] 1)) m
  simpa only [envelopingRightModule_op_tmul_smul, unop_one, one_smul] using h

end Hom

end RightModule

section Balanced

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

-- The two structures over the enveloping algebra used in `M ⊗_{Aᵉ} A`: `(a ⊗ op b) x = a x b`
-- on `A` and `m (a ⊗ op b) = b m a` on `M`.
attribute [local instance] instModuleTensorProductMop envelopingRightModule

/-- The map `M × A → M / [A, M]`, `(m, a) ↦ [m a]`. -/
private def mulMk : M →ₗ[k] A →ₗ[k] M ⧸ bimoduleCommutator k A M :=
  ((Algebra.lsmul k k M).toLinearMap ∘ₗ (opLinearEquiv k (M := A)).toLinearMap).flip.compr₂
    (bimoduleCommutator k A M).mkQ

variable {k A M} in
omit [IsScalarTower k A M] [SMulCommClass A Aᵐᵒᵖ M] in
private theorem mulMk_apply (m : M) (a : A) :
    mulMk k A M m a = Submodule.Quotient.mk (op a • m) := by
  simp [mulMk]

private theorem mulMk_balanced (e : A ⊗[k] Aᵐᵒᵖ) (m : M) (x : A) :
    mulMk k A M (op e • m) x = mulMk k A M m (e • x) := by
  induction e using TensorProduct.inductionOn with
  | tmul a b =>
    -- For `b = op c`: `[(c (m a)) x] = [c ((m a) x)] = [((m a) x) c] = [m (a x c)]`.
    rw [envelopingRightModule_op_tmul_smul, TensorProduct.Algebra.smul_def, mulMk_apply,
      mulMk_apply, ← smul_comm b.unop (op x), ← mk_op_smul_eq_mk_smul]
    simp only [smul_smul, smul_eq_mul_unop, smul_eq_mul, op_mul, op_unop, mul_assoc]
  | add e f he hf => simp [add_smul, he, hf]

private theorem op_smul_tmul_one (a : A) (m : M) :
    BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) (op a • m) (1 : A) =
      BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m a := by
  have h := BalancedTensorProduct.balance k (A ⊗[k] Aᵐᵒᵖ) (a ⊗ₜ[k] op 1) m (1 : A)
  simpa [TensorProduct.Algebra.smul_def] using h

private theorem smul_tmul_one (a : A) (m : M) :
    BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) (a • m) (1 : A) =
      BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m a := by
  have h := BalancedTensorProduct.balance k (A ⊗[k] Aᵐᵒᵖ) (1 ⊗ₜ[k] op a) m (1 : A)
  simpa [TensorProduct.Algebra.smul_def] using h

/-- **The tensor product of a bimodule with the algebra over the enveloping algebra**:
`M ⊗_{Aᵉ} A ≃ M / [A, M]`, `m ⊗ a ↦ [m a]`, with inverse `[m] ↦ m ⊗ 1`.

Here `M` is a right module over `Aᵉ = A ⊗[k] Aᵐᵒᵖ` by `TauCeti.envelopingRightModule`, and `A` is a
left `Aᵉ`-module by `instModuleTensorProductMop`. Neither is a global instance, so a file that uses
this equivalence or its lemmas has to enable both, with
`attribute [local instance] instModuleTensorProductMop envelopingRightModule`. -/
def balancedTensorEnvelopingEquiv :
    BalancedTensorProduct k (A ⊗[k] Aᵐᵒᵖ) M A ≃ₗ[k] M ⧸ bimoduleCommutator k A M :=
  .ofLinearMap
    (BalancedTensorProduct.lift (mulMk k A M) (mulMk_balanced k A M))
    ((bimoduleCommutator k A M).liftQ ((BalancedTensorProduct.mk k (A ⊗[k] Aᵐᵒᵖ)).flip 1) <|
      (bimoduleCommutator_le_ker_iff _).2 fun a m ↦ by
        simp [op_smul_tmul_one, smul_tmul_one])
    (by
      ext m
      simp [mulMk_apply])
    (by
      refine BalancedTensorProduct.hom_ext fun m a ↦ ?_
      simp [mulMk_apply, op_smul_tmul_one])

variable {k A M}

/-- The equivalence `M ⊗_{Aᵉ} A ≃ M / [A, M]` sends `m ⊗ a` to `[m a]`. -/
@[simp]
theorem balancedTensorEnvelopingEquiv_tmul (m : M) (a : A) :
    balancedTensorEnvelopingEquiv k A M (BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m a) =
      Submodule.Quotient.mk (op a • m) := by
  simp [balancedTensorEnvelopingEquiv, mulMk_apply]

/-- The inverse of `M ⊗_{Aᵉ} A ≃ M / [A, M]` sends `[m]` to `m ⊗ 1`. -/
@[simp]
theorem balancedTensorEnvelopingEquiv_symm_mk (m : M) :
    (balancedTensorEnvelopingEquiv k A M).symm (Submodule.Quotient.mk m) =
      BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m 1 := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end Balanced

end TauCeti
