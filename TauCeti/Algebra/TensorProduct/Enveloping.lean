/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Tensoring a bimodule with the algebra over the enveloping algebra

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`. An
`A`-bimodule `M` is a left `Aᵉ`-module by `(a ⊗ op b) m = a m b`, which is Mathlib's
`TensorProduct.Algebra.module`, and a right `Aᵉ`-module by `m (a ⊗ op b) = b m a`. The second
structure is the first one restricted along the swap `(Aᵉ)ᵐᵒᵖ ≃ Aᵉ`, `op (a ⊗ op b) ↦ b ⊗ op a`.

Balancing `M ⊗ A` over `Aᵉ` identifies `m ⊗ a` with `m a ⊗ 1` and `m a ⊗ 1` with `a m ⊗ 1`, so

`M ⊗_{Aᵉ} A ≃ M / [A, M]`, `m ⊗ a ↦ [m a]`,

where `[A, M]` is spanned by the commutators `m a - a m`. For `M = A` this is the cyclic quotient
`A / [A, A]` of `TauCeti.cyclicQuotient`.

## Main definitions

* `TauCeti.envelopingOpEquiv`: the swap `(Aᵉ)ᵐᵒᵖ ≃ₐ[k] Aᵉ`.
* `TauCeti.envelopingRightModule`: the right `Aᵉ`-module structure of a bimodule.
* `TauCeti.bimoduleCommutator`: the submodule `[A, M]`.
* `TauCeti.balancedTensorEnvelopingEquiv`: the equivalence `M ⊗_{Aᵉ} A ≃ M / [A, M]`.

## Main results

* `TauCeti.envelopingRightModule_smul_def`: the right action of `Aᵉ` is the left action along the
  swap.
* `TauCeti.bimoduleCommutator_self`: for `M = A`, the submodule `[A, M]` is
  `TauCeti.commutatorSubmodule`.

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
theorem envelopingOpEquiv_op_tmul (a b : A) :
    envelopingOpEquiv k A (op (a ⊗ₜ op b)) = b ⊗ₜ op a := by
  simp [envelopingOpEquiv]

/-- The inverse of the swap on pure tensors. -/
@[simp]
theorem envelopingOpEquiv_symm_tmul (a b : A) :
    (envelopingOpEquiv k A).symm (a ⊗ₜ op b) = op (b ⊗ₜ op a) := by
  rw [AlgEquiv.symm_apply_eq, envelopingOpEquiv_op_tmul]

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
  -- Mathlib has no lemma for the scalar action of `Module.compHom`; this unfolds it.
  (rfl)

/-- The right action of a pure tensor of the enveloping algebra is `m (a ⊗ op b) = b m a`. -/
theorem envelopingRightModule_op_tmul_smul (a b : A) (m : M) :
    let := envelopingRightModule k A M
    op (a ⊗ₜ[k] op b) • m = b • op a • m := by
  intro
  rw [envelopingRightModule_smul_def, envelopingOpEquiv_op_tmul, TensorProduct.Algebra.smul_def]

variable (A M)

/-- The right module structure of a bimodule over the enveloping algebra is compatible with the
`k`-module structure. -/
theorem isScalarTower_envelopingRightModule :
    let := envelopingRightModule k A M
    IsScalarTower k (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M := by
  let := envelopingRightModule k A M
  refine ⟨fun r e m ↦ ?_⟩
  induction e using MulOpposite.rec' with | _ e
  induction e using TensorProduct.inductionOn with
  | tmul a b =>
    induction b using MulOpposite.rec' with | _ b
    have : SMulCommClass k A M := IsScalarTower.to_smulCommClass
    rw [← op_smul, TensorProduct.smul_tmul']
    simp only [envelopingRightModule_op_tmul_smul, op_smul, smul_assoc, smul_comm b r]
  | add e f he hf => rw [op_add, smul_add, add_smul, he, hf, add_smul, smul_add]

end RightModule

section Commutator

variable (k A M : Type*) [Semiring k] [Semiring A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M]

/-- The submodule `[A, M]` of an `A`-bimodule spanned by the commutators `m a - a m`. -/
def bimoduleCommutator : Submodule k M :=
  Submodule.span k {x | ∃ (a : A) (m : M), x = op a • m - a • m}

/-- The submodule `[A, M]` is spanned by the commutators `m a - a m`. -/
theorem bimoduleCommutator_def :
    bimoduleCommutator k A M = Submodule.span k {x | ∃ (a : A) (m : M), x = op a • m - a • m} :=
  (rfl)

variable {A M}

/-- The commutators `m a - a m` belong to `[A, M]`. -/
@[simp]
theorem op_smul_sub_smul_mem_bimoduleCommutator (a : A) (m : M) :
    op a • m - a • m ∈ bimoduleCommutator k A M :=
  Submodule.subset_span ⟨a, m, rfl⟩

/-- In `M / [A, M]`, `[m a] = [a m]`. -/
theorem mk_op_smul_eq_mk_smul (k : Type*) [Ring k] [Module k M] (a : A) (m : M) :
    (Submodule.Quotient.mk (op a • m) : M ⧸ bimoduleCommutator k A M) =
      Submodule.Quotient.mk (a • m) :=
  (Submodule.Quotient.eq _).2 (op_smul_sub_smul_mem_bimoduleCommutator k a m)

/-- `[A, M]` is contained in a submodule as soon as all commutators are. -/
theorem bimoduleCommutator_le_iff {S : Submodule k M} :
    bimoduleCommutator k A M ≤ S ↔ ∀ (a : A) (m : M), op a • m - a • m ∈ S := by
  rw [bimoduleCommutator_def, Submodule.span_le]
  exact ⟨fun h a m ↦ h ⟨a, m, rfl⟩, by rintro h _ ⟨a, m, rfl⟩; exact h a m⟩

/-- For a symmetric bimodule, such as a commutative algebra, `[A, M] = 0`. -/
theorem bimoduleCommutator_eq_bot (h : ∀ (a : A) (m : M), op a • m = a • m) :
    bimoduleCommutator k A M = ⊥ :=
  le_bot_iff.1 <| (bimoduleCommutator_le_iff k).2 fun a m ↦ by simp [h a m]

/-- For the regular bimodule, `[A, A]` is the span `TauCeti.commutatorSubmodule` of the additive
commutators, so `A / [A, A]` is the cyclic quotient `TauCeti.cyclicQuotient`. -/
@[simp]
theorem bimoduleCommutator_self (k A : Type*) [Semiring k] [Ring A] [Module k A] :
    bimoduleCommutator k A A = commutatorSubmodule k A :=
  le_antisymm ((bimoduleCommutator_le_iff k).2 fun a m ↦ by simp)
    (commutatorSubmodule_le_iff.2 fun m a ↦ by
      simpa using op_smul_sub_smul_mem_bimoduleCommutator k a m)

end Commutator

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
    induction b using MulOpposite.rec' with | _ b
    -- `[(b (m a)) x] = [b ((m a) x)] = [((m a) x) b] = [m (a x b)]`
    rw [envelopingRightModule_op_tmul_smul, TensorProduct.Algebra.smul_def, mulMk_apply,
      mulMk_apply, ← smul_comm b (op x), ← mk_op_smul_eq_mk_smul]
    simp only [smul_smul, op_smul_eq_mul, smul_eq_mul, op_mul, mul_assoc]
  | add e f he hf => rw [op_add, add_smul, map_add, LinearMap.add_apply, he, hf, add_smul, map_add]

private theorem op_smul_tmul_one (a : A) (m : M) :
    BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) (op a • m) (1 : A) =
      BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m a := by
  have h := BalancedTensorProduct.balance k (A ⊗[k] Aᵐᵒᵖ) (a ⊗ₜ[k] op 1) m (1 : A)
  rwa [envelopingRightModule_op_tmul_smul, one_smul, TensorProduct.Algebra.smul_def, op_one,
    one_smul, smul_eq_mul, mul_one] at h

private theorem smul_tmul_one (a : A) (m : M) :
    BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) (a • m) (1 : A) =
      BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m a := by
  have h := BalancedTensorProduct.balance k (A ⊗[k] Aᵐᵒᵖ) (1 ⊗ₜ[k] op a) m (1 : A)
  rwa [envelopingRightModule_op_tmul_smul, op_one, one_smul, TensorProduct.Algebra.smul_def,
    one_smul, op_smul_eq_mul, one_mul] at h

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
      (bimoduleCommutator_le_iff k).2 fun a m ↦ by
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
