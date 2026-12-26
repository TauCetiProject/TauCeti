/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Cyclic

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Data.ZMod.Quotient.Group
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Tests: balanced tensor products of cyclic abelian groups

This file tests the formula `(A ⧸ I) ⊗_A (A ⧸ K) ≃+ A ⧸ (I + K)` for a right ideal `I` and a left
ideal `K` (`TauCeti.BalancedTensorProduct.quotTensorQuotEquivQuotSup`) over `A = ℤ`.

* For integers `m` and `n`, `ℤ ⧸ m ⊗_ℤ ℤ ⧸ n` is isomorphic to `ZMod (gcd(m, n))`, since
  `mℤ + nℤ = gcd(m, n) ℤ`: it is cyclic of order `gcd(m, n)`, and infinite cyclic when
  `m = n = 0`.
* Tensoring with `ℤ ⧸ 2` does not preserve injections: the inclusion `2ℤ → ℤ` becomes the zero
  map `ℤ ⧸ 2 ⊗_ℤ 2ℤ → ℤ ⧸ 2 ⊗_ℤ ℤ`, although `ℤ ⧸ 2 ⊗_ℤ 2ℤ` is `ℤ ⧸ 2`, so `ℤ ⧸ 2` is not flat.
-/

public section

noncomputable section

namespace TauCeti

open BalancedTensorProduct

/-- `mℤ + nℤ = gcd(m, n) ℤ`, for `mℤ` written as a right ideal. -/
private theorem toAddSubgroup_span_sup_span (m n : ℤ) :
    (Submodule.span ℤᵐᵒᵖ {m} : Submodule ℤᵐᵒᵖ ℤ).toAddSubgroup ⊔ (Ideal.span {n}).toAddSubgroup =
      AddSubgroup.zmultiples (m.gcd n : ℤ) := by
  rw [toAddSubgroup_span_mulOpposite_singleton, Ideal.span_singleton_toAddSubgroup_eq_zmultiples,
    Ideal.span_singleton_toAddSubgroup_eq_zmultiples, Int.zmultiples_sup]

/-- **Tensor product of cyclic abelian groups.** For all integers `m` and `n`,
`ℤ ⧸ m ⊗_ℤ ℤ ⧸ n` is isomorphic to `ZMod (gcd(m, n))`, the class of `1 ⊗ 1` corresponding to `1`.
It is cyclic of order `gcd(m, n)`, and infinite cyclic when `m = n = 0`. -/
theorem exists_balancedTensorProductIntQuotientEquiv_tmul_one_one (m n : ℤ) :
    ∃ e : BalancedTensorProduct ℤ ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {m}) (ℤ ⧸ Ideal.span {n}) ≃+
        ZMod (m.gcd n),
      e (tmul ℤ ℤ (Submodule.Quotient.mk 1) (Submodule.Quotient.mk 1)) = 1 := by
  let e₁ : BalancedTensorProduct ℤ ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {m}) (ℤ ⧸ Ideal.span {n}) ≃+
      ℤ ⧸ AddSubgroup.zmultiples (m.gcd n : ℤ) :=
    (quotTensorQuotEquivQuotSup _ _).trans
      (QuotientAddGroup.quotientAddEquivOfEq (toAddSubgroup_span_sup_span m n))
  refine ⟨e₁.trans (Int.quotientZMultiplesNatEquivZMod _), ?_⟩
  have h : e₁ (tmul ℤ ℤ (Submodule.Quotient.mk 1) (Submodule.Quotient.mk 1)) =
      ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (m.gcd n : ℤ)) := by
    simp only [e₁, AddEquiv.trans_apply, quotTensorQuotEquivQuotSup_mk_tmul_mk, mul_one,
      QuotientAddGroup.quotientAddEquivOfEq_mk]
  rw [AddEquiv.trans_apply, h, Int.quotientZMultiplesNatEquivZMod_mk, Int.cast_one]

/-- **Tensoring with `ℤ ⧸ 2` kills the inclusion `2ℤ → ℤ`**: every `x ⊗ 2d` is `2x ⊗ d = 0`. -/
theorem lTensor_span_two_subtype_eq_zero :
    lTensor ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}) (Ideal.span {(2 : ℤ)}).subtype = 0 := by
  refine hom_ext fun x c ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  -- Move the factor `2` of `d * 2` across the tensor, where it kills the class of `a`.
  have h2 : MulOpposite.op (2 : ℤ) • (Submodule.Quotient.mk a :
      ℤ ⧸ Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have := Submodule.smul_mem (Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}) (MulOpposite.op a)
      (Submodule.mem_span_singleton_self 2)
    simpa [MulOpposite.smul_eq_mul_unop, mul_comm] using this
  rw [lTensor_tmul, LinearMap.zero_apply, Submodule.subtype_apply, Submodule.coe_mk, mul_comm,
    ← smul_eq_mul, ← balance, h2, zero_tmul]

/-- **`ℤ ⧸ 2 ⊗_ℤ 2ℤ` is `ℤ ⧸ 2`**, although tensoring the inclusion `2ℤ → ℤ` with `ℤ ⧸ 2` gives
the zero map (`TauCeti.lTensor_span_two_subtype_eq_zero`). -/
theorem nonempty_balancedTensorProductIntQuotientTwoSpanEquiv :
    Nonempty (BalancedTensorProduct ℤ ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {(2 : ℤ)})
      (Ideal.span {2} : Ideal ℤ) ≃+ ZMod 2) := by
  -- `2ℤ ≅ ℤ ≅ ℤ ⧸ 0` as left modules, and `ℤ ⧸ 2 ⊗_ℤ ℤ ⧸ 0 ≅ ℤ ⧸ (2ℤ + 0)`.
  let g : (Ideal.span {2} : Ideal ℤ) ≃ₗ[ℤ] ℤ ⧸ (⊥ : Ideal ℤ) :=
    (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ 2 two_ne_zero).symm.trans
      (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  have h : (Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}).toAddSubgroup ⊔ (⊥ : Ideal ℤ).toAddSubgroup =
      AddSubgroup.zmultiples ((2 : ℕ) : ℤ) := by
    rw [← Ideal.span_singleton_zero, toAddSubgroup_span_sup_span]
    -- `gcd 2 0` computes to `2`.
    rfl
  let e₁ : BalancedTensorProduct ℤ ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {(2 : ℤ)})
      (Ideal.span {2} : Ideal ℤ) ≃+
      BalancedTensorProduct ℤ ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}) (ℤ ⧸ (⊥ : Ideal ℤ)) :=
    (congr (LinearEquiv.refl ℤ _) g (fun _ _ ↦ rfl) g.map_smul).toAddEquiv
  let e₂ : BalancedTensorProduct ℤ ℤ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}) (ℤ ⧸ (⊥ : Ideal ℤ)) ≃+
      ℤ ⧸ AddSubgroup.zmultiples ((2 : ℕ) : ℤ) :=
    (quotTensorQuotEquivQuotSup _ _).trans (QuotientAddGroup.quotientAddEquivOfEq h)
  exact ⟨e₁.trans (e₂.trans (Int.quotientZMultiplesNatEquivZMod 2))⟩

end TauCeti
