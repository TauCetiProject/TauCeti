/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.UpperLower.Finite
import Mathlib.Order.Hom.Set
import TauCeti.Order.Grade
import TauCeti.Order.UpperLower.Grade

/-!
# Finite lower sets of well-founded orders

Every infinite well-founded partial order has finite lower sets of every finite cardinality.
In a well-order they are linearly ordered by inclusion, so their cardinalities determine
them uniquely. Thus even for a well-order with infinite principal ideals, such as
`WithTop ℕ`, the lattice of finite lower sets has order type `ℕ`.
-/

public section

namespace TauCeti.finiteLowerSets

/-- In an infinite well-founded partial order, there is a finite lower set of each grade. -/
theorem grade_surjective {α : Type*} [PartialOrder α] [WellFoundedLT α] [Infinite α] :
    Function.Surjective (grade ℕ : finiteLowerSets α → ℕ) := by
  intro n
  induction n with
  | zero => exact ⟨⊥, by simp⟩
  | succ n ih =>
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨a, ha, hmin⟩ := exists_minimal_of_wellFoundedLT _ (finite_coe s).exists_notMem
    -- Adjoin a minimal element of the complement.
    have hcov : s.val ⋖ s.val ⊔ LowerSet.Iic a :=
      LowerSet.covBy_sup_Iic_iff.2 ⟨ha, fun b hba ↦ by_contra fun hb ↦
        hba.not_ge (hmin hb hba.le)⟩
    obtain ⟨b, -, heq⟩ := LowerSet.covBy_iff_exists_insert.1 hcov
    have hfin : s.val ⊔ LowerSet.Iic a ∈ finiteLowerSets α :=
      mem_finiteLowerSets.2 (heq ▸ (finite_coe s).insert b)
    have h : s ⋖ (⟨_, hfin⟩ : finiteLowerSets α) := coe_covBy_coe.1 hcov
    exact ⟨_, h.grade_eq_add_one⟩

variable (α : Type*) [LinearOrder α] [WellFoundedLT α] [Infinite α]

/-- Cardinality identifies the finite initial segments of an infinite well-order with `ℕ`. -/
noncomputable def orderIsoNat : finiteLowerSets α ≃o ℕ :=
  StrictMono.orderIsoOfSurjective _ grade_strictMono grade_surjective

/-- Each finite initial segment maps to its cardinality. -/
@[simp]
theorem orderIsoNat_apply (s : finiteLowerSets α) :
    orderIsoNat α s = ((s : LowerSet α) : Set α).ncard := by
  simp [orderIsoNat]

/-- The initial segment corresponding to `n` has exactly `n` elements. -/
@[simp]
theorem ncard_orderIsoNat_symm_apply (n : ℕ) :
    (((orderIsoNat α).symm n : LowerSet α) : Set α).ncard = n := by
  rw [← orderIsoNat_apply, OrderIso.apply_symm_apply]

end TauCeti.finiteLowerSets
