/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FiniteDimension.Reduction
public import Mathlib.GroupTheory.Index
public import TauCeti.Analysis.Normed.Group.ResidualStabilizer
public import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Translating a bounded function modulo the open unit ball

If the translates of an integral-valued function into the p-adic numbers
span a space of dimension at most n, its reduction has a stabilizer of finite index
at most p to the power n. This gives a finite quotient set even when the stabilizer
is not normal.
-/

public section

open Module

namespace TauCeti

variable {G : Type*} [Group G]

variable {p : ℕ} [Fact p.Prime] {W : Submodule ℚ_[p] (G → ℚ_[p])}
  (f : G → ℚ_[p]) (hf : ∀ x, ‖f x‖ ≤ 1) (hw : ∀ g : G, (fun x ↦ f (g * x)) ∈ W)

include hf hw

private theorem exists_embedding {s : Finset G}
    (ht : ∀ a ∈ W, (∀ x, ‖a x‖ ≤ 1) → (∀ x ∈ s, ‖a x‖ < 1) → ∀ x, ‖a x‖ < 1) :
    Nonempty ((G ⧸ residualStabilizer f) ↪ (s → ZMod p)) := by
  let code : (G ⧸ residualStabilizer f) → s → ZMod p := fun q x ↦
    PadicInt.toZMod ⟨f (q.out⁻¹ * x.val), hf _⟩
  have hinj : Function.Injective code := by
    intro a b he
    have hh : a.out⁻¹ * b.out ∈ residualStabilizer f := by
      rw [mem_residualStabilizer]
      intro x
      have test (y : G) (hy : y ∈ s) :
          ‖f (a.out⁻¹ * y) - f (b.out⁻¹ * y)‖ < 1 := by
        let u : ℤ_[p] := ⟨f (a.out⁻¹ * y), hf _⟩
        let v : ℤ_[p] := ⟨f (b.out⁻¹ * y), hf _⟩
        have huv : ‖u - v‖ < 1 := by
          rw [PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, sub_eq_zero]
          exact congrFun he ⟨y, hy⟩
        simpa only [PadicInt.norm_def, PadicInt.coe_sub] using huv
      have h := ht _ (W.sub_mem (hw a.out⁻¹) (hw b.out⁻¹))
        (fun y ↦ (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le (hf _) (hf _)))
        test (b.out * x)
      simpa only [Pi.sub_apply, ← mul_assoc, inv_mul_cancel, one_mul] using h
    simpa only [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hh
  exact ⟨⟨code, hinj⟩⟩

variable [FiniteDimensional ℚ_[p] W]

/-- The stabilizer of the reduction has finite index even when the group carries
no topology. -/
theorem finiteIndex_residualStabilizer : (residualStabilizer f).FiniteIndex := by
  obtain ⟨_, _, ht⟩ := W.exists_finset_norm_lt_one
  obtain ⟨e⟩ := exists_embedding f hf hw ht
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_injective _ e.injective)

/-- If all left translates of an integral-valued `f` lie in `W`, the residual stabilizer
of `f` has index at most `p ^ finrank ℚ_[p] W`. -/
theorem index_residualStabilizer_le :
    (residualStabilizer f).index ≤ p ^ finrank ℚ_[p] W := by
  obtain ⟨s, hs, ht⟩ := W.exists_finset_norm_lt_one
  obtain ⟨e⟩ := exists_embedding f hf hw ht
  rw [Subgroup.index_eq_card]
  refine (Nat.card_le_card_of_injective e e.injective).trans ?_
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hs

end TauCeti
