/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Secant
import TauCeti.RingTheory.KrullDimension.Module
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Examples of CM-secant sequences

Both `[X]` and `[X²]` are CM-secant on `ℚ⟦X⟧`; the entry need not be a uniformizer.
The empty list is CM-secant on a field and on the zero module, while `[0]` fails on a field
because it does not lower support dimension. Parameter completion preserves the given prefix.
-/

public section

open TauCeti Module IsLocalRing PowerSeries RingTheory.Sequence

example {n : ℕ} (hn : n ≠ 0) :
    IsCMSecant ℚ⟦X⟧ [(X : ℚ⟦X⟧) ^ n] := by
  have hCM : Module.IsCohenMacaulay ℚ⟦X⟧ ℚ⟦X⟧ :=
    isCohenMacaulay_self_of_isDomain_of_krullDimLE_one
  have hX : (X : ℚ⟦X⟧) ∈ maximalIdeal ℚ⟦X⟧ := by
    simp [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  refine hCM.isCMSecant ((isSecant_append_pow_cons_iff [] [] X hn).2 ?_)
  have := nontrivial_quotSMulTop_of_mem_maximalIdeal ℚ⟦X⟧ hX
  exact (IsRegular.cons (IsSMulRegular.of_ne_zero (M := ℚ⟦X⟧) X_ne_zero)
    (IsRegular.nil _ _)).isSecant

-- Completion applies to a nonempty prefix without replacing its entries.
example (h : IsCMSecant ℚ⟦X⟧ [(X : ℚ⟦X⟧) ^ 2]) :
    ∃ qs : List ℚ⟦X⟧, IsCMSecant ℚ⟦X⟧ ([(X : ℚ⟦X⟧) ^ 2] ++ qs) ∧
      supportDim ℚ⟦X⟧ (prefixQuotient ℚ⟦X⟧ ([(X : ℚ⟦X⟧) ^ 2] ++ qs)) = 0 :=
  h.exists_append

example : IsCMSecant ℚ ([] : List ℚ) :=
  isCMSecant_nil_iff.2 isCohenMacaulay_of_krullDimLE_zero

example : ¬ IsCMSecant ℚ [(0 : ℚ)] := by
  intro h
  have hlt := (isSecant_singleton_iff (0 : ℚ)).1 h.isSecant |>.2
  have hsupp : support ℚ (QuotSMulTop (0 : ℚ) ℚ) = support ℚ ℚ := by
    simp [support_quotSMulTop]
  rw [supportDim_eq_of_support_eq hsupp] at hlt
  exact lt_irrefl _ hlt

example : IsCMSecant (PUnit : Type) ([] : List ℚ) := by simp

example : ¬ IsCMSecant (PUnit : Type) [(0 : ℚ)] := by simp
