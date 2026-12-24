/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Regular.KawasakiConditions
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Examples of Kawasaki's conditions

On `ℚ⟦X⟧` the list `[X]` satisfies Kawasaki's conditions: `X` is regular, clause (ii) is automatic
for a one-element list, and the only auxiliary list secant for `ℚ⟦X⟧ ⧸ (X) = ℚ` is the empty one.
On `ℚ⟦X⟧ ⧸ (X²)` the list `[X]` fails them, since `X` kills the nonzero element `X` of `X M`, so
`[X]` is not a d-sequence there.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, arXiv:1810.04493v2, Proposition 3.11.
-/

public section

open TauCeti Module IsLocalRing PowerSeries RingTheory.Sequence

/-- `[X]` satisfies Kawasaki's conditions on `ℚ⟦X⟧`. -/
example : KawasakiConditions ℚ⟦X⟧ [(X : ℚ⟦X⟧)] := by
  have hX : (X : ℚ⟦X⟧) ∈ maximalIdeal ℚ⟦X⟧ := by
    simp [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  have := nontrivial_quotSMulTop_of_mem_maximalIdeal ℚ⟦X⟧ hX
  have hreg : IsSMulRegular ℚ⟦X⟧ (X : ℚ⟦X⟧) := IsSMulRegular.of_ne_zero X_ne_zero
  -- `[X]` is secant, so the terminal quotient has dimension `dim ℚ⟦X⟧ - 1 ≤ 0`.
  have hdim := (IsRegular.cons hreg (IsRegular.nil _ _)).isSecant.supportDim_add_length_eq
  have hle : supportDim ℚ⟦X⟧ ℚ⟦X⟧ ≤ 1 := by
    rw [supportDim_self_eq_ringKrullDim]
    exact_mod_cast Ring.krullDimLE_iff.1 inferInstance
  rw [List.length_singleton, Nat.cast_one] at hdim
  refine (kawasakiConditions_singleton_iff_of_supportDim_nonpos ?_).2 fun x hx ↦ ?_
  · rw [← hdim] at hle
    exact ENat.WithBot.add_le_add_one_right_iff.1 (by simpa using hle)
  · exact hreg (by simpa using hx)

/-- `[X]` fails Kawasaki's conditions on `ℚ⟦X⟧ ⧸ (X²)`: it is not a d-sequence there. -/
example : ¬ KawasakiConditions (prefixQuotient ℚ⟦X⟧ [(X : ℚ⟦X⟧) ^ 2]) [(X : ℚ⟦X⟧)] := by
  intro h
  have hd := (isDSequence_singleton_iff (M := prefixQuotient ℚ⟦X⟧ [(X : ℚ⟦X⟧) ^ 2]) X).1
    (by simpa using h.isDSequence_reverse)
  have h1 := hd (Submodule.Quotient.mk 1) (by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp [← pow_two])
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  simp only [Ideal.ofList_singleton, smul_eq_mul, mul_one, Ideal.mul_top] at h1
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  simpa using h1 1 one_lt_two
