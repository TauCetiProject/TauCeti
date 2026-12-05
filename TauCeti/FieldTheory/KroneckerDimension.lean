/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Kronecker dimension of a field

The Kronecker dimension of a field is its transcendence degree over its prime field,
plus one in characteristic zero.

This invariant is used in Dittmann and Pop’s first-order characterization of finitely
generated fields. This file defines `TauCeti.kroneckerDimension`, gives its general formula
`TauCeti.kroneckerDimension_def` and its characteristic-zero and positive-characteristic
specializations, and proves invariance under field isomorphisms in
`RingEquiv.lift_kroneckerDimension_eq` and `RingEquiv.kroneckerDimension_eq` using
monotonicity of transcendence degree over prime subfields (`RingHom.lift_trdeg_bot_le`).
`TauCeti.kroneckerDimension_lt_aleph0_of_fg` shows that a field with `Field.FG` has
Kronecker dimension strictly below `Cardinal.aleph0`.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307).
* B. Poonen, *Uniform first-order definitions in finitely generated fields*,
  Duke Math. J. **138** (2007), no. 1, 1–21.
-/

public section

namespace TauCeti

/-- The Kronecker dimension of a field `K` is its transcendence degree over its prime
subfield, plus one in characteristic zero (Dittmann–Pop, §1; Poonen, Definition 2.1
for finitely generated fields). -/
noncomputable def kroneckerDimension (K : Type*) [Field K] : Cardinal :=
  Algebra.trdeg ↥(⊥ : Subfield K) K + (if ringChar K = 0 then 1 else 0)

/-- The Kronecker dimension of `K` adds the characteristic-zero term to the
transcendence degree of `K` over its prime subfield. -/
theorem kroneckerDimension_def (K : Type*) [Field K] :
    kroneckerDimension K =
      Algebra.trdeg ↥(⊥ : Subfield K) K + (if ringChar K = 0 then 1 else 0) := by rfl

/-- In characteristic zero, `kroneckerDimension` is one more than the transcendence degree
over the prime subfield. -/
@[simp] theorem kroneckerDimension_of_ringChar_eq_zero {K : Type*} [Field K]
    (h : ringChar K = 0) :
    kroneckerDimension K = Algebra.trdeg ↥(⊥ : Subfield K) K + 1 := by
  rw [kroneckerDimension_def, ite_eq_left h]

/-- In positive characteristic, `kroneckerDimension` is the transcendence degree over the
prime subfield. -/
@[simp] theorem kroneckerDimension_of_ringChar_ne_zero {K : Type*} [Field K]
    (h : ringChar K ≠ 0) :
    kroneckerDimension K = Algebra.trdeg ↥(⊥ : Subfield K) K := by
  simp only [kroneckerDimension_def, ite_eq_right h, add_zero]

/-- The Kronecker dimension of a finitely generated field `K` is strictly less than
`Cardinal.aleph0`, so it is a natural-number cardinal. -/
theorem kroneckerDimension_lt_aleph0_of_fg (K : Type*) [Field K] [Field.FG K] :
    kroneckerDimension K < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType (⊥ : Subfield K) K :=
    Field.fg_iff_essFiniteType.mp inferInstance
  have htrdeg : Algebra.trdeg ↥(⊥ : Subfield K) K < Cardinal.aleph0 :=
    trdeg_lt_aleph0 _ _
  by_cases h : ringChar K = 0
  · rw [kroneckerDimension_of_ringChar_eq_zero h]
    exact Cardinal.add_lt_aleph0 htrdeg Cardinal.one_lt_aleph0
  · rwa [kroneckerDimension_of_ringChar_ne_zero h]

end TauCeti

/-- Isomorphic fields have the same `TauCeti.kroneckerDimension` after lifting to a common
cardinal universe. -/
theorem RingEquiv.lift_kroneckerDimension_eq {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) :
    Cardinal.lift.{v} (TauCeti.kroneckerDimension K) =
      Cardinal.lift.{u} (TauCeti.kroneckerDimension L) := by
  have htrdeg : Cardinal.lift.{v} (Algebra.trdeg ↥(⊥ : Subfield K) K) =
      Cardinal.lift.{u} (Algebra.trdeg ↥(⊥ : Subfield L) L) :=
    e.toRingHom.lift_trdeg_bot_le.antisymm e.symm.toRingHom.lift_trdeg_bot_le
  have hchar : ringChar L = ringChar K :=
    ringChar.eq_iff.mpr (charP_of_injective_ringHom (f := e.toRingHom) e.injective (ringChar K))
  by_cases h : ringChar K = 0 <;>
    simp only [TauCeti.kroneckerDimension_def, hchar, h, ite_true, ite_false,
      Cardinal.lift_add, Cardinal.lift_one, Cardinal.lift_zero, htrdeg]

/-- Isomorphic fields in the same universe have the same `TauCeti.kroneckerDimension`. -/
theorem RingEquiv.kroneckerDimension_eq {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    TauCeti.kroneckerDimension K = TauCeti.kroneckerDimension L := by
  simpa only [Cardinal.lift_id] using e.lift_kroneckerDimension_eq
