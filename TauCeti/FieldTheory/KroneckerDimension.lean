/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Kronecker dimension of a field

The Kronecker dimension of a field is its transcendence degree over its prime field,
plus one in characteristic zero.

This invariant is used in Dittmann and Pop’s first-order characterization of finitely
generated fields. This file defines `TauCeti.kroneckerDimension`, gives its general formula
`TauCeti.kroneckerDimension_def` and its characteristic-zero and positive-characteristic
specializations, and `TauCeti.kroneckerDimension_of_isAlgebraic_bot` computes it for a field
algebraic over its prime field. The lemmas `TauCeti.lift_kroneckerDimension_add_lift_trdeg` and
`TauCeti.kroneckerDimension_add_trdeg` use the transcendence degree tower formula
`lift_trdeg_add_eq` to show that the Kronecker dimension grows by the transcendence degree along a
field extension; `TauCeti.lift_kroneckerDimension_eq_of_isAlgebraic` and
`TauCeti.kroneckerDimension_eq_of_isAlgebraic` specialize this to invariance under algebraic
extensions, including finite extensions.
Invariance under field isomorphisms, in `RingEquiv.lift_kroneckerDimension_eq` and
`RingEquiv.kroneckerDimension_eq`, follows by treating an isomorphism as an algebraic extension.
`TauCeti.kroneckerDimension_lt_aleph0_of_fg` shows that a field with `Field.FG` has
Kronecker dimension strictly below `Cardinal.aleph0`.
`TauCeti.kroneckerDimension_rat` and `TauCeti.kroneckerDimension_eq_zero_of_finite` compute the
Kronecker dimension of `ℚ` and of finite fields; measuring from these prime fields gives the
formulas `TauCeti.kroneckerDimension_eq_trdeg_rat_add_one` in characteristic zero and
`TauCeti.kroneckerDimension_eq_trdeg_zmod` in characteristic `p`.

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

/-- A field algebraic over its prime subfield, such as a number field or a field algebraic over a
finite field, has Kronecker dimension one in characteristic zero and zero otherwise. -/
theorem kroneckerDimension_of_isAlgebraic_bot (K : Type*) [Field K]
    [Algebra.IsAlgebraic ↥(⊥ : Subfield K) K] :
    kroneckerDimension K = if ringChar K = 0 then 1 else 0 := by
  rw [kroneckerDimension_def, trdeg_eq_zero, zero_add]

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

/-- Along a field extension `L / K`, the Kronecker dimension grows by the transcendence degree
of `L / K`, after lifting to a common cardinal universe. -/
theorem lift_kroneckerDimension_add_lift_trdeg (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] :
    Cardinal.lift.{v} (kroneckerDimension K) + Cardinal.lift.{u} (Algebra.trdeg K L) =
      Cardinal.lift.{u} (kroneckerDimension L) := by
  let k := (⊥ : Subfield K)
  let l := (⊥ : Subfield L)
  let φ := (algebraMap K L).botSubfieldEquiv
  let : Algebra k l := φ.toRingHom.toAlgebra
  let : IsScalarTower k l L := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k K L]
    simp only [RingHom.algebraMap_toAlgebra, RingEquiv.toRingHom_eq_coe,
      Subfield.algebraMap_ofSubfield, Subfield.coe_subtype]
    exact ((algebraMap K L).botSubfieldEquiv_apply_coe x).symm
  let : Algebra.IsAlgebraic k l := (Algebra.isIntegral_of_surjective φ.surjective).isAlgebraic
  have hbase : Algebra.trdeg l L = Algebra.trdeg k L := trdeg_eq_of_isAlgebraic_base
  have htrdeg : Cardinal.lift.{v} (Algebra.trdeg k K) + Cardinal.lift.{u} (Algebra.trdeg K L) =
      Cardinal.lift.{u} (Algebra.trdeg l L) := by
    rw [hbase]
    exact lift_trdeg_add_eq k K L
  have hchar : ringChar K = 0 ↔ ringChar L = 0 := by rw [Algebra.ringChar_eq K L]
  by_cases h : ringChar L = 0
  · rw [kroneckerDimension_of_ringChar_eq_zero (hchar.2 h),
      kroneckerDimension_of_ringChar_eq_zero h, Cardinal.lift_add, Cardinal.lift_add,
      Cardinal.lift_one, Cardinal.lift_one, add_right_comm]
    exact congrArg (· + 1) htrdeg
  · rw [kroneckerDimension_of_ringChar_ne_zero (mt hchar.1 h),
      kroneckerDimension_of_ringChar_ne_zero h]
    exact htrdeg

/-- An algebraic extension preserves `kroneckerDimension` after lifting to a common cardinal
universe. -/
theorem lift_kroneckerDimension_eq_of_isAlgebraic (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    Cardinal.lift.{v} (kroneckerDimension K) = Cardinal.lift.{u} (kroneckerDimension L) := by
  simpa only [trdeg_eq_zero, Cardinal.lift_zero, add_zero] using
    lift_kroneckerDimension_add_lift_trdeg K L

/-- Along a field extension `L / K` of fields in the same universe, the Kronecker dimension
grows by the transcendence degree of `L / K`. -/
theorem kroneckerDimension_add_trdeg (K L : Type u) [Field K] [Field L] [Algebra K L] :
    kroneckerDimension K + Algebra.trdeg K L = kroneckerDimension L := by
  simpa only [Cardinal.lift_id] using lift_kroneckerDimension_add_lift_trdeg K L

/-- An algebraic extension of fields in the same universe preserves `kroneckerDimension`. -/
theorem kroneckerDimension_eq_of_isAlgebraic (K L : Type u) [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] :
    kroneckerDimension K = kroneckerDimension L := by
  simpa only [Cardinal.lift_id] using lift_kroneckerDimension_eq_of_isAlgebraic K L

/-- The Kronecker dimension of `ℚ` is one. -/
@[simp high] theorem kroneckerDimension_rat : kroneckerDimension ℚ = 1 := by
  have : Algebra.IsAlgebraic ↥(⊥ : Subfield ℚ) ℚ :=
    (Algebra.isIntegral_of_surjective fun q ↦
      ⟨⟨q, SubfieldClass.ratCast_mem _ q⟩, Rat.cast_id q⟩).isAlgebraic
  rw [kroneckerDimension_of_ringChar_eq_zero (ringChar.eq_zero (R := ℚ)), trdeg_eq_zero, zero_add]

/-- A finite field has Kronecker dimension zero. -/
@[simp] theorem kroneckerDimension_eq_zero_of_finite (K : Type*) [Field K] [Finite K] :
    kroneckerDimension K = 0 := by
  have : Algebra.IsAlgebraic ↥(⊥ : Subfield K) K := Algebra.IsIntegral.isAlgebraic
  rw [kroneckerDimension_of_ringChar_ne_zero (CharP.char_ne_zero_of_finite K _), trdeg_eq_zero]

/-- In characteristic zero, the Kronecker dimension is one more than the transcendence degree
over `ℚ`. -/
theorem kroneckerDimension_eq_trdeg_rat_add_one (K : Type*) [Field K] [CharZero K] :
    kroneckerDimension K = Algebra.trdeg ℚ K + 1 := by
  simpa [add_comm] using (lift_kroneckerDimension_add_lift_trdeg ℚ K).symm

/-- In characteristic `p`, the Kronecker dimension is the transcendence degree over `ZMod p`. -/
theorem kroneckerDimension_eq_trdeg_zmod (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra (ZMod p) K] : kroneckerDimension K = Algebra.trdeg (ZMod p) K := by
  simpa using (lift_kroneckerDimension_add_lift_trdeg (ZMod p) K).symm

end TauCeti

/-- Isomorphic fields have the same `TauCeti.kroneckerDimension` after lifting to a common
cardinal universe. -/
theorem RingEquiv.lift_kroneckerDimension_eq {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) :
    Cardinal.lift.{v} (TauCeti.kroneckerDimension K) =
      Cardinal.lift.{u} (TauCeti.kroneckerDimension L) := by
  let : Algebra K L := e.toRingHom.toAlgebra
  let : Algebra.IsAlgebraic K L := (Algebra.isIntegral_of_surjective e.surjective).isAlgebraic
  exact TauCeti.lift_kroneckerDimension_eq_of_isAlgebraic K L

/-- Isomorphic fields in the same universe have the same `TauCeti.kroneckerDimension`. -/
theorem RingEquiv.kroneckerDimension_eq {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    TauCeti.kroneckerDimension K = TauCeti.kroneckerDimension L := by
  simpa only [Cardinal.lift_id] using e.lift_kroneckerDimension_eq
