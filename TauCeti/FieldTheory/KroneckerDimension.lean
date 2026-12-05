/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.CharP.Algebra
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
`TauCeti.lift_kroneckerDimension_eq_of_isAlgebraic` and
`TauCeti.kroneckerDimension_eq_of_finite` use the transcendence degree tower formula
`lift_trdeg_add_eq` to prove invariance under algebraic and finite extensions.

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

/-- An algebraic extension preserves `kroneckerDimension` after lifting to a common
cardinal universe. -/
theorem lift_kroneckerDimension_eq_of_isAlgebraic (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    Cardinal.lift.{v} (kroneckerDimension K) = Cardinal.lift.{u} (kroneckerDimension L) := by
  let k := (⊥ : Subfield K)
  let l := (⊥ : Subfield L)
  let g := (algebraMap K L).comp k.subtype
  have hrange : g.fieldRange = l := by
    rw [← RingHom.map_fieldRange, Subfield.fieldRange_subtype, Subfield.map_bot]
  let f := g.codRestrict l fun x ↦ hrange ▸ g.mem_fieldRange_self x
  have hf : Function.Surjective f := by
    intro y
    have hy : (y : L) ∈ g.fieldRange := hrange.symm ▸ y.property
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hy
    exact ⟨x, Subtype.ext hx⟩
  let : Algebra k l := f.toAlgebra
  let : IsScalarTower k l L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsAlgebraic k l := (Algebra.isIntegral_of_surjective hf).isAlgebraic
  have hbase : Algebra.trdeg l L = Algebra.trdeg k L := trdeg_eq_of_isAlgebraic_base
  have htower : Cardinal.lift.{v} (Algebra.trdeg k K) =
      Cardinal.lift.{u} (Algebra.trdeg k L) := by
    simpa only [trdeg_eq_zero, Cardinal.lift_zero, add_zero] using lift_trdeg_add_eq k K L
  have htrdeg : Cardinal.lift.{v} (Algebra.trdeg ↥(⊥ : Subfield K) K) =
      Cardinal.lift.{u} (Algebra.trdeg ↥(⊥ : Subfield L) L) := by
    exact htower.trans (congrArg Cardinal.lift.{u} hbase.symm)
  rw [kroneckerDimension_def, kroneckerDimension_def, Algebra.ringChar_eq K L]
  by_cases h : ringChar L = 0 <;>
    simp only [h, ite_true, ite_false, Cardinal.lift_add, Cardinal.lift_one,
      Cardinal.lift_zero, htrdeg]

/-- A finite extension of fields in the same universe preserves `kroneckerDimension`. -/
theorem kroneckerDimension_eq_of_finite (K L : Type u) [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] :
    kroneckerDimension K = kroneckerDimension L := by
  simpa only [Cardinal.lift_id] using lift_kroneckerDimension_eq_of_isAlgebraic K L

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
