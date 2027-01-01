/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Order.Minimal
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
`TauCeti.kroneckerDimension_lt_aleph0_iff` shows that a field has Kronecker dimension strictly
below `Cardinal.aleph0` exactly when it has finite transcendence degree over its prime field, and
`TauCeti.kroneckerDimension_lt_aleph0_of_fg` specializes this to fields with `Field.FG`.
`TauCeti.kroneckerDimension_rat` and `TauCeti.kroneckerDimension_eq_zero_of_finite` compute the
Kronecker dimension of `ℚ` and of finite fields; measuring from these prime fields gives the
formulas `TauCeti.kroneckerDimension_eq_trdeg_rat_add_one` in characteristic zero and
`TauCeti.kroneckerDimension_eq_trdeg_zmod` in characteristic `p`.

For each finite Kronecker dimension, the maximal subfields of that dimension are precisely
the relatively algebraically closed ones. `Subfield.maximal_iff_of_kroneckerDimension_eq`
gives Poonen’s maximality test for families containing all such subfields.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307).
* B. Poonen, *Uniform first-order definitions in finitely generated fields*,
  Duke Math. J. **138** (2007), no. 1, 1–21, Proposition 4.10.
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

/-- A field has Kronecker dimension strictly less than `Cardinal.aleph0` exactly when it has
finite transcendence degree over its prime subfield. -/
theorem kroneckerDimension_lt_aleph0_iff (K : Type*) [Field K] :
    kroneckerDimension K < Cardinal.aleph0 ↔ FinTrdeg ↥(⊥ : Subfield K) K := by
  rw [finTrdeg_iff_trdeg, kroneckerDimension_def]
  refine ⟨(le_self_add).trans_lt, fun h ↦ Cardinal.add_lt_aleph0 h ?_⟩
  split_ifs <;> simp [Cardinal.one_lt_aleph0, Cardinal.aleph0_pos]

/-- A field of finite transcendence degree over its prime subfield has Kronecker dimension
strictly less than `Cardinal.aleph0`, so it is a natural-number cardinal. -/
theorem kroneckerDimension_lt_aleph0 (K : Type*) [Field K] [FinTrdeg ↥(⊥ : Subfield K) K] :
    kroneckerDimension K < Cardinal.aleph0 :=
  (kroneckerDimension_lt_aleph0_iff K).mpr ‹_›

/-- The Kronecker dimension of a finitely generated field `K` is strictly less than
`Cardinal.aleph0`, so it is a natural-number cardinal. -/
theorem kroneckerDimension_lt_aleph0_of_fg (K : Type*) [Field K] [Field.FG K] :
    kroneckerDimension K < Cardinal.aleph0 :=
  have : Algebra.EssFiniteType (⊥ : Subfield K) K := Field.fg_iff_essFiniteType.mp inferInstance
  kroneckerDimension_lt_aleph0 K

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

open TauCeti

namespace Subfield

variable {K : Type*} [Field K]

/-- For nested subfields of which the smaller has finite Kronecker dimension, the larger
is contained in the relative algebraic closure exactly when the two dimensions agree. -/
theorem le_algebraicClosure_iff_kroneckerDimension_eq (S : Subfield K) {T : Subfield K}
    (h : S ≤ T) (hS : kroneckerDimension S < Cardinal.aleph0) :
    T ≤ (algebraicClosure S K).toSubfield ↔ kroneckerDimension T = kroneckerDimension S := by
  rw [← extendScalars_le_iff h, le_algebraicClosure_iff, ← trdeg_eq_zero_iff]
  have ht : kroneckerDimension S + Algebra.trdeg S (extendScalars h) = kroneckerDimension T :=
    kroneckerDimension_add_trdeg S (extendScalars h)
  simp only [← ht, Cardinal.add_eq_left_iff, max_le_iff, hS.not_ge, false_and, false_or]

/-- The maximal subfields of any fixed finite Kronecker dimension are precisely the relatively
algebraically closed subfields of that dimension. In dimension one this tests maximality among
global subfields of a finitely generated field. -/
theorem maximal_kroneckerDimension_eq_iff (S : Subfield K) (n : ℕ) :
    Maximal (fun T : Subfield K ↦ kroneckerDimension T = n) S ↔
      kroneckerDimension S = n ∧ IsIntegrallyClosedIn S K := by
  rw [← algebraicClosure_eq_bot_iff_isIntegrallyClosedIn]
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, bot_unique ?_⟩
    have he := kroneckerDimension_eq_of_isAlgebraic S (algebraicClosure S K)
    have hle : (algebraicClosure S K).toSubfield ≤ S :=
      hmax (he.symm.trans hs) fun x hx ↦ (algebraicClosure S K).algebraMap_mem ⟨x, hx⟩
    exact fun x hx ↦ IntermediateField.mem_bot.mpr ⟨⟨x, hle hx⟩, rfl⟩
  · rintro ⟨hs, he⟩
    refine ⟨hs, fun T ht h ↦ ?_⟩
    have hfin : kroneckerDimension S < Cardinal.aleph0 := hs.trans_lt Cardinal.natCast_lt_aleph0
    have hle := (S.le_algebraicClosure_iff_kroneckerDimension_eq h hfin).mpr (ht.trans hs.symm)
    rwa [he, IntermediateField.bot_toSubfield, algebraMap_ofSubfield, fieldRange_subtype] at hle

/-- Poonen's maximality test. If a family of subfields of dimension `n` contains every
relatively algebraically closed subfield of that dimension, taking its maximal members
recovers exactly the latter subfields. This allows the test to compare only members of
the given family, even when that family omits some subfields of dimension `n`. -/
theorem maximal_iff_of_kroneckerDimension_eq (S : Subfield K) (n : ℕ)
    {P : Subfield K → Prop} (hdim : ∀ ⦃T⦄, P T → kroneckerDimension T = n)
    (hfull : ∀ T : Subfield K, kroneckerDimension T = n → IsIntegrallyClosedIn T K → P T) :
    Maximal P S ↔ kroneckerDimension S = n ∧ IsIntegrallyClosedIn S K := by
  rw [← maximal_kroneckerDimension_eq_iff]
  refine (maximal_iff_maximal_of_imp_of_forall hdim ?_).symm
  intro T hT
  have he := kroneckerDimension_eq_of_isAlgebraic T (algebraicClosure T K)
  have hc : IsIntegrallyClosedIn (algebraicClosure T K) K := .of_isIntegralClosure T
  exact ⟨(algebraicClosure T K).toSubfield,
    fun x hx ↦ (algebraicClosure T K).algebraMap_mem ⟨x, hx⟩,
    hfull _ (he.symm.trans hT) hc⟩

end Subfield
