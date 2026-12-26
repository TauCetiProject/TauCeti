/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.StabilizerOrder

/-!
# Stabilizer orders at integral levels via the auxiliary reduction group

For a definite framed Hermitian space over the cyclotomic host of an admissible datum, the
principal level of the auxiliary level factor is free
(`mackeySubgroup_eq_bot_of_le_principalUnitaryLevel`). Because the auxiliary level ideal is the
intersection of the chosen auxiliary prime ideals, reduction at those places embeds every
integral-level class stabilizer into the finite product of general linear groups over their
residue fields.

For any finite index type `ι` of cardinality at most `κ`, embedding `GL ι` into `GL κ` shows
that the stabilizer order divides the order of the rank-`κ` auxiliary reduction group. In
particular, up to the rank `r · t = 5 · (3 ^ e') ^ 2`, the order of the rank-`r · t` auxiliary
reduction group is a single common multiple of all integral-level stabilizer orders, and its
logarithm is at most `x ^ 32`.

## Provenance

The divisibility into the auxiliary reduction group follows
`New.Data.card_classAut_dvd_chosenGroupOrder` in `grh/src/New/UpperBound/Objects/LiftChains.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache-2.0,
Copyright 2026 Lucas Sernau).
-/

public noncomputable section

open Ideal IsDedekindDomain Matrix NumberField
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- On a definite framed space over the cyclotomic host, the order of every integral-level class
stabilizer divides the order of the auxiliary reduction group of the same rank. -/
theorem natCard_mackeySubgroup_dvd_auxiliaryReduction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣
      Nat.card ((w : D.auxiliaryPrimePlaces) → GL ι (𝓞 E ⧸ w.val.asIdeal)) := by
  classical
  let (w : D.auxiliaryPrimePlaces) : Finite (𝓞 E ⧸ w.val.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  have hinf : (⨅ w : D.auxiliaryPrimePlaces, w.val.asIdeal) =
      span {D.auxiliaryLevelFactor} := by
    rw [← D.prod_asIdeal_eq_span_auxiliaryLevelFactor (fun _ ↦ D.mem_auxiliaryPrimePlaces_iff),
      Ideal.prod_eq_iInf_of_pairwise_isCoprime fun v _ w _ hvw ↦ v.isCoprime_of_ne w hvw,
      iInf_subtype']
  have hne : (⨅ w : D.auxiliaryPrimePlaces, w.val.asIdeal) ≠ ⊥ := by
    rw [hinf]
    exact mt span_singleton_eq_bot.mp D.auxiliaryLevelFactor_ne_zero
  have hfree : mackeySubgroup g
      (principalUnitaryLevel E ι (⨅ w : D.auxiliaryPrimePlaces, w.val.asIdeal))
      V.finiteRationalPoints = ⊥ := by
    rw [hinf]
    exact D.mackeySubgroup_eq_bot_of_le_principalUnitaryLevel V le_rfl g
  rw [Nat.card_pi]
  exact V.natCard_mackeySubgroup_dvd_prod_card_GL_of_eq_bot
    (I := fun w : D.auxiliaryPrimePlaces ↦ w.val.asIdeal) hne hJ g hfree

/-- On a definite framed space over the cyclotomic host, if `|ι| ≤ |κ|` then the order of every
integral-level class stabilizer divides the order of the rank-`κ` auxiliary reduction group.
Taking `κ = Fin (5 * (3 ^ D.e') ^ 2)` gives a single common stabilizer denominator across all
ranks up to `r · t`. -/
theorem natCard_mackeySubgroup_dvd_auxiliaryReduction_of_card_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (hcard : Fintype.card ι ≤ Fintype.card κ)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (mackeySubgroup g J V.finiteRationalPoints) ∣
      Nat.card ((w : D.auxiliaryPrimePlaces) → GL κ (𝓞 E ⧸ w.val.asIdeal)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact (D.natCard_mackeySubgroup_dvd_auxiliaryReduction V hJ g).trans (e.natCard_pi_GL_dvd _)

/-- On a definite framed space of rank at most `r · t = 5 · (3 ^ D.e') ^ 2`, the logarithm of
every integral-level class stabilizer order is at most `x ^ 32`. -/
theorem log_natCard_mackeySubgroup_le_cutoff_pow
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (hcard : Fintype.card ι ≤ 5 * ((3 : ℕ) ^ D.e') ^ 2)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (g : finiteAdelicUnitaryGroup E ι) :
    Real.log (Nat.card (mackeySubgroup g J V.finiteRationalPoints)) ≤ (x : ℝ) ^ 32 := by
  let n := 5 * ((3 : ℕ) ^ D.e') ^ 2
  have hdvd := D.natCard_mackeySubgroup_dvd_auxiliaryReduction_of_card_le V
    (κ := Fin n) (by simpa only [Fintype.card_fin] using hcard) hJ g
  let (w : D.auxiliaryPrimePlaces) : Finite (𝓞 E ⧸ w.val.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  have hpos : 0 < Nat.card (mackeySubgroup g J V.finiteRationalPoints) :=
    Nat.pos_of_dvd_of_pos hdvd Nat.card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr hpos)
    (Nat.cast_le.mpr (Nat.le_of_dvd Nat.card_pos hdvd))).trans
    (D.log_natCard_auxiliaryReduction_le_cutoff_pow le_rfl)

end TauCeti.OneSidedBound.AdmissibleData
