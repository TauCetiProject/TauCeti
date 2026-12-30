/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Arithmetical.Basic
import Mathlib.Computability.Halting
import TauCeti.Computability.Hierarchy.One

/-!
# Examples of lightface arithmetical pointsets

This file checks the basic oracle convention for reals `x : ℕ → ℕ` coerced to partial functions
`(x : ℕ →. ℕ)` and shows that the halting set `{n | φ_n(n)↓}`, viewed as a pointset ignoring its
real coordinate, is `Σ⁰₁` and not `Π⁰₁`.
-/

public section

open Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalPointsetExamples

/-- A real coerced to a partial oracle is total. -/
theorem dom_coe_real (x : ℕ → ℕ) (k : ℕ) : ((x : ℕ →. ℕ) k).Dom := by
  simp [PFun.coe_val]

/-- Evaluating the `oracle` instruction against a real oracle returns its value at the input. -/
theorem eval_oracle_real (x : ℕ → ℕ) (k : ℕ) :
    Code.eval (x : ℕ →. ℕ) Code.oracle k = Part.some (x k) := by
  simp [PFun.coe_val]

/-- The diagonal halting set `{n | φ_n(n)↓}` viewed as a pointset ignoring its real coordinate. -/
def haltingPointset : ℕ × (ℕ → ℕ) → Prop :=
  fun q => (Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code q.1) q.1).Dom

/-- The halting set is `Σ⁰₁`. -/
theorem isSigma_one_haltingPointset : ArithmeticalPointset.IsSigma 1 haltingPointset := by
  refine (ArithmeticalPointset.isSigma_const_real_iff (n := 1)
    (p := fun n : ℕ => (Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code n) n).Dom)).2 ?_
  rw [TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred]
  exact (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code)
    Computable.id).dom_re

/-- The halting set is not `Π⁰₁`. -/
theorem not_isPi_one_haltingPointset : ¬ ArithmeticalPointset.IsPi 1 haltingPointset := by
  intro hpi
  have hdelta : ArithmeticalPointset.IsDelta 1 haltingPointset :=
    ArithmeticalPointset.isDelta_iff.2 ⟨isSigma_one_haltingPointset, hpi⟩
  have hcomp : ComputablePred
      (fun n : ℕ => (Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code n) n).Dom) :=
    TauCeti.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.1
      ((ArithmeticalPointset.isDelta_const_real_iff (n := 1)
        (p := fun n : ℕ => (Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code n) n).Dom)).1 hdelta)
  classical
  let f : ℕ →. ℕ := fun n =>
    if (Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code n) n).Dom then Part.none else Part.some 0
  have hf : Nat.Partrec f := by
    obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 hcomp
    refine Partrec.nat_iff.1 <|
      (Partrec.cond hb.partrec Partrec.none (Computable.const 0).partrec).of_eq fun n => ?_
    simp [f, congrFun hbeq n]
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hf
  have h := congrArg Part.Dom (congrFun hc (Encodable.encode c))
  simp only [f, ofNat_encode] at h
  by_cases hd : (Nat.Partrec.Code.eval c (Encodable.encode c)).Dom <;> simp [hd] at h

end TauCeti.ArithmeticalPointsetExamples
