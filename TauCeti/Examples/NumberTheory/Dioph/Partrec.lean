/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dioph.Partrec
import Mathlib.Computability.Halting

/-!
# Examples of Diophantine computation graphs

Concrete instances of the Diophantine graph theorems for partial recursive functions and
recursively enumerable predicates: the partial predecessor `Nat.ppred`, the halting set on input
`0`, and a check showing that minimization rejects an earlier undefined input even when a later
input outputs `0`.
-/

public section

namespace TauCeti.Examples.Dioph

/-- The partial predecessor `Nat.ppred` is a Diophantine partial function. -/
theorem diophPFun_ppred :
    _root_.Dioph.DiophPFun fun v : Fin 1 → ℕ => Nat.ppred (v 0) :=
  Nat.Partrec.ppred.diophPFun

/-- The halting set on input `0` is Diophantine. -/
theorem dioph_halting :
    _root_.Dioph {v : Fin 1 → ℕ | ((Nat.Partrec.Code.ofNatCode (v 0)).eval 0).Dom} :=
  ((ComputablePred.halting_problem_re 0).dioph_encoded).ext fun v => by
    have hcode (c : Nat.Partrec.Code) :
        Encodable.encode c = v 0 ↔ c = Nat.Partrec.Code.ofNatCode (v 0) := by
      simpa [Denumerable.eqv, Nat.Partrec.Code.ofNatCode_eq] using
        ((Denumerable.eqv Nat.Partrec.Code).eq_symm_apply (x := v 0) (y := c)).symm
    simp [hcode]

/-- For the concrete partial function `f` that is undefined at `0` and returns `0` at every
positive input, `0 ∈ f 1`, `Nat.rfind` diverges, and the certified minimization graph condition
fails at every candidate `n`. -/
theorem rfind_undefined_first_example :
    let f : ℕ →. ℕ := fun n => if n = 0 then Part.none else Part.some 0
    0 ∈ f 1 ∧
      Nat.rfind (fun m => (fun k => decide (k = 0)) <$> f m) = Part.none ∧
      ∀ n, ¬ (0 ∈ f n ∧ ∀ m < n, ∃ k, k + 1 ∈ f m) := by
  intro f
  refine ⟨by simp [f], Nat.rfind_zero_none _ (by simp [f]), fun n ⟨h0, hm⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f] at h0
  · obtain ⟨k, hk⟩ := hm 0 hn
    simp [f] at hk

end TauCeti.Examples.Dioph
