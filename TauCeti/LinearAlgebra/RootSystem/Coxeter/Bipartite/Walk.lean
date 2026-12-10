/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.AlternatingWalk
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Basic

/-!
# Bipartite walks in the Weyl group

An alternating walk is a product of the Weyl group elements attached to the two colour classes.
The first step is the identity, so the subsequent steps act directly on a starting simple root.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

section WeylWalk

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced]

/-- Alternating colour-class product, with the factor at the first step omitted. -/
def weylWalk (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : ℕ → P.weylGroup
  | 0 => 1
  | 1 => 1
  | n + 2 => (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1)

@[simp] lemma weylWalk_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 0 = 1 := (rfl)

@[simp] lemma weylWalk_one (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 1 = 1 := (rfl)
@[simp] lemma weylWalk_succ_succ (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    weylWalk b c x (n + 2) =
      (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1) := (rfl)

lemma weylWalk_recolor_boolNot (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (n : ℕ) :
    weylWalk b ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) x n =
      weylWalk b c (!x) n := by
  induction n with
  | zero => simp [weylWalk]
  | succ n ih => cases n with
    | zero => simp
    | succ n =>
      simp only [weylWalk_succ_succ, ih, altBool_not]
      rw [(weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot]

lemma weylWalk_true_two_mul_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c true (2 * k + 1) = (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : altBool true (2 * k + 1) = false := by simp [altBool_eq_iff_even]
    have hodd : altBool true (2 * k + 2) = true := by simp [altBool_eq_iff_even]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, weylWalk_succ_succ, hodd,
      weylWalk_succ_succ, hev, ih, ← mul_assoc, pow_succ',
      CoxeterSystem.bipartiteCoxeterElement_def]

lemma weylWalk_true_two_mul_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c true (2 * k + 2) = (weylCoxeterSystem P b).colorClassProd c false *
        (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ k := by
  have hev : altBool true (2 * k + 1) = false := by simp [altBool_eq_iff_even]
  exact (weylWalk_succ_succ b c true (2 * k)).trans (by rw [hev, weylWalk_true_two_mul_add_one])

lemma weylWalk_false_two_mul_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c false (2 * k + 1) = ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k := by
  rw [show weylWalk b c false (2 * k + 1) = weylWalk b
      ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) true (2 * k + 1) from
      (weylWalk_recolor_boolNot b c true _).symm,
    weylWalk_true_two_mul_add_one,
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot]

lemma weylWalk_false_two_mul_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c false (2 * k + 2) = (weylCoxeterSystem P b).colorClassProd c true *
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k := by
  rw [show weylWalk b c false (2 * k + 2) = weylWalk b
      ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) true (2 * k + 2) from
      (weylWalk_recolor_boolNot b c true _).symm,
    weylWalk_true_two_mul_add_two, (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot,
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot, Bool.not_false]

end WeylWalk

end RootPairing.Base
