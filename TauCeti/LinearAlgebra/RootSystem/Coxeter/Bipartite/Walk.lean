/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.AlternatingWord
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Basic

/-!
# Bipartite walks in the Weyl group

An alternating walk is a product of the Weyl group elements attached to the two colour classes.
The first step is the identity, so the subsequent steps act directly on a starting simple root.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti
open Bool (altBool altBool_eq_iff_even altBool_succ_eq_altBool_not)

section WeylWalk

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced]

/-- Alternating colour-class product, with the factor at the first step omitted. -/
def weylWalk (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) : P.weylGroup :=
  alternatingWordProd ((weylCoxeterSystem P b).colorClassProd c) (!x) (n - 1)

/-- The factors of a Weyl walk are the alternating colours after omitting the first step. -/
lemma weylWalk_eq_prod (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    weylWalk b c x n =
      ((CoxeterSystem.alternatingWord x (!x) (n - 1)).map
        ((weylCoxeterSystem P b).colorClassProd c)).prod := by
  rw [weylWalk, alternatingWordProd_eq_prod, Bool.not_not]

@[simp] lemma weylWalk_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 0 = 1 :=
  alternatingWordProd_zero _ _

@[simp] lemma weylWalk_one (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 1 = 1 :=
  alternatingWordProd_zero _ _

/-- After the initial identity step, extending a Weyl walk multiplies it on the left by the
product for the next colour class. -/
@[simp] lemma weylWalk_succ_succ (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    weylWalk b c x (n + 2) =
      (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1) := by
  have hstep : n + 2 - 1 = n + 1 := by omega
  simpa only [weylWalk, hstep, Nat.add_sub_cancel, altBool_succ_eq_altBool_not] using
    alternatingWordProd_succ ((weylCoxeterSystem P b).colorClassProd c) (!x) n

/-- Swapping the two colours in the diagram colouring complements the starting colour of the
Weyl walk. -/
lemma weylWalk_recolorOfEquiv_boolNot (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (n : ℕ) :
    weylWalk b ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) x n =
      weylWalk b c (!x) n := by
  simpa only [weylWalk, Function.comp_def,
    ← (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot] using
    alternatingWordProd_comp_not ((weylCoxeterSystem P b).colorClassProd c) (!x) (n - 1)

/-- At index `2 * k + 1`, the Weyl walk starting with `true` is the `k`-th power of the
bipartite Coxeter element. -/
lemma weylWalk_true_two_mul_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c true (2 * k + 1) = (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ k := by
  simpa only [weylWalk, Nat.add_sub_cancel, Bool.not_true, Bool.not_false,
    CoxeterSystem.bipartiteCoxeterElement_def] using
    alternatingWordProd_two_mul ((weylCoxeterSystem P b).colorClassProd c) false k

/-- At index `2 * k + 2`, the Weyl walk starting with `true` has the `false` colour-class
product on the left of the `k`-th power of the bipartite Coxeter element. -/
lemma weylWalk_true_two_mul_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c true (2 * k + 2) = (weylCoxeterSystem P b).colorClassProd c false *
        (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ k := by
  have hev : altBool true (2 * k + 1) = false := by simp [altBool_eq_iff_even]
  exact (weylWalk_succ_succ b c true (2 * k)).trans (by rw [hev, weylWalk_true_two_mul_add_one])

/-- At index `2 * k + 1`, the Weyl walk starting with `false` is the `k`-th power of the
inverse bipartite Coxeter element. -/
lemma weylWalk_false_two_mul_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c false (2 * k + 1) = ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k := by
  have hrecolor := weylWalk_recolorOfEquiv_boolNot b c true (2 * k + 1)
  simp only [Bool.not_true] at hrecolor
  rw [← hrecolor, weylWalk_true_two_mul_add_one,
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot]

/-- At index `2 * k + 2`, the Weyl walk starting with `false` has the `true` colour-class
product on the left of the `k`-th power of the inverse bipartite Coxeter element. -/
lemma weylWalk_false_two_mul_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c false (2 * k + 2) = (weylCoxeterSystem P b).colorClassProd c true *
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k := by
  have hrecolor := weylWalk_recolorOfEquiv_boolNot b c true (2 * k + 2)
  simp only [Bool.not_true] at hrecolor
  rw [← hrecolor, weylWalk_true_two_mul_add_two,
    (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot,
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot, Bool.not_false]

end WeylWalk

end RootPairing.Base
