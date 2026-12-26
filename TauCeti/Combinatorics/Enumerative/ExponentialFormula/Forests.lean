/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Enumeration
import TauCeti.Combinatorics.SimpleGraph.Prufer
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The exponential generating function of the labelled forests

A forest is a graph whose components are trees. So the exponential generating function of the
numbers of forests on `n` labelled vertices is `exp T`, where `T` is that of the numbers of trees.
By Cayley's formula, `T = ∑_{n ≥ 1} n ^ (n - 2) Xⁿ / n!`.

The recurrence `TauCeti.natCard_isAcyclic_fin_succ`, which splits off the tree containing a
given vertex, says that the series `F` of the forests solves `F' = T' F`. Its constant coefficient
is `1`, so it is `exp T`.

## Main results

* `TauCeti.egf_natCard_isTree`: the series `T` by Cayley's formula.
* `TauCeti.egf_natCard_isAcyclic`: the forests have exponential generating function `exp T`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, §II.5.3, "Unrooted trees and acyclic graphs", p. 132.
-/

public section

namespace TauCeti

open PowerSeries SimpleGraph

variable (R : Type*)

/-- **Cayley's formula as a generating function.** The exponential generating function of the
numbers of trees on `Fin n` is `∑_{n ≥ 1} n ^ (n - 2) Xⁿ / n!`. -/
theorem egf_natCard_isTree [Semiring R] [Algebra ℚ R] :
    egf (fun n ↦ (Nat.card {T : SimpleGraph (Fin n) // T.IsTree} : R)) =
      egf fun n ↦ if n = 0 then 0 else (n : R) ^ (n - 2) := by
  rw [egf_inj]
  funext n
  cases n with
  | zero =>
    have : IsEmpty {T : SimpleGraph (Fin 0) // T.IsTree} :=
      ⟨fun T ↦ T.property.connected.nonempty.elim finZeroElim⟩
    simp
  | succ n => simp [card_isTree]

/-- **Labelled forests.** The exponential generating function of the numbers of forests on `Fin n`
is `exp T`, where `T` is the exponential generating function of the numbers of trees on `Fin n`. -/
theorem egf_natCard_isAcyclic [CommRing R] [Algebra ℚ R] :
    egf (fun n ↦ (Nat.card {G : SimpleGraph (Fin n) // G.IsAcyclic} : R)) =
      (exp R).subst (egf fun n ↦ (Nat.card {T : SimpleGraph (Fin n) // T.IsTree} : R)) := by
  rw [egf_natCard_isTree]
  refine eq_subst_exp_of_derivative_eq_mul (by simp) (by simp) ?_
  rw [derivative_egf, derivative_egf, egf_mul_egf, egf_inj]
  funext n
  simp [natCard_isAcyclic_fin_succ, hurwitzMul_def]

end TauCeti
