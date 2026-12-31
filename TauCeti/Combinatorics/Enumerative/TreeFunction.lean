/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.RootedForest.Count
public import TauCeti.RingTheory.PowerSeries.TreeFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.CompleteGraph
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The tree function counts rooted forests

A rooted forest on a finite set `V` of labels is a set `R` of roots together with a spanning forest
of the complete graph on `V` in which every vertex is joined to exactly one root, that is, an
element of `(⊤ : SimpleGraph V).rootedForests R`. This file identifies the exponential generating
functions of these forests. For the tree function `T = ∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!` over a commutative
`ℚ`-algebra:

* `Tᵏ = k! ∑ₙ pₖ(n) Xⁿ / n!`, where `pₖ(n)` is the number of rooted forests with `k` roots on `n`
  labels. The factor `k!` is there because the trees of a forest are not ordered.
* `e^(uT) = ∑ₙ (∑_F u^(#roots of F)) Xⁿ / n!`, the inner sum running over all rooted forests `F` on
  `n` labels. At `u = 1` this is `e^T = ∑ₙ p(n) Xⁿ / n!`, where `p(n)` is the number of all rooted
  forests on `n` labels.

For `k = 1`, `T` is the exponential generating function of rooted trees.

A rooted forest is equally a parent function `V → Option V` (`TauCeti.IsRootedForest`). The numbers
`pₖ(n)` and `p(n)` of these are `TauCeti.forestCount k n` and `TauCeti.allForestCount n`, and both
series are also stated with them.

## Main results

* `PowerSeries.factorial_mul_coeff_treeFunction_pow`: `n! [Xⁿ] Tᵏ` is `k!` times the number of
  rooted forests with `k` roots on a set of `n` labels.
* `PowerSeries.treeFunction_pow_eq_factorial_mul_egf`: the same as an identity of power series.
* `PowerSeries.treeFunction_eq_egf`: `T` is the exponential generating function of rooted trees.
* `PowerSeries.rescale_exp_subst_treeFunction_eq_egf`: `e^(uT)` counts all rooted forests, with a
  factor `u` for each root.
* `PowerSeries.exp_subst_treeFunction_eq_egf`: `e^T` counts all rooted forests.
* `PowerSeries.treeFunction_pow_eq`, `PowerSeries.exp_subst_treeFunction`: the statements on `Tᵏ`
  and `e^T` for rooted forests as parent functions.

## Implementation notes

The coefficients of `Tᵏ` come from Lagrange inversion
(`PowerSeries.natCast_mul_coeff_treeFunction_pow`), and the forests with a given root set are
counted by `SimpleGraph.mul_card_rootedForests_top`; the statement on `Tᵏ` compares the two. The
statement on `e^(uT)` follows from it by summing over `k`. The statements for parent functions
follow because there are as many such parent functions as forests given by roots and edges
(`TauCeti.forestCount_eq_sum_card_rootedForests`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Proposition 5.3.1 with (5.40), and (5.42).
* C. Defant, AxiomMath/EnumerativeCombinatorics (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Tree/RootedTreeEGF.lean`, from which the statements on `Tᵏ` and `e^T`
  are adapted (`inv_factorial_smul_rootedTreeEGF_pow'`, `egf_numAllPlantedForests`). There a rooted
  forest is a parent function, and `T` is defined by counting rooted trees.
-/

public section

open Finset SimpleGraph TauCeti
open scoped Nat

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The powers of the tree function count rooted forests**, on any finite set `V` of `n` labels:
`n! [Xⁿ] Tᵏ` is `k!` times the number of rooted forests on `V` with `k` roots. The forests are
counted by summing over their sets `R` of roots. -/
theorem factorial_mul_coeff_treeFunction_pow (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    ((Fintype.card V)! : A) * coeff (Fintype.card V) (treeFunction A ^ k) =
      k ! * ∑ R ∈ univ.powersetCard k, (#((⊤ : SimpleGraph V).rootedForests R) : A) := by
  rcases lt_or_ge (Fintype.card V) k with hk | hk
  · rw [coeff_pow_eq_zero_of_lt constantCoeff_treeFunction hk,
      powersetCard_eq_empty.2 (by simpa using hk), sum_empty, mul_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain rfl : k = 0 := by simpa using hk
    simp [← univ_eq_empty]
  have hunit : IsUnit (Fintype.card V : A) := isUnit_natCast_of_ne_zero ℚ Fintype.card_ne_zero
  -- Every one of the `C(n, k)` root sets contributes `k nⁿ⁻ᵏ` to `n` times the sum.
  have hsum : Fintype.card V * ∑ R ∈ univ.powersetCard k, #((⊤ : SimpleGraph V).rootedForests R) =
      (Fintype.card V).choose k * (k * Fintype.card V ^ (Fintype.card V - k)) := by
    rw [mul_sum, sum_congr rfl fun R _ ↦ mul_card_rootedForests_top R,
      sum_powersetCard k univ fun r ↦ r * Fintype.card V ^ (Fintype.card V - r), card_univ,
      smul_eq_mul]
  have hfac : ((Fintype.card V)! : ℚ) *
      (k * Fintype.card V ^ (Fintype.card V - k) / (Fintype.card V - k)!) =
        k ! * ((Fintype.card V).choose k * (k * Fintype.card V ^ (Fintype.card V - k))) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    push_cast
    field_simp
  refine hunit.mul_left_cancel ?_
  calc (Fintype.card V : A) *
        ((Fintype.card V)! * coeff (Fintype.card V) (treeFunction A ^ k))
      = (Fintype.card V)! * algebraMap ℚ A
          (k * Fintype.card V ^ (Fintype.card V - k) / (Fintype.card V - k)!) := by
        rw [mul_left_comm, natCast_mul_coeff_treeFunction_pow hk]
    _ = k ! * ((Fintype.card V).choose k * (k * Fintype.card V ^ (Fintype.card V - k))) := by
        simpa only [map_mul, map_pow, map_natCast] using congrArg (algebraMap ℚ A) hfac
    _ = Fintype.card V *
          (k ! * ∑ R ∈ univ.powersetCard k, (#((⊤ : SimpleGraph V).rootedForests R) : A)) := by
        rw [mul_left_comm (Fintype.card V : A)]
        exact_mod_cast congrArg (fun m : ℕ ↦ (k ! * m : A)) hsum.symm

variable (A)

/-- **The powers of the tree function count rooted forests** (Stanley EC2, (5.40)):
`Tᵏ = k! ∑ₙ pₖ(n) Xⁿ / n!`, where `pₖ(n)` is the number of rooted forests on `n` labels with `k`
roots. -/
theorem treeFunction_pow_eq_factorial_mul_egf (k : ℕ) :
    treeFunction A ^ k = (k ! : A⟦X⟧) * egf fun n ↦
      ∑ R ∈ univ.powersetCard k, (#((⊤ : SimpleGraph (Fin n)).rootedForests R) : A) := by
  rw [← egf_factorial_mul_coeff (treeFunction A ^ k), ← map_natCast C, ← smul_eq_C_mul, ← egf_smul,
    egf_inj]
  funext n
  simpa using factorial_mul_coeff_treeFunction_pow (A := A) (Fin n) k

/-- The series `e^(uT)` is the exponential generating function of all rooted forests, with a factor
`u` for each root. Here `e^(uX)` is `rescale u (exp A)`. -/
theorem rescale_exp_subst_treeFunction_eq_egf (u : A) :
    (rescale u (exp A)).subst (treeFunction A) = egf fun n ↦
      ∑ R : Finset (Fin n), (#((⊤ : SimpleGraph (Fin n)).rootedForests R) : A) * u ^ #R := by
  have hpow (k : ℕ) : (k ! : ℚ) • egf (fun n ↦
      ∑ R ∈ univ.powersetCard k, (#((⊤ : SimpleGraph (Fin n)).rootedForests R) : A)) =
        treeFunction A ^ k := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, treeFunction_pow_eq_factorial_mul_egf]
  rw [← subst_smul_eq_subst_rescale .treeFunction,
    ← egf_sum_mul_pow_eq_exp _ _ constantCoeff_treeFunction hpow]
  congr 1
  funext n
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun R hR ↦ by rw [(mem_powersetCard.1 hR).2]

/-- **The exponential of the tree function counts all rooted forests** (Stanley EC2, (5.42)):
`e^T = ∑ₙ p(n) Xⁿ / n!`, where `p(n)` is the number of rooted forests on `n` labels. -/
theorem exp_subst_treeFunction_eq_egf :
    (exp A).subst (treeFunction A) = egf fun n ↦
      ∑ R : Finset (Fin n), (#((⊤ : SimpleGraph (Fin n)).rootedForests R) : A) := by
  simpa using rescale_exp_subst_treeFunction_eq_egf A 1

/-- **The powers of the tree function count rooted forests**, as parent functions:
`Tᵏ = k! ∑ₙ pₖ(n) Xⁿ / n!`, where `pₖ(n) = TauCeti.forestCount k n`. For `k = 1`, `T` is the
exponential generating function of rooted trees. -/
theorem treeFunction_pow_eq (k : ℕ) :
    treeFunction A ^ k = (k ! : A⟦X⟧) * egf fun n ↦ (forestCount k n : A) := by
  simp [treeFunction_pow_eq_factorial_mul_egf, forestCount_eq_sum_card_rootedForests]

/-- **The exponential of the tree function counts all rooted forests**, as parent functions:
`e^T = ∑ₙ p(n) Xⁿ / n!`, where `p(n) = TauCeti.allForestCount n`. -/
theorem exp_subst_treeFunction :
    (exp A).subst (treeFunction A) = egf fun n ↦ (allForestCount n : A) := by
  simp [exp_subst_treeFunction_eq_egf, allForestCount_eq_sum_card_rootedForests]

/-- The tree function is the exponential generating function of rooted trees: on `n` labels, a
rooted tree is a spanning tree of the complete graph with one of its `n` vertices as root. -/
theorem treeFunction_eq_egf :
    treeFunction A = egf fun n ↦ (n * (⊤ : SimpleGraph (Fin n)).numSpanningTrees : A) := by
  simpa [powersetCard_one, numSpanningTrees_def] using treeFunction_pow_eq_factorial_mul_egf A 1

end PowerSeries
