/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Logic.Function.DependsOn

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Piecewise
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Update

/-!
# The canonical potential of a density

Let `π : (∀ i, E i) → ℝ≥0` be a density on the configurations of finitely many sites `S`, and fix
a reference configuration `a`. For `B ⊆ S` write `x^B` for the configuration equal to `x` on `B`
and to `a` off `B`. The **canonical potential** of `π` relative to `a` is the Möbius transform of
`B ↦ log π(x^B)` on the Boolean lattice of subsets of `S`,
`V_A(x) = ∑_{B ⊆ A} (-1)^{|A| - |B|} log π(x^B)` (`TauCeti.canonicalPotential`).

## Main results

* `TauCeti.canonicalPotential_spec`: **Möbius inversion**: for every density `π` (with
  `Real.log 0 = 0` where `π` vanishes), `log π x = ∑_A V_A(x)`; each `V_A` depends only on the
  coordinates in `A`; and `V_A(x) = 0` when `x` agrees with `a` at some site of `A`.
* `TauCeti.canonicalPotential_eq_sum_log_sub_log`: a signed sum of differences of logarithms
  on single-site fibres, for arbitrary densities.
* `TauCeti.eq_canonicalPotential`: **uniqueness**: a family of functions `V_A` with these three
  properties is the canonical potential.

The three properties are also stated separately: `TauCeti.sum_canonicalPotential`,
`TauCeti.dependsOn_canonicalPotential` and `TauCeti.canonicalPotential_eq_zero`. The potentials
of singletons and pairs are explicit differences of `log π` (`TauCeti.canonicalPotential_singleton`,
`TauCeti.canonicalPotential_pair`).

## References

* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press,
  2019, Theorems 3.2 and 3.3, p. 56.
* J. Besag, *Spatial interaction and the statistical analysis of lattice systems*, J. Roy.
  Statist. Soc. Ser. B 36 (1974), (3.3), p. 197.
* The definition, the Möbius identity, the locality, and the singleton and pair formulas of the
  canonical potential are adapted from the lean-MSSS project
  (`https://github.com/bjbraams/lean-MSSS`, file
  `MSSS/Lattice/MarkovField.lean`, `canonicalPotential`, `sum_canonicalPotential`,
  `canonicalPotential_congr`, `canonicalPotential_singleton`, `canonicalPotential_pair`), with real
  densities replaced by `ℝ≥0`-valued ones.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti

variable {S : Type*} [DecidableEq S] {E : S → Type*}

/-- The **canonical potential** of `π` relative to the reference configuration `a`,
`V_A(x) = ∑_{B ⊆ A} (-1)^{|A| - |B|} log π(x^B)`, where `x^B` agrees with `x` on `B` and with `a`
off `B`. Where `π` vanishes, `Real.log 0 = 0` is used. -/
def canonicalPotential (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i) (A : Finset S) (x : ∀ i, E i) :
    ℝ :=
  ∑ B ∈ A.powerset, (-1) ^ (A.card - B.card) *
    Real.log (π fun j ↦ if j ∈ B then x j else a j)

theorem canonicalPotential_def (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i) (A : Finset S)
    (x : ∀ i, E i) :
    canonicalPotential π a A x = ∑ B ∈ A.powerset, (-1) ^ (A.card - B.card) *
      Real.log (π fun j ↦ if j ∈ B then x j else a j) :=
  (rfl)

/-- The canonical potential of a set `A ∋ i` as a signed sum of differences of logarithms
at site `i`:
`V_A(x) = ∑_{B ⊆ A ∖ {i}} (-1)^{|A ∖ {i}| - |B|} (log π(x^B with x_i) - log π(x^B with a_i))`,
where `x^B` agrees with `x` on `B` and with `a` off `B`. -/
theorem canonicalPotential_eq_sum_log_sub_log (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i)
    {A : Finset S} {i : S} (hi : i ∈ A) (x : ∀ i, E i) :
    canonicalPotential π a A x = ∑ B ∈ (A.erase i).powerset, (-1) ^ ((A.erase i).card - B.card) *
      (Real.log (π (Function.update (B.piecewise x a) i (x i))) -
        Real.log (π (Function.update (B.piecewise x a) i (a i)))) := by
  calc
    canonicalPotential π a A x =
        ∑ B ∈ A.powerset, (-1) ^ (A.card - B.card) * Real.log (π (B.piecewise x a)) := by
      simp only [canonicalPotential_def]
      -- Identify the defining if-then-else configuration with Finset.piecewise.
      refine sum_congr rfl fun B _ ↦ congrArg (fun u ↦
        (-1) ^ (A.card - B.card) * Real.log (π u)) (funext fun j ↦ ?_)
      by_cases hj : j ∈ B <;> simp [hj]
    _ = _ := by
      conv_lhs => rw [← insert_erase hi]
      refine (sum_powerset_insert_neg_one_pow_mul (notMem_erase i A)
        (fun B ↦ Real.log (π (B.piecewise x a)))).trans (sum_congr rfl fun B hB ↦ ?_)
      have hiB : i ∉ B := fun h ↦ notMem_erase i A (mem_powerset.1 hB h)
      rw [← B.piecewise_insert x a i, B.update_piecewise_self_of_notMem x a hiB]

/-- The canonical potential of the empty set is `log π(a)`. -/
@[simp]
theorem canonicalPotential_empty (π : (∀ i, E i) → ℝ≥0) (a x : ∀ i, E i) :
    canonicalPotential π a ∅ x = Real.log (π a) := by
  simp [canonicalPotential_def]

/-- The canonical potential of a singleton `{i}` is the change of `log π` when the reference
configuration is updated at `i` to `x i`. -/
theorem canonicalPotential_singleton (π : (∀ i, E i) → ℝ≥0) (a x : ∀ i, E i) (i : S) :
    canonicalPotential π a {i} x =
      Real.log (π (Function.update a i (x i))) - Real.log (π a) := by
  simp [canonicalPotential_eq_sum_log_sub_log π a (mem_singleton_self i)]

/-- The canonical potential of a pair `{i, j}` is the mixed second difference of `log π` at the
reference configuration: the change at `i` after updating `j`, minus the change at `i` alone. -/
theorem canonicalPotential_pair (π : (∀ i, E i) → ℝ≥0) (a x : ∀ i, E i) {i j : S}
    (hij : i ≠ j) :
    canonicalPotential π a {i, j} x =
      (Real.log (π (Function.update (Function.update a j (x j)) i (x i))) -
        Real.log (π (Function.update a j (x j)))) - canonicalPotential π a {i} x := by
  have he : ({i, j} : Finset S).erase i = insert j ∅ := by
    rw [erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hij), insert_empty_eq]
  rw [canonicalPotential_eq_sum_log_sub_log π a (mem_insert_self i {j}), he,
    sum_powerset_insert (notMem_empty j), canonicalPotential_singleton]
  have hu : Function.update (Function.update a j (x j)) i (a i) = Function.update a j (x j) :=
    Function.update_eq_self_iff.2 (Function.update_of_ne hij _ _).symm
  simp only [powerset_empty, sum_singleton, insert_empty_eq]
  rw [piecewise_insert, piecewise_empty]
  simp only [card_singleton, card_empty, tsub_zero, pow_one, Function.update_eq_self, neg_mul,
    one_mul, neg_sub, tsub_self, pow_zero, hu]
  ring

/-- The canonical potential `V_A` depends only on the coordinates in `A`. -/
theorem dependsOn_canonicalPotential (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i) (A : Finset S) :
    DependsOn (canonicalPotential π a A) (A : Set S) := by
  intro x y hxy
  refine sum_congr rfl fun B hB ↦ ?_
  refine congrArg (fun z ↦ (-1) ^ (A.card - B.card) * Real.log (π z)) (funext fun j ↦ ?_)
  split_ifs with hj
  · exact hxy j (mem_powerset.1 hB hj)
  · rfl

/-- The canonical potential `V_A(x)` vanishes when `x` agrees with the reference configuration `a`
at some site of `A`: the terms of `B` and of `B ∪ {i}` cancel, since `x^B = x^{B ∪ {i}}` when
`x_i = a_i`. -/
theorem canonicalPotential_eq_zero (π : (∀ i, E i) → ℝ≥0) {a : ∀ i, E i} {A : Finset S}
    {x : ∀ i, E i} (h : ∃ i ∈ A, x i = a i) : canonicalPotential π a A x = 0 := by
  obtain ⟨i, hi, hxi⟩ := h
  rw [canonicalPotential_eq_sum_log_sub_log π a hi]
  simp only [hxi, sub_self, mul_zero, sum_const_zero]

/-- **Möbius inversion**: the canonical potentials relative to any reference configuration add
up to `log π`. -/
theorem sum_canonicalPotential [Fintype S] (π : (∀ i, E i) → ℝ≥0) (a x : ∀ i, E i) :
    ∑ A : Finset S, canonicalPotential π a A x = Real.log (π x) := by
  rw [← powerset_univ]
  simp_rw [canonicalPotential_def]
  rw [sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc]
  simp_rw [← sum_mul, sum_Icc_neg_one_pow_card_sub_card_left]
  simp

/-- **The canonical potential.** For every density `π` and reference configuration `a`, `log π`
is the sum of the canonical potentials `V_A`; each `V_A` depends only on the coordinates in `A`;
and `V_A(x) = 0` when `x` agrees with `a` at some site of `A` (which forces `A` to be
nonempty). -/
theorem canonicalPotential_spec [Fintype S] (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i) :
    (∀ x, Real.log (π x) = ∑ A : Finset S, canonicalPotential π a A x) ∧
      (∀ A : Finset S, DependsOn (canonicalPotential π a A) (A : Set S)) ∧
      ∀ (A : Finset S) x, (∃ i ∈ A, x i = a i) → canonicalPotential π a A x = 0 :=
  ⟨fun x ↦ (sum_canonicalPotential π a x).symm, dependsOn_canonicalPotential π a,
    fun _ _ ↦ canonicalPotential_eq_zero π⟩

/-- **Uniqueness of the canonical potential.** A family of functions `V_A` whose sum is `log π`,
such that each `V_A` depends only on the coordinates in `A` and vanishes at every `x` agreeing with
the reference configuration `a` at some site of `A`, is the canonical potential of `π` relative to
`a`. -/
theorem eq_canonicalPotential [Fintype S] (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i)
    (V : Finset S → (∀ i, E i) → ℝ) (hsum : ∀ x, Real.log (π x) = ∑ A : Finset S, V A x)
    (hloc : ∀ A : Finset S, DependsOn (V A) (A : Set S))
    (hnorm : ∀ (A : Finset S) x, (∃ i ∈ A, x i = a i) → V A x = 0) :
    V = canonicalPotential π a := by
  /- By normalization and locality, `log π(x^B) = ∑_{C ⊆ B} V_C(x)`; Möbius inversion. -/
  have hB (x : ∀ i, E i) (B : Finset S) :
      Real.log (π fun j ↦ if j ∈ B then x j else a j) = ∑ C ∈ B.powerset, V C x := by
    rw [hsum, ← sum_filter_add_sum_filter_not univ (· ⊆ B),
      sum_eq_zero (s := univ.filter fun C ↦ ¬ C ⊆ B), add_zero]
    · refine sum_congr (by ext; simp) fun C hC ↦ hloc C fun j hj ↦ ?_
      simp [mem_powerset.1 hC hj]
    · intro C hC
      obtain ⟨j, hjC, hjB⟩ := not_subset.1 (mem_filter.1 hC).2
      exact hnorm C _ ⟨j, hjC, by simp [hjB]⟩
  funext A x
  rw [canonicalPotential_def]
  simp_rw [hB x, mul_sum]
  rw [sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc]
  simp_rw [← sum_mul, sum_Icc_neg_one_pow_card_sub_card_right]
  simp

end TauCeti
