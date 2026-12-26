/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Opposition
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Bounds

/-!
# Candidate characteristics

The characteristic of an `sl₂`-triple in a simple Lie algebra is the labelling of the Dynkin diagram
by the values of the simple roots on the dominant representative of its neutral element. Three
necessary conditions on it are visible on the diagram alone: every label is `0`, `1` or `2`; the
labelling is fixed by the opposition involution `-w₀`, because the neutral element is conjugate to
its negative; and the graded adjoint multiplicities, which are the adjoint root profile of the
labelling (`TauCeti.DynkinType.adjointRootProfile`), decrease in steps of two away from degree
zero, as the multiplicities of the restricted `sl₂`-module are nonnegative.

This file defines the set of **candidate characteristics** of a Dynkin type: the labellings by
`0`, `1`, `2` satisfying the other two conditions. It is a finite superset of the set of
characteristics, defined without any classification of nilpotent orbits, and it is the set on
which the separation of characteristics by adjoint root profiles is proved for the exceptional
types. The inequalities need checking only in finitely many degrees, below a support bound of the
profile, and the zero labelling is always a candidate.

## Main definitions

* `TauCeti.DynkinType.candidateCharacteristics`: the candidate characteristics of a valid type.

## Main results

* `TauCeti.DynkinType.mem_candidateCharacteristics_iff_of_le`: membership is decided by the
  inequalities in the degrees from `0` to twice the sum of any coefficientwise bound on the roots.
* `TauCeti.DynkinType.zero_mem_candidateCharacteristics`: the zero labelling, the characteristic of
  the zero triple, is a candidate.
* `TauCeti.DynkinType.two_mem_candidateCharacteristics_of_card_le`: a test, on a table of positive
  roots, for the principal labelling with every label `2` to be a candidate.

The exceptional types are treated in the files `G2.lean`, `F4.lean`, `E6.lean`, `E7.lean` and
`E8.lean` of this directory, which prove that the profile is injective on the candidates and that
the principal labelling is one.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  §2: the conditions on a weighted Dynkin diagram.
-/

public noncomputable section

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- **The candidate characteristics** of a Dynkin type: the labellings of its nodes by `0`, `1`,
`2` that are fixed by the opposition involution and whose adjoint root profile `D` satisfies
`D (m + 2) ≤ D m` in every degree `m ≥ 0`. -/
def candidateCharacteristics : Set (Fin t.rank → Fin 3) :=
  {a | (∀ i, a (t.opposition ht i) = a i) ∧
    ∀ m : ℤ, 0 ≤ m → t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m + 2) ≤
      t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m}

variable {t ht} in
/-- Membership in the candidate characteristics, unfolded. -/
theorem mem_candidateCharacteristics_iff {a : Fin t.rank → Fin 3} :
    a ∈ t.candidateCharacteristics ht ↔ (∀ i, a (t.opposition ht i) = a i) ∧
      ∀ m : ℤ, 0 ≤ m → t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m + 2) ≤
        t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m :=
  Iff.rfl

/-- **Membership is a finite test.** Given a bound `b` on the simple-root coefficients of all
roots, the profile inequalities need checking only in the degrees from `0` through any `B` at
least twice the sum of the bounds: beyond that both sides vanish. -/
theorem mem_candidateCharacteristics_iff_of_le {b : Fin t.rank → ℤ}
    (hb : ∀ k i, t.simpleRootCoefficients ht k i ≤ b i) {B : ℕ} (hB : 2 * ∑ i, b i ≤ B)
    {a : Fin t.rank → Fin 3} :
    a ∈ t.candidateCharacteristics ht ↔ (∀ i, a (t.opposition ht i) = a i) ∧
      ∀ m : Fin (B + 1), t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) ((m : ℤ) + 2) ≤
        t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m : ℤ) := by
  rw [mem_candidateCharacteristics_iff, t.forall_adjointRootProfile_add_two_le_iff ht _
    fun _ hm ↦ t.adjointRootProfile_eq_zero_of_two_mul_sum_lt_abs ht hb a (hB.trans_lt hm)]

/-- **The zero labelling is a candidate characteristic**: its profile is concentrated in degree
zero. It is the characteristic of the zero triple. -/
@[simp]
theorem zero_mem_candidateCharacteristics : 0 ∈ t.candidateCharacteristics ht := by
  refine ⟨fun _ ↦ rfl, fun m hm ↦ ?_⟩
  have h0 : (fun i ↦ (((0 : Fin t.rank → Fin 3) i : ℕ) : ℤ)) = 0 := by
    ext
    simp
  rw [h0, adjointRootProfile_zero, Finsupp.single_eq_of_ne (by omega)]
  exact Nat.zero_le _

/-- **A test for the principal labelling.** Suppose the roots of `t` are the rows of a table `P`
with nonnegative entries and their negatives, and `b` bounds the root coefficients. The labelling
with every label `2` takes the value `2 ht(c)` on a row `c`, where `ht(c)` is the sum of its
entries. It is a candidate characteristic as soon as at most `t.rank` rows have height one and, up
to the support bound, the number of rows of height `n + 1` does not increase with `n`. -/
theorem two_mem_candidateCharacteristics_of_card_le {p : ℕ} (P : Fin p → Fin t.rank → ℤ)
    (hP : ∀ k i, 0 ≤ P k i)
    (hroots : ∀ f : (Fin t.rank → ℤ) → ℕ, ∑ k, f (t.simpleRootCoefficients ht k) =
      ∑ k, f (P k) + ∑ k, f (-P k))
    {b : Fin t.rank → ℤ} (hb : ∀ k i, t.simpleRootCoefficients ht k i ≤ b i) {B : ℕ}
    (hB : 2 * ∑ i, b i ≤ B)
    (hone : (Finset.univ.filter fun k ↦ ∑ i, P k i * 2 = 2).card ≤ t.rank)
    (hsucc : ∀ n : Fin B, (Finset.univ.filter fun k ↦ ∑ i, P k i * 2 = (n : ℤ) + 3).card ≤
      (Finset.univ.filter fun k ↦ ∑ i, P k i * 2 = (n : ℤ) + 1).card) :
    2 ∈ t.candidateCharacteristics ht := by
  rw [mem_candidateCharacteristics_iff_of_le t ht hb hB]
  refine ⟨fun _ ↦ rfl, fun m ↦ ?_⟩
  -- The constant labelling `2` evaluates to the natural number `2` at every node.
  have h2 : (fun i ↦ (((2 : Fin t.rank → Fin 3) i : ℕ) : ℤ)) = fun _ ↦ ((2 : ℕ) : ℤ) :=
    funext fun _ ↦ by simp
  rw [h2]
  -- In positive degree the profile counts the rows of the table taking that value.
  have hpos {n : ℤ} (hn : 0 < n) :
      t.adjointRootProfile ht (fun _ ↦ ((2 : ℕ) : ℤ)) n =
        (Finset.univ.filter fun k ↦ ∑ i, P k i * 2 = n).card := by
    simpa using t.adjointRootProfile_apply_of_pos ht P hP hroots (fun _ ↦ 2) hn
  obtain ⟨_ | n, hn⟩ := m
  · -- In degree zero the Cartan subalgebra already contributes `t.rank`.
    rw [hpos (by norm_num), adjointRootProfile_apply]
    simpa using hone.trans (Nat.le_add_right _ _)
  · have h1 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    have h3 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) + 2 := by omega
    rw [hpos h1, hpos h3]
    simpa [add_assoc] using hsucc ⟨n, by omega⟩

end TauCeti.DynkinType
