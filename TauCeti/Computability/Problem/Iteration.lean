/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility

/-!
# Adaptive multi-application computable reducibility

An adaptive reduction from a problem `P` to `m` applications of a problem `Q` starts with a
`P`-instance `X`, computes a first `Q`-instance `X₁` from `X`, and, whenever `X₁` receives a
valid `Q`-solution `Y₁`, computes a second `Q`-instance `X₂` from `X ⊕ Y₁`, continuing for `m`
queries so that if every queried `Q`-instance receives a valid solution `Yᵢ`, the accumulated
oracle `X ⊕ Y₁ ⊕ ⋯ ⊕ Yₘ` computes a `P`-solution to `X`. If some queried `Q`-instance has no
solution (when `Q` is not total), the continuation after that query holds vacuously.

This file defines the recursive target predicate `ComputesInApps Q m A T`, asserting that `m`
adaptive queries to `Q` starting from oracle `A` suffice to compute some member of `T` whenever
every query receives a valid `Q`-solution, and the resulting relation
`ComputableReducibleIter m P Q` (`∀ X ∈ P.instances, ComputesInApps Q m X (P.solutions X)`). It
establishes monotonicity in the oracle, target set, and right-hand problem; sequential composition
(`ComputesInApps.bind`), query substitution (`ComputesInApps.of_computableReducibleIter`), and
composition (`ComputableReducibleIter.trans` with `m * n` queries); padding upward for positive
query counts (and from `0` when every `P`-instance computes a `Q`-instance, or when `Q` has a
computable instance); exact identifications at `m = 0`
(`AdmitsComputableSolutions`, equivalently `P ≤_c Problem.id`) and `m = 1` (`P ≤_c Q`); and the
implication to `ω`-model reducibility `P ≤_ω Q`.

## Main definitions

* `TauCeti.ReverseMathematics.ComputesInApps`: `m` adaptive calls to `Q` from oracle `A` compute
  some set in `T`, conditional on every queried `Q`-instance receiving a valid solution.
* `TauCeti.ReverseMathematics.ComputableReducibleIter`: `P` is computably reducible to `m`
  adaptive applications of `Q`, conditional on every queried `Q`-instance receiving a valid
  solution.

## Main results

* `TauCeti.ReverseMathematics.ComputesInApps.of_turingReducible`,
  `TauCeti.ReverseMathematics.ComputesInApps.mono_target`,
  `TauCeti.ReverseMathematics.ComputesInApps.mono_problem`: monotonicity laws.
* `TauCeti.ReverseMathematics.ComputesInApps.bind`: sequential composition of adaptive queries.
* `TauCeti.ReverseMathematics.ComputesInApps.of_computableReducibleIter`: replacing each query to
  `Q` by an `n`-call adaptive reduction to `R`.
* `TauCeti.ReverseMathematics.ComputableReducibleIter.trans`: composing an `m`-call reduction with
  an `n`-call reduction yields an `m * n`-call reduction.
* `TauCeti.ReverseMathematics.ComputesInApps.exists_mem`,
  `TauCeti.ReverseMathematics.ComputesInApps.exists_mem_of_modelsProblem`: preservation of
  adaptive computations in downward-closed classes and Turing ideals modelling `Q`.
* `TauCeti.ReverseMathematics.ComputesInApps.of_le`,
  `TauCeti.ReverseMathematics.ComputesInApps.of_le_of_exists_instance`,
  `TauCeti.ReverseMathematics.ComputableReducibleIter.of_le`,
  `TauCeti.ReverseMathematics.ComputableReducibleIter.of_le_of_forall_exists_instance`,
  `TauCeti.ReverseMathematics.ComputableReducibleIter.of_le_of_exists_instance`: upward padding of
  query counts.
* `TauCeti.ReverseMathematics.computableReducibleIter_zero_iff`,
  `TauCeti.ReverseMathematics.computableReducibleIter_one_iff`: characterizations for `0` and `1`
  applications.
* `TauCeti.ReverseMathematics.ComputableReducibleIter.omegaModelReducible`: every finite-call
  adaptive computable reduction implies `ω`-model reducibility.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Section 4.5.
-/

public section

open TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-! ### Adaptive multi-application computability -/

/-- `ComputesInApps Q m A T` holds when `m` adaptive queries to the problem `Q`, starting from the
oracle `A`, compute some set in `T` whenever every queried `Q`-instance receives a valid solution.
If a queried `Q`-instance has no solution, the continuation holds vacuously. -/
def ComputesInApps (Q : Problem) : ℕ → Set ℕ → Set (Set ℕ) → Prop
  | 0, A, T => ∃ Y ∈ T, TuringReducible Y.oracle A.oracle
  | m + 1, A, T =>
    ∃ X' ∈ Q.instances, TuringReducible X'.oracle A.oracle ∧
      ∀ Y' ∈ Q.solutions X', ComputesInApps Q m (A.join Y') T

@[simp]
theorem computesInApps_zero {Q : Problem} {A : Set ℕ} {T : Set (Set ℕ)} :
    ComputesInApps Q 0 A T ↔ ∃ Y ∈ T, TuringReducible Y.oracle A.oracle :=
  Iff.rfl

@[simp]
theorem computesInApps_succ {Q : Problem} {m : ℕ} {A : Set ℕ} {T : Set (Set ℕ)} :
    ComputesInApps Q (m + 1) A T ↔
      ∃ X' ∈ Q.instances, TuringReducible X'.oracle A.oracle ∧
        ∀ Y' ∈ Q.solutions X', ComputesInApps Q m (A.join Y') T :=
  Iff.rfl

/-- Increasing the starting oracle preserves `ComputesInApps`. -/
theorem ComputesInApps.of_turingReducible {Q : Problem} {m : ℕ} {A B : Set ℕ} {T : Set (Set ℕ)}
    (hAB : TuringReducible A.oracle B.oracle) (h : ComputesInApps Q m A T) :
    ComputesInApps Q m B T := by
  induction m generalizing A B with
  | zero =>
    obtain ⟨Y, hY, hYA⟩ := h
    exact ⟨Y, hY, hYA.trans hAB⟩
  | succ m ih =>
    obtain ⟨X', hX', hX'A, hcont⟩ := h
    refine ⟨X', hX', hX'A.trans hAB, fun Y' hY' => ih ?_ (hcont Y' hY')⟩
    exact Set.join_turingReducible (hAB.trans Set.turingReducible_join_left)
      Set.turingReducible_join_right

/-- Sequential composition of adaptive queries: if `m` calls compute a member of `S` (conditional
on valid answers) and from `A ⊕ Y` for every `Y ∈ S`, `n` calls compute a member of `T`
(conditional on valid answers), then `m + n` calls suffice for `T`. -/
theorem ComputesInApps.bind {Q : Problem} {m n : ℕ} {A : Set ℕ} {S T : Set (Set ℕ)}
    (hm : ComputesInApps Q m A S) (hn : ∀ Y ∈ S, ComputesInApps Q n (A.join Y) T) :
    ComputesInApps Q (m + n) A T := by
  induction m generalizing A with
  | zero =>
    obtain ⟨Y, hY, hYA⟩ := hm
    rw [Nat.zero_add]
    exact (hn Y hY).of_turingReducible (Set.join_turingReducible (TuringReducible.refl _) hYA)
  | succ m ih =>
    rw [Nat.succ_add]
    obtain ⟨X', hX', hX'A, hcont⟩ := hm
    refine ⟨X', hX', hX'A, fun Y' hY' => ih (hcont Y' hY') fun Y hY => ?_⟩
    refine (hn Y hY).of_turingReducible ?_
    exact Set.join_turingReducible
      (Set.turingReducible_join_left.trans Set.turingReducible_join_left)
      Set.turingReducible_join_right

/-- Enlarging the target collection preserves `ComputesInApps`. -/
theorem ComputesInApps.mono_target {Q : Problem} {m : ℕ} {A : Set ℕ} {S T : Set (Set ℕ)}
    (hST : S ⊆ T) (h : ComputesInApps Q m A S) : ComputesInApps Q m A T :=
  h.bind (n := 0) (T := T) fun Y hY => ⟨Y, hST hY, Set.turingReducible_join_right⟩

/-- Any `A`-computable instance of `Q` allows padding a query count from `m` to `m + 1`. -/
theorem ComputesInApps.succ_of_exists_instance {Q : Problem} {m : ℕ} {A X₀ : Set ℕ}
    {T : Set (Set ℕ)} (h : ComputesInApps Q m A T) (hX₀ : X₀ ∈ Q.instances)
    (hX₀A : TuringReducible X₀.oracle A.oracle) : ComputesInApps Q (m + 1) A T :=
  ⟨X₀, hX₀, hX₀A, fun _ _ => h.of_turingReducible Set.turingReducible_join_left⟩

/-- A positive query count can be padded from `m` to `m + 1` by repeating the first query and
ignoring its answer, without assuming any computable instance of `Q`. -/
theorem ComputesInApps.succ_of_pos {Q : Problem} {m : ℕ} {A : Set ℕ} {T : Set (Set ℕ)}
    (h : ComputesInApps Q m A T) (hm : 0 < m) : ComputesInApps Q (m + 1) A T := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m =>
    have h' := h
    obtain ⟨X', hX', hX'A, -⟩ := h'
    exact h.succ_of_exists_instance hX' hX'A

/-- Positive query counts can be weakened upward without assuming a computable instance of `Q`. -/
theorem ComputesInApps.of_le {Q : Problem} {m n : ℕ} {A : Set ℕ} {T : Set (Set ℕ)}
    (h : ComputesInApps Q m A T) (hm : 0 < m) (hmn : m ≤ n) : ComputesInApps Q n A T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih.succ_of_pos (Nat.lt_of_lt_of_le hm (Nat.le_add_right m k))

/-- An `A`-computable instance of `Q` allows weakening any query count (including `m = 0`)
upward. -/
theorem ComputesInApps.of_le_of_exists_instance {Q : Problem} {m n : ℕ} {A X₀ : Set ℕ}
    {T : Set (Set ℕ)} (h : ComputesInApps Q m A T) (hmn : m ≤ n)
    (hX₀ : X₀ ∈ Q.instances) (hX₀A : TuringReducible X₀.oracle A.oracle) :
    ComputesInApps Q n A T := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact h
  · exact (h.succ_of_exists_instance hX₀ hX₀A).of_le (Nat.zero_lt_succ _) hlt

/-- If `C` is downward closed under Turing reducibility, contains `A`, and for every `B ∈ C` and
every `B`-computable `Q`-instance `X` admits a solution `Y ∈ Q.solutions X` with `Y ⊕ B ∈ C`, then
`C` contains a member of `T` whenever `ComputesInApps Q m A T`. -/
theorem ComputesInApps.exists_mem {Q : Problem} {m : ℕ} {A : Set ℕ}
    {T C : Set (Set ℕ)} (h : ComputesInApps Q m A T) (hA : A ∈ C)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C)
    (hstep : ∀ ⦃B X : Set ℕ⦄, B ∈ C → X ∈ Q.instances → TuringReducible X.oracle B.oracle →
      ∃ Y ∈ Q.solutions X, Y.join B ∈ C) :
    ∃ Y ∈ T, Y ∈ C := by
  induction m generalizing A with
  | zero =>
    obtain ⟨Y, hY, hYA⟩ := h
    exact ⟨Y, hY, hdown hA hYA⟩
  | succ m ih =>
    obtain ⟨X', hX', hX'A, hcont⟩ := h
    obtain ⟨Y', hY', hY'A⟩ := hstep hA hX' hX'A
    have hswap : TuringReducible (A.join Y').oracle (Y'.join A).oracle :=
      Set.join_turingReducible Set.turingReducible_join_right Set.turingReducible_join_left
    exact ih (hcont Y' hY') (hdown hY'A hswap)

/-- A Turing ideal modelling `Q` and containing `A` contains a member of `T` whenever
`ComputesInApps Q m A T`. -/
theorem ComputesInApps.exists_mem_of_modelsProblem {Q : Problem} {m : ℕ} {A : Set ℕ}
    {T S : Set (Set ℕ)} (h : ComputesInApps Q m A T) (hS : IsTuringIdeal S)
    (hQ : ModelsProblem S Q) (hAS : A ∈ S) : ∃ Y ∈ T, Y ∈ S :=
  h.exists_mem hAS (fun _ _ hY hXY => hS.mem_of_turingReducible hY hXY) fun _ X hB hX hXB =>
    let ⟨Y, hY, hYS⟩ := modelsProblem_iff.1 hQ X hX (hS.mem_of_turingReducible hB hXB)
    ⟨Y, hY, hS.join_mem hYS hB⟩

/-! ### `m`-application adaptive computable reducibility -/

/-- `P` is **computably reducible to `m` adaptive applications of `Q`** when for every
`P`-instance `X`, `m` adaptive queries to `Q` starting from `X` compute a `P`-solution to `X`
whenever every queried `Q`-instance receives a valid solution. If a queried `Q`-instance has no
solution, the continuation holds vacuously. -/
def ComputableReducibleIter (m : ℕ) (P Q : Problem) : Prop :=
  ∀ X ∈ P.instances, ComputesInApps Q m X (P.solutions X)

theorem computableReducibleIter_iff {m : ℕ} {P Q : Problem} :
    ComputableReducibleIter m P Q ↔
      ∀ X ∈ P.instances, ComputesInApps Q m X (P.solutions X) :=
  Iff.rfl

/-- Zero-application reducibility is admitting computable solutions. -/
@[simp]
theorem computableReducibleIter_zero_iff {P Q : Problem} :
    ComputableReducibleIter 0 P Q ↔ P.AdmitsComputableSolutions := by
  rw [computableReducibleIter_iff, Problem.admitsComputableSolutions_iff]
  rfl

/-- Zero-application reducibility is computable reducibility to `Problem.id`. -/
theorem computableReducibleIter_zero_iff_computableReducible_id {P Q : Problem} :
    ComputableReducibleIter 0 P Q ↔ P ≤_c Problem.id :=
  computableReducibleIter_zero_iff.trans admitsComputableSolutions_iff_computableReducible_id

/-- One-application adaptive computable reducibility is computable reducibility `≤_c`. -/
@[simp]
theorem computableReducibleIter_one_iff {P Q : Problem} :
    ComputableReducibleIter 1 P Q ↔ P ≤_c Q := by
  rw [computableReducibleIter_iff, computableReducible_iff]
  exact forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun _ _ => computesInApps_zero

/-- Replacing each query of an `m`-call computation over `Q` by an `n`-call adaptive reduction
from `Q` to `R` yields an `m * n`-call computation over `R`. -/
theorem ComputesInApps.of_computableReducibleIter {Q R : Problem} {m n : ℕ} {A : Set ℕ}
    {T : Set (Set ℕ)} (hQR : ComputableReducibleIter n Q R)
    (h : ComputesInApps Q m A T) : ComputesInApps R (m * n) A T := by
  induction m generalizing A with
  | zero => simpa using h
  | succ m ih =>
    obtain ⟨X', hX', hX'A, hcont⟩ := h
    have hQ : ComputesInApps R n A (Q.solutions X') :=
      (hQR X' hX').of_turingReducible hX'A
    have hbind := hQ.bind fun Y' hY' => ih (hcont Y' hY')
    rwa [Nat.succ_mul, Nat.add_comm]

/-- Replacing `Q` by a computably stronger problem preserves `ComputesInApps`. -/
theorem ComputesInApps.mono_problem {Q R : Problem} {m : ℕ} {A : Set ℕ} {T : Set (Set ℕ)}
    (hQR : Q ≤_c R) (h : ComputesInApps Q m A T) : ComputesInApps R m A T := by
  simpa [Nat.mul_one] using h.of_computableReducibleIter (computableReducibleIter_one_iff.2 hQR)

/-- Replacing each query of an `m`-call reduction to `Q` by an `n`-call reduction to `R` yields
an `m * n`-call reduction to `R`. -/
theorem ComputableReducibleIter.trans {m n : ℕ} {P Q R : Problem}
    (hPQ : ComputableReducibleIter m P Q) (hQR : ComputableReducibleIter n Q R) :
    ComputableReducibleIter (m * n) P R :=
  fun X hX => (hPQ X hX).of_computableReducibleIter hQR

/-- Pre-composing an `m`-application reduction with a computable reduction preserves the query
bound. -/
theorem ComputableReducibleIter.of_computableReducible_left {m : ℕ} {P Q R : Problem}
    (hPQ : P ≤_c Q) (hQR : ComputableReducibleIter m Q R) :
    ComputableReducibleIter m P R := by
  simpa [Nat.one_mul] using (computableReducibleIter_one_iff.2 hPQ).trans hQR

/-- Post-composing an `m`-application reduction with a computable reduction preserves the query
bound. -/
theorem ComputableReducibleIter.of_computableReducible_right {m : ℕ} {P Q R : Problem}
    (hPQ : ComputableReducibleIter m P Q) (hQR : Q ≤_c R) :
    ComputableReducibleIter m P R := by
  simpa [Nat.mul_one] using hPQ.trans (computableReducibleIter_one_iff.2 hQR)

/-- Positive query counts may be weakened upward without assuming any computable instance of `Q`. -/
theorem ComputableReducibleIter.of_le {m n : ℕ} {P Q : Problem}
    (h : ComputableReducibleIter m P Q) (hm : 0 < m) (hmn : m ≤ n) :
    ComputableReducibleIter n P Q :=
  fun X hX => (h X hX).of_le hm hmn

/-- If every `P`-instance computes a `Q`-instance, any query count (including `m = 0`) may be
weakened upward. -/
theorem ComputableReducibleIter.of_le_of_forall_exists_instance {m n : ℕ} {P Q : Problem}
    (h : ComputableReducibleIter m P Q) (hmn : m ≤ n)
    (hinst : ∀ X ∈ P.instances, ∃ X₀ ∈ Q.instances, TuringReducible X₀.oracle X.oracle) :
    ComputableReducibleIter n P Q := fun X hX =>
  let ⟨_, hX₀, hX₀X⟩ := hinst X hX
  (h X hX).of_le_of_exists_instance hmn hX₀ hX₀X

/-- If `Q` has a computable instance, any query count (including `m = 0`) may be weakened upward. -/
theorem ComputableReducibleIter.of_le_of_exists_instance {m n : ℕ} {P Q : Problem}
    (h : ComputableReducibleIter m P Q) (hmn : m ≤ n) {X₀ : Set ℕ}
    (hX₀ : X₀ ∈ Q.instances) (hX₀c : ComputablePred (· ∈ X₀)) :
    ComputableReducibleIter n P Q :=
  h.of_le_of_forall_exists_instance hmn fun _ _ => ⟨X₀, hX₀, hX₀c.oracle_turingReducible _⟩

/-- Every finite-application adaptive computable reduction implies `ω`-model reducibility. -/
theorem ComputableReducibleIter.omegaModelReducible {m : ℕ} {P Q : Problem}
    (h : ComputableReducibleIter m P Q) : P ≤_ω Q :=
  omegaModelReducible_iff.2 fun _ hS hQ =>
    modelsProblem_iff.2 fun X hX hXS => (h X hX).exists_mem_of_modelsProblem hS hQ hXS

end TauCeti.ReverseMathematics
