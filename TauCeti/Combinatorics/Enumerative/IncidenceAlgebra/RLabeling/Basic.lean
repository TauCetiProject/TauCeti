/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Grade
public import Mathlib.Order.RelSeries
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Order.Grade

/-!
# R-labelings and flag vectors: definitions and basic results

Let `P` be a finite poset graded by `ℕ`, with bottom and top elements, and let `n` be the grade of
`⊤`. The **flag f-vector** `flagF P S` counts the chains of `P` whose set of grades is `S`, and
the **flag h-vector** is `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`.

An **R-labeling** of `P` is a labeling `lab` of pairs of elements of `P` by integers such that
every interval `[s, t]` has exactly one saturated chain from `s` to `t` whose successive labels
weakly increase (`IsRLabeling P lab`). This module defines these notions and the unique increasing
chain of an interval; the anchors of a set of grades, the nodes attached to a chain, the
refinement of a chain by an R-labeling and the R-labeling theorem itself are in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Refine`.

## Main definitions

* `TauCeti.chainLabels lab c`: the word of labels of consecutive entries of `c`.
* `TauCeti.flagF P S`, `TauCeti.flagH P S`: the flag f-vector and flag h-vector.
* `TauCeti.IsRLabeling P lab`: `lab` is an R-labeling of `P`.
* `TauCeti.numChainsWithDescents P lab S`: the number of maximal chains with descent set `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.14.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

/-- The **label word** of a finite sequence `c`, for a labeling `lab` of pairs: its `i`-th letter
is the label of the pair of consecutive entries `(c i, c (i + 1))`. -/
def chainLabels {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α) : Fin m → L :=
  fun i => lab (c i.castSucc) (c i.succ)

@[simp]
theorem chainLabels_apply {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α)
    (i : Fin m) : chainLabels lab c i = lab (c i.castSucc) (c i.succ) := by
  rw [chainLabels]

section FlagVectors

variable (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P]

/-- The **flag f-vector** of `P`: `flagF P S` is the number of chains of `P` whose set of grades
is `S`. -/
noncomputable def flagF (S : Finset ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}

/-- The **flag h-vector** of `P`: `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`. -/
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ)

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
theorem flagH_def (S : Finset ℕ) :
    flagH P S = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ) := by rw [flagH]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The flag f-vector counts the chains whose set of grades is `S`. -/
theorem flagF_eq_natCard (S : Finset ℕ) :
    flagF P S = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S} := by
  rw [flagF]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The empty chain is the unique chain of `P` with empty grade set. -/
@[simp]
theorem flagF_empty : flagF P ∅ = 1 := by
  rw [flagF_eq_natCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨∅, by simp, by simp⟩⟩⟩
  have hA : A.val = ∅ := Finset.image_eq_empty.1 A.property.2
  have hB : B.val = ∅ := Finset.image_eq_empty.1 B.property.2
  rw [hA, hB]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The flag h-vector at the empty set of grades is `1`. -/
@[simp]
theorem flagH_empty : flagH P ∅ = 1 := by
  simp [flagH_def]

/-- An **R-labeling** of `P`: a labeling `lab` of pairs of elements by integers such that every
interval `[s, t]` has exactly one saturated chain `s = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_ℓ = t` whose labels
`lab (c₀, c₁), …, lab (c_(ℓ-1), c_ℓ)` weakly increase. -/
def IsRLabeling (lab : P → P → ℤ) : Prop :=
  ∀ s t : P, s ≤ t → ∃! c : RelSeries {(a, b) : P × P | a ⋖ b},
    c.head = s ∧ c.last = t ∧ Monotone (chainLabels lab c)

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] [GradeMinOrder ℕ P] in
/-- Characterization of an R-labeling: every interval `[s, t]` has a unique saturated chain
with weakly increasing labels. -/
theorem isRLabeling_iff (lab : P → P → ℤ) :
    IsRLabeling P lab ↔
      ∀ s t : P, s ≤ t → ∃! c : RelSeries {(a, b) : P × P | a ⋖ b},
        c.head = s ∧ c.last = t ∧ Monotone (chainLabels lab c) := by
  rw [IsRLabeling]

/-- The number of maximal chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤` of `P` whose label word
`lab (c₀, c₁), …, lab (c_(n-1), cₙ)` has descent set `S`, where descents are counted from `1`:
the zero-based descent `i` of `TauCeti.descentSet` contributes the position `i + 1`. -/
noncomputable def numChainsWithDescents (lab : P → P → ℤ) (S : Finset ℕ) : ℕ :=
  Nat.card ({c : RelSeries {(a, b) : P × P | a ⋖ b} |
    c.head = ⊥ ∧ c.last = ⊤ ∧ (descentSet (chainLabels lab c)).image (· + 1) = S} : Set _)

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] in
/-- `numChainsWithDescents P lab S` counts maximal chains with shifted descent set `S`. -/
theorem numChainsWithDescents_eq_natCard (lab : P → P → ℤ) (S : Finset ℕ) :
    numChainsWithDescents P lab S =
      Nat.card ({c : RelSeries {(a, b) : P × P | a ⋖ b} |
        c.head = ⊥ ∧ c.last = ⊤ ∧ (descentSet (chainLabels lab c)).image (· + 1) = S} : Set _) := by
  rw [numChainsWithDescents]

end FlagVectors

/-! ### The increasing chain of an interval -/

namespace RLabeling

section RLabeling

variable {P : Type*} [PartialOrder P] {lab : P → P → ℤ}

/-- The unique saturated chain from `s` to `t` with weakly increasing labels, for an
R-labeling `lab` and `s ≤ t`. -/
noncomputable def rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    RelSeries {(a, b) : P × P | a ⋖ b} :=
  (hlab s t hst).choose

/-- The increasing chain of `[s, t]` starts at `s`. -/
@[simp]
theorem rChain_head (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    (rChain hlab hst).head = s :=
  (hlab s t hst).choose_spec.1.1

/-- The increasing chain of `[s, t]` starts at `s`. -/
@[simp]
theorem rChain_zero (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChain hlab hst 0 = s :=
  rChain_head hlab hst

/-- The increasing chain of `[s, t]` ends at `t`. -/
@[simp]
theorem rChain_last (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    (rChain hlab hst).last = t :=
  (hlab s t hst).choose_spec.1.2.1

/-- The labels of the increasing chain of an interval weakly increase. -/
theorem monotone_chainLabels_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    Monotone (chainLabels lab (rChain hlab hst)) :=
  (hlab s t hst).choose_spec.1.2.2

/-- Uniqueness of the increasing chain of an interval. -/
theorem eq_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {c : RelSeries {(a, b) : P × P | a ⋖ b}} (h0 : c.head = s) (h1 : c.last = t)
    (hm : Monotone (chainLabels lab c)) : c = rChain hlab hst :=
  (hlab s t hst).choose_spec.2 c ⟨h0, h1, hm⟩

/-- The grade of the `i`-th entry of the increasing chain from `s` to `t` is
`grade s + i`. -/
@[simp]
theorem grade_rChain [GradeOrder ℕ P] (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    (i : Fin ((rChain hlab hst).length + 1)) :
    grade ℕ (rChain hlab hst i) = grade ℕ s + i := by
  rw [grade_apply_of_covBy, rChain_head]

/-- The length of the increasing chain from `s` to `t` is `grade t - grade s`. -/
@[simp]
theorem rChain_length [GradeOrder ℕ P] (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    (rChain hlab hst).length = grade ℕ t - grade ℕ s := by
  have h := grade_rChain hlab hst (Fin.last _)
  rw [RelSeries.apply_last, rChain_last, Fin.val_last] at h
  omega

end RLabeling

end RLabeling

end TauCeti
