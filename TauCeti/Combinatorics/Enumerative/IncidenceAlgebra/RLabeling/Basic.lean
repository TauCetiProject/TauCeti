/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.RelSeries
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Descent
import TauCeti.Order.Grade

/-!
# R-labelings: definitions and basic results

An **R-labeling** of a poset `P` is a labeling `lab` of pairs of elements of `P` by integers such
that every interval `[s, t]` has exactly one saturated chain from `s` to `t` whose successive
labels weakly increase (`IsRLabeling P lab`). This module defines R-labelings, the label word of a
sequence, the count `numChainsWithDescents P lab S` of maximal chains whose label word has
descent set `S`, counted from `1` (`TauCeti.descentSubset`), and the unique increasing chain
`RLabeling.rChain` of an interval.

See `TauCeti.Order.Grade.FlagVector` for the flag f-vector and flag h-vector, and
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Refine` for the anchors of a set of
grades, the refinement of a chain by an R-labeling, and the R-labeling theorem itself.

## Main definitions

* `TauCeti.chainLabels lab c`: the word of labels of consecutive entries of `c`.
* `TauCeti.IsRLabeling P lab`: `lab` is an R-labeling of `P`.
* `TauCeti.numChainsWithDescents P lab S`: the number of maximal chains with descent set `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.14.
-/

public section

namespace TauCeti

/-- The **label word** of a finite sequence `c`, for a labeling `lab` of pairs: its `i`-th letter
is the label of the pair of consecutive entries `(c i, c (i + 1))`. -/
def chainLabels {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α) : Fin m → L :=
  fun i => lab (c i.castSucc) (c i.succ)

@[simp]
theorem chainLabels_apply {α L : Type*} {m : ℕ} (lab : α → α → L) (c : Fin (m + 1) → α)
    (i : Fin m) : chainLabels lab c i = lab (c i.castSucc) (c i.succ) := by
  rw [chainLabels]

section RLabelingDefs

variable (P : Type*) [PartialOrder P]

/-- An **R-labeling** of `P`: a labeling `lab` of pairs of elements by integers such that every
interval `[s, t]` has exactly one saturated chain `s = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_ℓ = t` whose labels
`lab (c₀, c₁), …, lab (c_(ℓ-1), c_ℓ)` weakly increase. -/
def IsRLabeling (lab : P → P → ℤ) : Prop :=
  ∀ s t : P, s ≤ t → ∃! c : RelSeries {(a, b) : P × P | a ⋖ b},
    c.head = s ∧ c.last = t ∧ Monotone (chainLabels lab c)

/-- Characterization of an R-labeling: every interval `[s, t]` has a unique saturated chain
with weakly increasing labels. -/
theorem isRLabeling_iff (lab : P → P → ℤ) :
    IsRLabeling P lab ↔
      ∀ s t : P, s ≤ t → ∃! c : RelSeries {(a, b) : P × P | a ⋖ b},
        c.head = s ∧ c.last = t ∧ Monotone (chainLabels lab c) := by
  rw [IsRLabeling]

/-- The number of maximal chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤` of `P` whose label word
`lab (c₀, c₁), …, lab (c_(n-1), cₙ)` has descent set `S`, where descents are counted from `1`
(`TauCeti.descentSubset`). -/
noncomputable def numChainsWithDescents [BoundedOrder P] (lab : P → P → ℤ) (S : Finset ℕ) : ℕ :=
  Nat.card ({c : RelSeries {(a, b) : P × P | a ⋖ b} |
    c.head = ⊥ ∧ c.last = ⊤ ∧ descentSubset (chainLabels lab c) = S} : Set _)

/-- `numChainsWithDescents P lab S` counts the maximal chains whose label word has descent set
`S`, with positions counted from `1`. -/
theorem numChainsWithDescents_eq_natCard [BoundedOrder P] (lab : P → P → ℤ) (S : Finset ℕ) :
    numChainsWithDescents P lab S =
      Nat.card ({c : RelSeries {(a, b) : P × P | a ⋖ b} |
        c.head = ⊥ ∧ c.last = ⊤ ∧ descentSubset (chainLabels lab c) = S} : Set _) := by
  rw [numChainsWithDescents]

end RLabelingDefs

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
  rw [(rChain hlab hst).grade_apply_of_covBy, rChain_head]

/-- The length of the increasing chain from `s` to `t` is `grade t - grade s`. -/
@[simp]
theorem rChain_length [GradeOrder ℕ P] (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    (rChain hlab hst).length = grade ℕ t - grade ℕ s := by
  rw [(rChain hlab hst).length_eq_grade_last_sub_grade_head, rChain_last, rChain_head]

end RLabeling

end RLabeling

end TauCeti
