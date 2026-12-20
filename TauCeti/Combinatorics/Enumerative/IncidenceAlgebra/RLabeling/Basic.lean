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
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Order.Grade
import TauCeti.Order.Chain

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

/-- An **R-labeling** of `P`: a labeling `lab` of pairs of elements by integers such that every
interval `[s, t]` has exactly one saturated chain `s = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_ℓ = t` whose labels
`lab (c₀, c₁), …, lab (c_(ℓ-1), c_ℓ)` weakly increase. -/
def IsRLabeling (lab : P → P → ℤ) : Prop :=
  ∀ s t : P, s ≤ t → ∃! c : Fin (grade ℕ t - grade ℕ s + 1) → P,
    c 0 = s ∧ c (Fin.last _) = t ∧ IsSatChain c ∧ Monotone (chainLabels lab c)

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- Characterization of an R-labeling: every interval `[s, t]` has a unique saturated chain
with weakly increasing labels. -/
theorem isRLabeling_iff (lab : P → P → ℤ) :
    IsRLabeling P lab ↔
      ∀ s t : P, s ≤ t → ∃! c : Fin (grade ℕ t - grade ℕ s + 1) → P,
        c 0 = s ∧ c (Fin.last _) = t ∧ IsSatChain c ∧ Monotone (chainLabels lab c) := by
  rw [IsRLabeling]

/-- The number of maximal chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤` of `P` whose label word
`lab (c₀, c₁), …, lab (c_(n-1), cₙ)` has descent set `S`, where descents are counted from `1`:
the zero-based descent `i` of `TauCeti.descentSet` contributes the position `i + 1`. -/
noncomputable def numChainsWithDescents (lab : P → P → ℤ) (S : Finset ℕ) : ℕ :=
  Nat.card {c : Fin (grade ℕ (⊤ : P) + 1) → P // c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧
    IsSatChain c ∧ (descentSet (chainLabels lab c)).image (· + 1) = S}

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] in
/-- `numChainsWithDescents P lab S` counts maximal chains with shifted descent set `S`. -/
theorem numChainsWithDescents_eq_natCard (lab : P → P → ℤ) (S : Finset ℕ) :
    numChainsWithDescents P lab S =
      Nat.card {c : Fin (grade ℕ (⊤ : P) + 1) → P //
        c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧ IsSatChain c ∧
          (descentSet (chainLabels lab c)).image (· + 1) = S} := by rw [numChainsWithDescents]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The flag f-vector counts the chains whose set of grades is `S`. -/
theorem flagF_eq_natCard (S : Finset ℕ) :
    flagF P S = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S} := by
  rw [flagF]

end FlagVectors

/-! ### The increasing chain of an interval -/

namespace RLabeling

section RLabeling

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P] {lab : P → P → ℤ}

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The unique saturated chain from `s` to `t` with weakly increasing labels, for an
R-labeling `lab` and `s ≤ t`. -/
noncomputable def rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    Fin (grade ℕ t - grade ℕ s + 1) → P :=
  (hlab s t hst).choose

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` starts at `s`. -/
theorem rChain_zero (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChain hlab hst 0 = s :=
  (hlab s t hst).choose_spec.1.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` ends at `t`. -/
theorem rChain_last (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChain hlab hst (Fin.last _) = t :=
  (hlab s t hst).choose_spec.1.2.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of an interval is a saturated chain. -/
theorem isSatChain_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    IsSatChain (rChain hlab hst) :=
  (hlab s t hst).choose_spec.1.2.2.1

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The labels of the increasing chain of an interval weakly increase. -/
theorem monotone_chainLabels_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    Monotone (chainLabels lab (rChain hlab hst)) :=
  (hlab s t hst).choose_spec.1.2.2.2

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- Uniqueness of the increasing chain of an interval. -/
theorem eq_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {c : Fin (grade ℕ t - grade ℕ s + 1) → P} (h0 : c 0 = s) (h1 : c (Fin.last _) = t)
    (hc : IsSatChain c) (hm : Monotone (chainLabels lab c)) : c = rChain hlab hst :=
  (hlab s t hst).choose_spec.2 c ⟨h0, h1, hc, hm⟩

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The grade of the `i`-th entry of the increasing chain from `s` to `t` is
`grade s + i`. -/
theorem grade_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    (i : Fin (grade ℕ t - grade ℕ s + 1)) :
    grade ℕ (rChain hlab hst i) = grade ℕ s + i := by
  rw [(isSatChain_rChain hlab hst).grade_apply, rChain_zero]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of the interval `[s, t]`, indexed by natural numbers: its value at `i`
for `i` at most the length of the interval, and `t` afterwards. -/
noncomputable def rChainNat (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) (i : ℕ) : P :=
  if h : i < grade ℕ t - grade ℕ s + 1 then rChain hlab hst ⟨i, h⟩ else t

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- For an index within the interval, `rChainNat` is the corresponding entry of `rChain`. -/
theorem rChainNat_eq_rChain (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {i : ℕ} (hi : i < grade ℕ t - grade ℕ s + 1) :
    rChainNat hlab hst i = rChain hlab hst ⟨i, hi⟩ :=
  dite_eq_left hi

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The grade of the `i`-th entry of the increasing chain of `[s, t]` is `grade s + i`, for `i`
within the interval. -/
theorem grade_rChainNat (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t)
    {i : ℕ} (hi : i ≤ grade ℕ t - grade ℕ s) :
    grade ℕ (rChainNat hlab hst i) = grade ℕ s + i := by
  rw [rChainNat_eq_rChain hlab hst (Nat.lt_succ_of_le hi), grade_rChain]

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- Consecutive entries of the increasing chain of an interval are covers. -/
theorem rChainNat_covBy (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) {i : ℕ}
    (hi : i < grade ℕ t - grade ℕ s) :
    rChainNat hlab hst i ⋖ rChainNat hlab hst (i + 1) := by
  rw [rChainNat_eq_rChain hlab hst (by omega), rChainNat_eq_rChain hlab hst (by omega)]
  exact (isSatChain_rChain hlab hst).covBy ⟨i, hi⟩

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` starts at `s`. -/
theorem rChainNat_zero (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChainNat hlab hst 0 = s := by
  have h := rChain_zero hlab hst
  rw [rChainNat_eq_rChain hlab hst (Nat.succ_pos _)]
  exact h

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The increasing chain of `[s, t]` reaches `t` at the last index. -/
theorem rChainNat_length (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) :
    rChainNat hlab hst (grade ℕ t - grade ℕ s) = t := by
  have h := rChain_last hlab hst
  rw [rChainNat_eq_rChain hlab hst (Nat.lt_succ_self _)]
  exact h

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- The labels of the increasing chain of an interval weakly increase along its indices. -/
theorem rChainNat_label_le (hlab : IsRLabeling P lab) {s t : P} (hst : s ≤ t) {i j : ℕ}
    (hij : i ≤ j) (hj : j < grade ℕ t - grade ℕ s) :
    lab (rChainNat hlab hst i) (rChainNat hlab hst (i + 1)) ≤
      lab (rChainNat hlab hst j) (rChainNat hlab hst (j + 1)) := by
  rw [rChainNat_eq_rChain hlab hst (by omega), rChainNat_eq_rChain hlab hst (by omega),
    rChainNat_eq_rChain hlab hst (by omega), rChainNat_eq_rChain hlab hst (by omega)]
  have h := monotone_chainLabels_rChain hlab hst (a := ⟨i, by omega⟩) (b := ⟨j, hj⟩) hij
  rwa [chainLabels_apply, chainLabels_apply] at h

omit [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [BoundedOrder P] in
/-- `rChainNat` depends only on the endpoints and the index. -/
theorem rChainNat_congr (hlab : IsRLabeling P lab) {s₁ t₁ s₂ t₂ : P} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hs : s₁ = s₂) (ht : t₁ = t₂) {i j : ℕ} (hij : i = j) :
    rChainNat hlab h₁ i = rChainNat hlab h₂ j := by
  subst hs ht hij
  rfl

end RLabeling

end RLabeling

end TauCeti
