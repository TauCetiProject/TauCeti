/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import TauCeti.Data.Finset.Update
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Expected utilities and correlated equilibria

In a finite game, the players `N` choose actions `A i`, and `u i a` is the utility of player `i`
at the action profile `a : ∀ i, A i`. A mixed profile `σ : ∀ i, A i → ℝ` gives player `i` the
expected utility `∑ a, (∏ j, σ j (a j)) * u i a`. A correlated distribution is a point `μ` of the
simplex on the action profiles. It is a correlated equilibrium (Aumann) if no player gains more
than its tolerance `ε i` in expectation by replacing each recommended action `a i` by `φ (a i)`,
and a coarse correlated equilibrium (Hart and Mas-Colell, after Hannan) if this holds for the
constant replacements.

## Main definitions

* `TauCeti.expectedUtility u σ i`: the expected utility of player `i` under the mixed profile `σ`.
* `TauCeti.IsCoarseCorrelatedEq u μ ε` and `TauCeti.IsCorrelatedEq u μ ε`: coarse correlated and
  correlated equilibria with per-player tolerances `ε`.

## Main statements

* `TauCeti.expectedUtility_pi_single`: at a pure profile, the expected utility is the utility.
* `TauCeti.IsCorrelatedEq.isCoarseCorrelatedEq`: a correlated equilibrium is coarse correlated.
* `TauCeti.IsCorrelatedEq.mono`, `TauCeti.IsCoarseCorrelatedEq.mono`: both notions are preserved
  when the tolerances are raised.
* `TauCeti.sum_prod_mul_update_eq`: the expected utility of a replacement `φ` of the actions of
  player `i` is the `σ i`-average of the expected utilities of the pure deviations `φ c`.
* `TauCeti.continuous_expectedUtility`, `TauCeti.expectedUtility_update_eq_dotProduct`: the
  expected utility is continuous in the mixed profile, and linear in the strategy of each player.
* `TauCeti.expectedUtility_fin_two`: the expected utility for two players as a double sum.

## References

* R. J. Aumann, *Subjectivity and correlation in randomized strategies*, J. Math. Econom. **1**
  (1974), 67-96, Section 3, for correlated equilibria.
* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica **68** (2000), 1127-1150, Section 4(c), for the coarse notion, which they
  attribute to Hannan.
-/

public section

open Finset Function

namespace TauCeti

variable {N : Type*} {A : N → Type*}

section Game

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

/-- The expected utility of player `i` under the mixed profile `σ`. -/
noncomputable def expectedUtility (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N) : ℝ :=
  ∑ a : ∀ j, A j, (∏ j, σ j (a j)) * u i a

/-- The expected utility is the sum over the action profiles `a` of the probability
`∏ j, σ j (a j)` of `a` times the utility `u i a`. -/
theorem expectedUtility_def (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N) :
    expectedUtility u σ i = ∑ a : ∀ j, A j, (∏ j, σ j (a j)) * u i a :=
  (rfl)

/-- The expected utility of player `i` is continuous in the mixed profile. -/
@[fun_prop]
theorem continuous_expectedUtility (u : N → (∀ i, A i) → ℝ) (i : N) :
    Continuous fun σ : ∀ i, A i → ℝ ↦ expectedUtility u σ i := by
  simp only [expectedUtility_def]
  fun_prop

/-- The expected utility in a game of two players is a double sum over their actions. -/
theorem expectedUtility_fin_two {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    (u : Fin 2 → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : Fin 2) :
    expectedUtility u σ i =
      ∑ x, ∑ y, σ 0 x * σ 1 y * u i ((piFinTwoEquiv A).symm (x, y)) := by
  rw [expectedUtility_def, ← (piFinTwoEquiv A).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]

/-- `μ` is a coarse correlated equilibrium with per-player tolerances `ε`: it is a distribution on
the action profiles, and no player `i` gains more than `ε i` by a constant deviation `b`. -/
def IsCoarseCorrelatedEq (u : N → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (ε : N → ℝ) : Prop :=
  μ ∈ simplex (∀ i, A i) ∧
    ∀ i, ∀ b : A i, ∑ a, μ a * u i (Function.update a i b) ≤ ∑ a, μ a * u i a + ε i

/-- `μ` is a correlated equilibrium with per-player tolerances `ε`: it is a distribution on the
action profiles, and no player `i` gains more than `ε i` by replacing each recommended action
`a i` by `φ (a i)`. -/
def IsCorrelatedEq (u : N → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (ε : N → ℝ) : Prop :=
  μ ∈ simplex (∀ i, A i) ∧
    ∀ i, ∀ φ : A i → A i,
      ∑ a, μ a * u i (Function.update a i (φ (a i))) ≤ ∑ a, μ a * u i a + ε i

/-- Unfolds `IsCoarseCorrelatedEq` into its two conditions. -/
theorem isCoarseCorrelatedEq_iff {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ} {ε : N → ℝ} :
    IsCoarseCorrelatedEq u μ ε ↔ μ ∈ simplex (∀ i, A i) ∧
      ∀ i, ∀ b : A i, ∑ a, μ a * u i (Function.update a i b) ≤ ∑ a, μ a * u i a + ε i :=
  Iff.rfl

/-- Unfolds `IsCorrelatedEq` into its two conditions. -/
theorem isCorrelatedEq_iff {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ} {ε : N → ℝ} :
    IsCorrelatedEq u μ ε ↔ μ ∈ simplex (∀ i, A i) ∧
      ∀ i, ∀ φ : A i → A i,
        ∑ a, μ a * u i (Function.update a i (φ (a i))) ≤ ∑ a, μ a * u i a + ε i :=
  Iff.rfl

/-- A correlated equilibrium is a coarse correlated equilibrium with the same tolerances: a
constant deviation is the replacement by a constant map. -/
theorem IsCorrelatedEq.isCoarseCorrelatedEq {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ}
    {ε : N → ℝ} (h : IsCorrelatedEq u μ ε) : IsCoarseCorrelatedEq u μ ε :=
  isCoarseCorrelatedEq_iff.2
    ⟨(isCorrelatedEq_iff.1 h).1, fun i b ↦ (isCorrelatedEq_iff.1 h).2 i fun _ ↦ b⟩

/-- A coarse correlated equilibrium remains one when the tolerances are raised. -/
theorem IsCoarseCorrelatedEq.mono {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ} {ε ε' : N → ℝ}
    (h : IsCoarseCorrelatedEq u μ ε) (hε : ε ≤ ε') : IsCoarseCorrelatedEq u μ ε' :=
  isCoarseCorrelatedEq_iff.2 ⟨(isCoarseCorrelatedEq_iff.1 h).1, fun i b ↦
    ((isCoarseCorrelatedEq_iff.1 h).2 i b).trans (add_le_add_right (hε i) _)⟩

/-- A correlated equilibrium remains one when the tolerances are raised. -/
theorem IsCorrelatedEq.mono {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ} {ε ε' : N → ℝ}
    (h : IsCorrelatedEq u μ ε) (hε : ε ≤ ε') : IsCorrelatedEq u μ ε' :=
  isCorrelatedEq_iff.2 ⟨(isCorrelatedEq_iff.1 h).1, fun i φ ↦
    ((isCorrelatedEq_iff.1 h).2 i φ).trans (add_le_add_right (hε i) _)⟩

section Deviation

variable [∀ i, DecidableEq (A i)]

/-- At the pure profile that plays `a j` for each player `j`, the expected utility of player `i`
is its utility `u i a`. -/
@[simp]
theorem expectedUtility_pi_single (u : N → (∀ i, A i) → ℝ) (a : ∀ i, A i) (i : N) :
    expectedUtility u (fun j ↦ Pi.single (a j) 1) i = u i a := by
  rw [expectedUtility_def, sum_eq_single a]
  · simp
  · intro b _ hb
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    rw [prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne hj 1), zero_mul]
  · simp

/-- The expected utility of player `i` when it plays the pure strategy `d` against the mixed
profile `σ` of the other players. -/
theorem expectedUtility_update_single (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N)
    (d : A i) : expectedUtility u (update σ i (Pi.single d 1)) i =
      ∑ a with a i = d, (∏ j ∈ univ.erase i, σ j (a j)) * u i a := by
  rw [expectedUtility_def, sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  have hprod : ∏ j, update σ i (Pi.single d 1) j (a j) =
      (Pi.single d 1 : A i → ℝ) (a i) * ∏ j ∈ univ.erase i, σ j (a j) := by
    rw [prod_congr rfl fun j _ ↦ apply_update (fun j (s : A j → ℝ) ↦ s (a j)) σ i _ j,
      prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  rw [hprod, Pi.single_apply]
  split_ifs <;> simp only [one_mul, zero_mul]

/-- The expected utility of player `i` after it replaces each action `c` by `φ c`, under the
product of the mixed profile `σ`, is the `σ i`-average of the utilities of the pure deviations
`φ c` against the other players. -/
theorem sum_prod_mul_update_eq (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N)
    (φ : A i → A i) :
    ∑ a, (∏ j, σ j (a j)) * u i (update a i (φ (a i))) =
      ∑ c, σ i c * expectedUtility u (update σ i (Pi.single (φ c) 1)) i := by
  rw [← sum_fiberwise univ (fun a : ∀ j, A j ↦ a i)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [expectedUtility_update_single, ← sum_filter_apply_eq_update _ i c (φ c), mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have hc : a i = c := (mem_filter.1 ha).2
  have hsplit : ∏ j, σ j (a j) = σ i (a i) * ∏ j ∈ univ.erase i, σ j (a j) :=
    (mul_prod_erase univ (fun j ↦ σ j (a j)) (mem_univ i)).symm
  have hrest : ∏ j ∈ univ.erase i, σ j (update a i (φ c) j) =
      ∏ j ∈ univ.erase i, σ j (a j) :=
    prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [hsplit, hrest, hc, mul_assoc]

/-- For any players `i` and `j`, the expected utility of player `i` under the mixed profile `σ` is
the `σ j`-average of its expected utilities when player `j` switches to a pure strategy `c`. -/
theorem expectedUtility_eq_dotProduct (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i j : N) :
    expectedUtility u σ i =
      σ j ⬝ᵥ fun c ↦ expectedUtility u (update σ j (Pi.single c 1)) i := by
  have h := sum_prod_mul_update_eq (fun _ ↦ u i) σ j id
  simp only [id_eq, update_eq_self] at h
  simpa only [dotProduct, expectedUtility_def] using h

/-- The expected utility of player `i` is linear in the strategy `τ` of each player `j`: it is the
dot product of `τ` with the expected utilities of player `i` at the pure strategies of `j`. -/
theorem expectedUtility_update_eq_dotProduct (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ)
    (i j : N) (τ : A j → ℝ) :
    expectedUtility u (update σ j τ) i =
      τ ⬝ᵥ fun c ↦ expectedUtility u (update σ j (Pi.single c 1)) i := by
  simpa only [update_self, update_idem] using
    expectedUtility_eq_dotProduct u (update σ j τ) i j

end Deviation

end Game

end TauCeti
