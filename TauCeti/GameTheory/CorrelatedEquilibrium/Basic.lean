/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.MixedNash
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Convex.StdSimplex.DotProduct
import TauCeti.GameTheory.PureNash.TwoPlayerExamples

/-!
# The sets of correlated equilibria

In a finite game with utilities `u`, fix a tolerance `ε i` for each player `i`. The correlated
equilibria and the coarse correlated equilibria with tolerances `ε` form two sets of
distributions on the action profiles, `{μ | TauCeti.IsCorrelatedEq u μ ε}` and
`{μ | TauCeti.IsCoarseCorrelatedEq u μ ε}`. Both are cut out of the simplex by finitely many
linear inequalities, so they are convex and compact, unlike the set of mixed Nash equilibria,
which need not be convex.

A mixed profile `σ` enters these sets through its product distribution `a ↦ ∏ j, σ j (a j)`, under
which the players randomize independently. A recommendation then tells a player nothing about the
others, so for product distributions the two notions agree, and both say that no pure deviation
of a player `i` from `σ` gains more than `ε i`. With tolerances `0` this is the condition for a
mixed Nash equilibrium. Every bound on the coarse correlated equilibria of a game therefore holds
for its mixed Nash equilibria, and Nash's theorem gives correlated equilibria.

## Main results

* `TauCeti.convex_setOf_isCorrelatedEq`, `TauCeti.isCompact_setOf_isCorrelatedEq` and
  `TauCeti.convex_setOf_isCoarseCorrelatedEq`, `TauCeti.isCompact_setOf_isCoarseCorrelatedEq`:
  the two sets are convex and compact.
* `TauCeti.isCorrelatedEq_prod_iff`, `TauCeti.isCoarseCorrelatedEq_prod_iff`: the product
  distribution of a mixed profile is a correlated, or a coarse correlated, equilibrium exactly
  when no pure deviation of a player gains more than its tolerance.
* `TauCeti.isCorrelatedEq_prod_zero_iff_isNash`,
  `TauCeti.isCoarseCorrelatedEq_prod_zero_iff_isNash`: with tolerances `0`, this happens exactly
  when the mixed profile is a Nash equilibrium.
* `TauCeti.exists_isCorrelatedEq`, `TauCeti.exists_isCoarseCorrelatedEq`: both sets are nonempty
  when the tolerances are nonnegative.

The file ends with examples: a correlated equilibrium of the game of chicken that pays more than
the symmetric Nash equilibrium, a coarse correlated equilibrium of rock-paper-scissors that is not
a correlated equilibrium, and the payoffs of the coarse correlated equilibria of matching pennies,
which show that negative tolerances can leave both sets empty.

## References

* R. J. Aumann, *Subjectivity and correlation in randomized strategies*, J. Math. Econom. **1**
  (1974), 67-96, Section 3, for correlated equilibria, and Example 2.7, for the game of chicken.
* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica **68** (2000), 1127-1150, Section 4(c), for the coarse notion.
-/

public section

open Finset Function

namespace TauCeti

variable {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

section Geometry

/-- The weights `μ` under which the average of `v` exceeds that of `w` by at most `c` form a
half-space. -/
private theorem convex_setOf_sum_mul_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) (c : ℝ) :
    Convex ℝ {μ : ι → ℝ | ∑ a, μ a * v a ≤ ∑ a, μ a * w a + c} := by
  simpa only [LinearMap.flip_apply, dotProductBilin_apply_apply, dotProduct, Pi.sub_apply, mul_sub,
    sum_sub_distrib, sub_le_iff_le_add'] using
    convex_halfSpace_le ((dotProductBilin ℝ ℝ).flip (v - w)).isLinear c

/-- The correlated equilibria with given tolerances form a convex set. -/
theorem convex_setOf_isCorrelatedEq (u : N → (∀ i, A i) → ℝ) (ε : N → ℝ) :
    Convex ℝ {μ | IsCorrelatedEq u μ ε} := by
  simp only [isCorrelatedEq_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (convex_simplex _).inter
    (convex_iInter₂ fun i _ ↦ convex_setOf_sum_mul_le _ (u i) (ε i))

/-- The coarse correlated equilibria with given tolerances form a convex set. -/
theorem convex_setOf_isCoarseCorrelatedEq (u : N → (∀ i, A i) → ℝ) (ε : N → ℝ) :
    Convex ℝ {μ | IsCoarseCorrelatedEq u μ ε} := by
  simp only [isCoarseCorrelatedEq_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (convex_simplex _).inter
    (convex_iInter₂ fun i _ ↦ convex_setOf_sum_mul_le _ (u i) (ε i))

/-- The correlated equilibria with given tolerances form a compact set. -/
theorem isCompact_setOf_isCorrelatedEq (u : N → (∀ i, A i) → ℝ) (ε : N → ℝ) :
    IsCompact {μ | IsCorrelatedEq u μ ε} := by
  simp only [isCorrelatedEq_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (isCompact_simplex _).inter_right (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (by fun_prop) (by fun_prop))

/-- The coarse correlated equilibria with given tolerances form a compact set. -/
theorem isCompact_setOf_isCoarseCorrelatedEq (u : N → (∀ i, A i) → ℝ) (ε : N → ℝ) :
    IsCompact {μ | IsCoarseCorrelatedEq u μ ε} := by
  simp only [isCoarseCorrelatedEq_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (isCompact_simplex _).inter_right (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (by fun_prop) (by fun_prop))

end Geometry

section Product

variable {u : N → (∀ i, A i) → ℝ} {σ : ∀ i, A i → ℝ} {ε : N → ℝ}

section Pure

variable [∀ i, DecidableEq (A i)]

/-- The product distribution of a mixed profile `σ` is a coarse correlated equilibrium with
tolerances `ε` exactly when no deviation of a player `i` from `σ` to a pure strategy `b` raises its
expected utility by more than `ε i`. -/
theorem isCoarseCorrelatedEq_prod_iff (hσ : ∀ i, σ i ∈ simplex (A i)) :
    IsCoarseCorrelatedEq u (fun a ↦ ∏ j, σ j (a j)) ε ↔ ∀ i b,
      expectedUtility u (update σ i (Pi.single b 1)) i ≤ expectedUtility u σ i + ε i := by
  have h (i : N) (b : A i) : ∑ a, (∏ j, σ j (a j)) * u i (update a i b) =
      expectedUtility u (update σ i (Pi.single b 1)) i := by
    rw [sum_prod_mul_update_eq u σ i fun _ ↦ b, ← sum_mul, (mem_simplex_iff.1 (hσ i)).2, one_mul]
  simp only [isCoarseCorrelatedEq_iff, prod_mem_simplex hσ, true_and, h, ← expectedUtility_def]

/-- The product distribution of a mixed profile `σ` is a correlated equilibrium with tolerances `ε`
exactly when no deviation of a player `i` from `σ` to a pure strategy `b` raises its expected
utility by more than `ε i`. By `isCoarseCorrelatedEq_prod_iff`, this is also the condition for a
coarse correlated equilibrium. -/
theorem isCorrelatedEq_prod_iff (hσ : ∀ i, σ i ∈ simplex (A i)) :
    IsCorrelatedEq u (fun a ↦ ∏ j, σ j (a j)) ε ↔ ∀ i b,
      expectedUtility u (update σ i (Pi.single b 1)) i ≤ expectedUtility u σ i + ε i := by
  refine ⟨fun h ↦ (isCoarseCorrelatedEq_prod_iff hσ).1 h.isCoarseCorrelatedEq, fun h ↦
    isCorrelatedEq_iff.2 ⟨prod_mem_simplex hσ, fun i φ ↦ ?_⟩⟩
  rw [sum_prod_mul_update_eq, ← expectedUtility_def]
  simpa only [dotProduct] using dotProduct_le_of_mem_simplex (hσ i) fun c ↦ h i (φ c)

end Pure

/-- The product distribution of a mixed profile `σ` is a correlated equilibrium, with tolerances
`0`, exactly when `σ` is a mixed Nash equilibrium. -/
theorem isCorrelatedEq_prod_zero_iff_isNash (hσ : ∀ i, σ i ∈ simplex (A i)) :
    IsCorrelatedEq u (fun a ↦ ∏ j, σ j (a j)) 0 ↔ IsNash u σ := by
  classical
  simp only [isCorrelatedEq_prod_iff hσ, isNash_iff_pure, hσ, implies_true, true_and,
    Pi.zero_apply, add_zero]

/-- The product distribution of a mixed profile `σ` is a coarse correlated equilibrium, with
tolerances `0`, exactly when `σ` is a mixed Nash equilibrium. -/
theorem isCoarseCorrelatedEq_prod_zero_iff_isNash (hσ : ∀ i, σ i ∈ simplex (A i)) :
    IsCoarseCorrelatedEq u (fun a ↦ ∏ j, σ j (a j)) 0 ↔ IsNash u σ := by
  classical
  simp only [isCoarseCorrelatedEq_prod_iff hσ, isNash_iff_pure, hσ, implies_true, true_and,
    Pi.zero_apply, add_zero]

/-- The product distribution of a mixed Nash equilibrium is a correlated equilibrium with
tolerances `0`, and so a coarse one by `IsCorrelatedEq.isCoarseCorrelatedEq`. -/
theorem IsNash.isCorrelatedEq (h : IsNash u σ) :
    IsCorrelatedEq u (fun a ↦ ∏ j, σ j (a j)) 0 :=
  (isCorrelatedEq_prod_zero_iff_isNash h.mem_simplex).2 h

/-- Every game with finitely many players, each with a finite nonempty set of actions, has a
correlated equilibrium for any nonnegative tolerances. -/
theorem exists_isCorrelatedEq [∀ i, Nonempty (A i)] (u : N → (∀ i, A i) → ℝ) (hε : 0 ≤ ε) :
    ∃ μ, IsCorrelatedEq u μ ε :=
  let ⟨_, hσ⟩ := exists_isNash u
  ⟨_, hσ.isCorrelatedEq.mono hε⟩

/-- Every game with finitely many players, each with a finite nonempty set of actions, has a
coarse correlated equilibrium for any nonnegative tolerances. -/
theorem exists_isCoarseCorrelatedEq [∀ i, Nonempty (A i)] (u : N → (∀ i, A i) → ℝ)
    (hε : 0 ≤ ε) : ∃ μ, IsCoarseCorrelatedEq u μ ε :=
  (exists_isCorrelatedEq u hε).imp fun _ h ↦ h.isCoarseCorrelatedEq

end Product

/-! ### Examples -/

section TwoPlayers

open Matrix

/-- A sum over the action profiles of two players with the same actions is a double sum. -/
private theorem sum_fin_two_arrow {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ a, f a = ∑ x, ∑ y, f ![x, y] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply]

/-- In Aumann's game of chicken, each player yields (action `0`) or dares (action `1`). The
uniform distribution on the three profiles in which some player yields is a correlated
equilibrium that pays `5` to each player. -/
example :
    let u : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
      fun i a ↦ ![!![6, 2; 7, 0], !![6, 7; 2, 0]] i (a 0) (a 1)
    let μ : (Fin 2 → Fin 2) → ℝ := fun a ↦ !![1 / 3, 1 / 3; 1 / 3, 0] (a 0) (a 1)
    IsCorrelatedEq u μ 0 ∧ ∀ i, ∑ a, μ a * u i a = 5 := by
  norm_num [isCorrelatedEq_iff, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.forall_fin_two,
    sum_fin_two_arrow]

/-- The symmetric mixed Nash equilibrium of the game of chicken, in which each player yields with
probability `2 / 3`, pays only `14 / 3` to each player. -/
example :
    let u : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
      fun i a ↦ ![!![6, 2; 7, 0], !![6, 7; 2, 0]] i (a 0) (a 1)
    let σ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![2 / 3, 1 / 3]
    IsNash u σ ∧ ∀ i, expectedUtility u σ i = 14 / 3 := by
  norm_num [isNash_iff_pure, Fin.forall_fin_two, expectedUtility_def, sum_fin_two_arrow]

/-- In rock-paper-scissors, the uniform distribution on the three ties is a coarse correlated
equilibrium: it pays `0` to each player, and so does every constant deviation from it. It is not a
correlated equilibrium: a player who is told its action knows that of its opponent, and wins with
the action that beats it. -/
example :
    let u : Fin 2 → (Fin 2 → Fin 3) → ℝ :=
      fun i a ↦ ![!![0, -1, 1; 1, 0, -1; -1, 1, 0], !![0, 1, -1; -1, 0, 1; 1, -1, 0]] i (a 0) (a 1)
    let μ : (Fin 2 → Fin 3) → ℝ := fun a ↦ if a 0 = a 1 then 1 / 3 else 0
    IsCoarseCorrelatedEq u μ 0 ∧ ¬ IsCorrelatedEq u μ 0 := by
  refine ⟨isCoarseCorrelatedEq_iff.2 ⟨mem_simplex_iff.2 ⟨fun _ ↦ by positivity, ?_⟩, ?_⟩,
    fun h ↦ ?_⟩
  · norm_num [sum_fin_two_arrow, Fin.sum_univ_three]
  · simp [Fin.forall_fin_succ, sum_fin_two_arrow, Fin.sum_univ_three]
  · -- Player `0` replaces each action by the one that beats it.
    have := (isCorrelatedEq_iff.1 h).2 0 (· + 1)
    norm_num [sum_fin_two_arrow, Fin.sum_univ_three] at this

/-- In matching pennies, a coarse correlated equilibrium with tolerances `ε` pays player `0` at
least `-ε 0` and at most `ε 1`. -/
private theorem sum_mul_matchingPenniesPayoff_mem_Icc {μ : (Fin 2 → Fin 2) → ℝ} {ε : Fin 2 → ℝ}
    (h : IsCoarseCorrelatedEq matchingPenniesPayoff μ ε) :
    ∑ a, μ a * matchingPenniesPayoff 0 a ∈ Set.Icc (-ε 0) (ε 1) := by
  have h' := (isCoarseCorrelatedEq_iff.1 h).2
  norm_num [Fin.forall_fin_two, sum_fin_two_arrow] at h' ⊢
  constructor <;> linarith

/-- Every coarse correlated equilibrium of matching pennies with tolerances `0` gives both players
the expected payoff `0`. -/
example {μ : (Fin 2 → Fin 2) → ℝ} (h : IsCoarseCorrelatedEq matchingPenniesPayoff μ 0) :
    ∀ i, ∑ a, μ a * matchingPenniesPayoff i a = 0 := by
  obtain ⟨h₀, h₁⟩ := sum_mul_matchingPenniesPayoff_mem_Icc h
  norm_num [Fin.forall_fin_two, sum_fin_two_arrow] at h₀ h₁ ⊢
  constructor <;> linarith

/-- Matching pennies has no coarse correlated equilibrium, and so no correlated equilibrium, whose
tolerances have a negative sum. In particular `exists_isCoarseCorrelatedEq` fails for the
tolerances `![-1, -1]`. -/
example {ε : Fin 2 → ℝ} (hε : ε 0 + ε 1 < 0) :
    ¬ ∃ μ : (Fin 2 → Fin 2) → ℝ, IsCoarseCorrelatedEq matchingPenniesPayoff μ ε := by
  rintro ⟨μ, h⟩
  obtain ⟨h₀, h₁⟩ := sum_mul_matchingPenniesPayoff_mem_Icc h
  linarith

end TwoPlayers

end TauCeti
