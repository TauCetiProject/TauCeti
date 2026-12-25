/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Shapley.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of the Shapley value

This file proves the standard properties of the Shapley value of a set function
`v : Finset ι → ℝ` on a finite player set. None of them assumes that the empty coalition has
worth zero.

* Efficiency: the Shapley values sum to `v univ - v ∅` (`sum_shapleyValue`).
* Anonymity: relabelling the players along an equivalence relabels the Shapley values
  (`shapleyValue_comp_finsetCongr`).
* Bounds and strong monotonicity: a lower or upper bound on every marginal contribution of a
  player bounds its Shapley value, and the Shapley value of a player is monotone in its
  marginal contributions (`shapleyValue_le_shapleyValue_of_forall_sub_le`), hence determined by
  them (`shapleyValue_eq_shapleyValue_of_forall_sub_eq`). A player whose
  marginal contribution is the constant `c` has Shapley value `c`; a null player has value `0`.
* Desirability: if `i` adds at most as much as `j` to every coalition containing neither, then
  `i` has Shapley value at most that of `j`; symmetric players have equal values.
* Covariance under affine changes of the worths, individual rationality under the
  superadditivity inequality for singletons, and invariance under passing to the dual set
  function `S ↦ v univ - v Sᶜ`.

Efficiency, anonymity, null players, covariance, individual rationality and duality are
properties from L. S. Shapley, *A value for n-person games*, RAND P-295 (1952), Axioms 1–3 and
Corollaries 1 and 3. Strong monotonicity is due to H. P. Young, *Monotonic solutions of
cooperative games*, Internat. J. Game Theory 14 (1985). The bounds on marginal contributions
and desirability are derived here from strong monotonicity.
-/

public section

open Finset Equiv

namespace TauCeti

open Nat (shapleyWeight shapleyWeight_pos shapleyWeight_sub_one_sub)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Efficiency**: the Shapley values of all players sum to the worth of the grand coalition
minus the worth of the empty coalition. -/
@[simp]
theorem sum_shapleyValue (v : Finset ι → ℝ) : ∑ i, shapleyValue v i = v univ - v ∅ := by
  simp only [shapleyValue_eq_sum_marginalVector, ← sum_div]
  rw [sum_comm]
  simp only [sum_marginalVector, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_equiv (Fintype.equivFin ι)]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- **Anonymity**: relabelling the players of a set function along an equivalence relabels its
Shapley values. For a permutation `π`, the set function `S ↦ v (S.map π.symm.toEmbedding)`
has Shapley value `shapleyValue v (π.symm i)` at `i`. -/
@[simp]
theorem shapleyValue_comp_finsetCongr {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (v : Finset κ → ℝ) (i : ι) :
    shapleyValue (v ∘ e.finsetCongr) i = shapleyValue v (e i) := by
  rw [shapleyValue_def, shapleyValue_def, Fintype.card_congr e]
  refine sum_equiv e.finsetCongr (fun S ↦ ?_) fun S _ ↦ ?_
  · simp [subset_erase, finsetCongr_apply]
  · simp [finsetCongr_apply, map_insert]

/-- A coalition of players other than `i` does not contain `i`. -/
private theorem notMem_of_mem_powerset_univ_erase {i : ι} {S : Finset ι}
    (hS : S ∈ (univ.erase i).powerset) : i ∉ S :=
  notMem_of_mem_powerset_of_notMem hS (notMem_erase i univ)

/-- Summing the Shapley weights against two functions of the coalitions not containing `i` is
monotone in the function. -/
private theorem sum_shapleyWeight_mul_le_sum {i : ι} {f g : Finset ι → ℝ}
    (h : ∀ S, i ∉ S → f S ≤ g S) :
    ∑ S ∈ (univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card * f S ≤
      ∑ S ∈ (univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card * g S :=
  sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
    (h S (notMem_of_mem_powerset_univ_erase hS))
    (shapleyWeight_pos _ _).le

/-- **Strong monotonicity**: if every marginal contribution of `i` in `v` is at most the
corresponding one in `w`, then the Shapley value of `i` in `v` is at most that in `w`. -/
theorem shapleyValue_le_shapleyValue_of_forall_sub_le {v w : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v (insert i S) - v S ≤ w (insert i S) - w S) :
    shapleyValue v i ≤ shapleyValue w i := by
  rw [shapleyValue_def, shapleyValue_def]
  exact sum_shapleyWeight_mul_le_sum h

/-- **Marginality**: a player with the same marginal contributions to two set functions has the
same Shapley value in both. -/
theorem shapleyValue_eq_shapleyValue_of_forall_sub_eq {v w : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v (insert i S) - v S = w (insert i S) - w S) :
    shapleyValue v i = shapleyValue w i :=
  le_antisymm (shapleyValue_le_shapleyValue_of_forall_sub_le fun S hS ↦ (h S hS).le)
    (shapleyValue_le_shapleyValue_of_forall_sub_le fun S hS ↦ (h S hS).ge)

/-- A lower bound on every marginal contribution of `i` bounds its Shapley value below. -/
theorem le_shapleyValue_of_forall_le {v : Finset ι → ℝ} {i : ι} {c : ℝ}
    (h : ∀ S, i ∉ S → c ≤ v (insert i S) - v S) : c ≤ shapleyValue v i := by
  have hc := sum_shapleyWeight_mul_le_sum (f := fun _ ↦ c) h
  rwa [← sum_mul, sum_shapleyWeight, one_mul, ← shapleyValue_def] at hc

/-- An upper bound on every marginal contribution of `i` bounds its Shapley value above. -/
theorem shapleyValue_le_of_forall_le {v : Finset ι → ℝ} {i : ι} {c : ℝ}
    (h : ∀ S, i ∉ S → v (insert i S) - v S ≤ c) : shapleyValue v i ≤ c := by
  have hc := sum_shapleyWeight_mul_le_sum (g := fun _ ↦ c) h
  rwa [← sum_mul, sum_shapleyWeight, one_mul, ← shapleyValue_def] at hc

/-- A player whose marginal contribution to every coalition is the same constant `c` has
Shapley value `c`. -/
theorem shapleyValue_eq_of_forall_sub_eq {v : Finset ι → ℝ} {i : ι} {c : ℝ}
    (h : ∀ S, i ∉ S → v (insert i S) - v S = c) : shapleyValue v i = c :=
  le_antisymm (shapleyValue_le_of_forall_le fun S hS ↦ (h S hS).le)
    (le_shapleyValue_of_forall_le fun S hS ↦ (h S hS).ge)

/-- **Null players**: a player that adds nothing to any coalition has Shapley value zero. -/
theorem shapleyValue_eq_zero_of_forall_insert_eq {v : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v (insert i S) = v S) : shapleyValue v i = 0 :=
  shapleyValue_eq_of_forall_sub_eq fun S hS ↦ sub_eq_zero.mpr (h S hS)

/-- **Individual rationality**: if adding `i` to a coalition `S` not containing it yields at
least `v {i} + v S`, as it does for a superadditive set function, then `i` receives at least
its singleton worth. -/
theorem singleton_le_shapleyValue {v : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v {i} + v S ≤ v (insert i S)) : v {i} ≤ shapleyValue v i :=
  le_shapleyValue_of_forall_le fun S hS ↦ le_sub_iff_add_le.mpr (h S hS)

/-- **Desirability**: if adding `i` to any coalition containing neither `i` nor `j` yields at
most what adding `j` yields, then the Shapley value of `i` is at most that of `j`. -/
theorem shapleyValue_le_shapleyValue_of_forall_insert_le {v : Finset ι → ℝ} {i j : ι}
    (h : ∀ S, i ∉ S → j ∉ S → v (insert i S) ≤ v (insert j S)) :
    shapleyValue v i ≤ shapleyValue v j := by
  -- Compare `v` with its relabelling along the transposition of `i` and `j`, in which `i` has
  -- the Shapley value of `j` in `v`, by strong monotonicity at `i`.
  have map_swap_of_notMem (T : Finset ι) (hi : i ∉ T) (hj : j ∉ T) :
      T.map (swap i j).toEmbedding = T := by
    ext x
    simp only [mem_map_equiv, symm_swap, swap_apply_def]
    grind
  rw [← swap_apply_left i j, ← shapleyValue_comp_finsetCongr]
  refine shapleyValue_le_shapleyValue_of_forall_sub_le fun S hi ↦ ?_
  simp only [Function.comp_apply, finsetCongr_apply, map_insert, toEmbedding_apply,
    swap_apply_left]
  by_cases hj : j ∈ S
  · obtain ⟨T, rfl, hjT⟩ : ∃ T, S = insert j T ∧ j ∉ T :=
      ⟨S.erase j, (insert_erase hj).symm, notMem_erase j S⟩
    have hiT : i ∉ T := fun h' ↦ hi (mem_insert_of_mem h')
    simp only [map_insert, toEmbedding_apply, swap_apply_right, map_swap_of_notMem T hiT hjT,
      insert_comm j i]
    linarith [h T hiT hjT]
  · rw [map_swap_of_notMem S hi hj]
    linarith [h S hi hj]

/-- **Symmetric players**: if adding `i` or adding `j` to any coalition containing neither
yields the same worth, then `i` and `j` have the same Shapley value. -/
theorem shapleyValue_eq_shapleyValue_of_forall_insert_eq {v : Finset ι → ℝ} {i j : ι}
    (h : ∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) :
    shapleyValue v i = shapleyValue v j :=
  le_antisymm (shapleyValue_le_shapleyValue_of_forall_insert_le fun S hi hj ↦ (h S hi hj).le)
    (shapleyValue_le_shapleyValue_of_forall_insert_le fun S hj hi ↦ (h S hi hj).ge)

/-- **Covariance**: scaling the worths by `c` and adding an additive set function with payoffs
`a` scales the Shapley values by `c` and adds `a`. -/
theorem shapleyValue_fun_mul_add_sum (c : ℝ) (v : Finset ι → ℝ) (a : ι → ℝ) :
    shapleyValue (fun S ↦ c * v S + ∑ j ∈ S, a j) = c • shapleyValue v + a := by
  have hv : (fun S ↦ c * v S + ∑ j ∈ S, a j) = c • v + fun S ↦ ∑ j ∈ S, a j := by
    ext S
    simp
  rw [hv, shapleyValue_add, shapleyValue_smul, shapleyValue_fun_sum_eq_self]

/-- **Duality**: the dual set function `S ↦ v univ - v Sᶜ`, which assigns to a coalition what
its complement cannot secure, has the same Shapley value as `v`. -/
@[simp]
theorem shapleyValue_fun_sub_compl (v : Finset ι → ℝ) :
    shapleyValue (fun S ↦ v univ - v Sᶜ) = shapleyValue v := by
  ext i
  rw [shapleyValue_def, shapleyValue_def]
  -- Pair each coalition `S` not containing `i` with the coalition `(insert i S)ᶜ` of the
  -- other players outside `S`; the pairing is an involution.
  have hmem (S : Finset ι) : (insert i S)ᶜ ∈ (univ.erase i).powerset := by
    simp [subset_erase]
  have hinv (S : Finset ι) (hS : S ∈ (univ.erase i).powerset) :
      (insert i (insert i S)ᶜ)ᶜ = S := by
    rw [insert_compl_insert (notMem_of_mem_powerset_univ_erase hS), compl_compl]
  refine sum_nbij' (fun S ↦ (insert i S)ᶜ) (fun S ↦ (insert i S)ᶜ) (fun S _ ↦ hmem S)
    (fun S _ ↦ hmem S) hinv hinv fun S hS ↦ ?_
  have hi := notMem_of_mem_powerset_univ_erase hS
  have hcard : S.card ≤ Fintype.card ι - 1 := by
    simpa [card_erase_of_mem] using card_le_card (mem_powerset.mp hS)
  rw [insert_compl_insert hi, card_compl, card_insert_of_notMem hi,
    show Fintype.card ι - (S.card + 1) = Fintype.card ι - 1 - S.card by omega,
    shapleyWeight_sub_one_sub hcard]
  ring

/-! ### Examples -/

-- In the glove game, the two holders of right gloves are symmetric, and the values sum to `1`.
example : shapleyValue (fun S : Finset (Fin 3) ↦ if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0) 1 =
    shapleyValue (fun S : Finset (Fin 3) ↦ if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0) 2 :=
  shapleyValue_eq_shapleyValue_of_forall_insert_eq fun S h1 h2 ↦ by simp [h1, h2]

example : ∑ i, shapleyValue (fun S : Finset (Fin 3) ↦
    if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0) i = 1 := by
  simp

-- Player `2` is null in the unanimity game of `{0, 1}` on three players.
example : shapleyValue (fun S : Finset (Fin 3) ↦ if {0, 1} ⊆ S then 1 else 0) 2 = 0 :=
  shapleyValue_eq_zero_of_forall_insert_eq fun S _ ↦ by simp [insert_subset_iff]

end TauCeti
