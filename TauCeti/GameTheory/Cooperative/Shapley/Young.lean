/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Shapley.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.GameTheory.Cooperative.Dividend
import TauCeti.GameTheory.Cooperative.Shapley.Properties

/-!
# Young's characterization of the Shapley value

The Shapley value is the only efficient and symmetric value on the games with a finite player
set that pays each player according to its marginal contributions alone. No additivity is
assumed.

## Main statements

* `TauCeti.eq_shapleyValue_of_efficient_of_symmetric_of_marginal`: a value that is efficient,
  pays symmetric players equally, and pays a player the same in two games in which its marginal
  contributions agree, is the Shapley value on every set function `v` with `v ∅ = 0`.

The Shapley value has the three properties, by `TauCeti.sum_shapleyValue`,
`TauCeti.shapleyValue_eq_shapleyValue_of_forall_insert_eq` and
`TauCeti.shapleyValue_le_shapleyValue_of_forall_sub_le`.

## References

* H. P. Young, *Monotonic solutions of cooperative games*, Internat. J. Game Theory 14 (1985),
  whose axiom is strong monotonicity; it implies the condition on marginal contributions used
  here. The proof here is by induction on the number of coalitions with nonzero dividend.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let `δ` assign to every game a payoff vector with sum zero, with equal payoffs for symmetric
players, and with the same payoff for a player in two games in which its marginal contributions
agree. Then `δ` vanishes on every game. The difference of two values as in Young's theorem is
such a `δ`. -/
private theorem eq_zero_of_sum_eq_zero_of_symmetric_of_marginal
    {δ : (Finset ι → ℝ) → ι → ℝ}
    (sum_eq : ∀ v : Finset ι → ℝ, v ∅ = 0 → ∑ i, δ v i = 0)
    (symm : ∀ v : Finset ι → ℝ, v ∅ = 0 → ∀ i j,
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → δ v i = δ v j)
    (marg : ∀ v w : Finset ι → ℝ, v ∅ = 0 → w ∅ = 0 → ∀ i,
      (∀ S : Finset ι, v (insert i S) - v S = w (insert i S) - w S) → δ v i = δ w i)
    (v : Finset ι → ℝ) (hv : v ∅ = 0) : δ v = 0 := by
  induction hn : #{S | dividend v S ≠ 0} using Nat.strong_induction_on generalizing v with
  | _ n ih
  subst hn
  -- A player `i` outside some `T` with nonzero dividend has the same marginal contributions in
  -- the game `w`, whose nonzero dividends are those of `v` at the coalitions containing `i`.
  have off (i : ι) (hi : ¬∀ T, dividend v T ≠ 0 → i ∈ T) : δ v i = 0 := by
    push Not at hi
    obtain ⟨T, hT, hiT⟩ := hi
    let w : Finset ι → ℝ := v - fun S ↦ v (S ∩ {i}ᶜ)
    have hw (S : Finset ι) : dividend w S = if i ∈ S then dividend v S else 0 := by
      by_cases h : i ∈ S <;> simp [w, dividend_fun_inter, h]
    have hw0 : w ∅ = 0 := by simp [w]
    have hlt : #{S | dividend w S ≠ 0} < #{S | dividend v S ≠ 0} :=
      card_lt_card <| (ssubset_iff_of_subset fun S ↦ by simp +contextual [hw]).2
        ⟨T, by simpa using hT, by simp [hw, hiT]⟩
    rw [marg v w hv hw0 i fun S ↦ by simp [w], ih _ hlt w hw0 rfl, Pi.zero_apply]
  -- Two players in every coalition with nonzero dividend are symmetric: a coalition that misses
  -- one of them has worth zero.
  have on (i j : ι) (hi : ∀ T, dividend v T ≠ 0 → i ∈ T) (hj : ∀ T, dividend v T ≠ 0 → j ∈ T) :
      δ v i = δ v j := by
    have worth (k : ι) (hk : ∀ T, dividend v T ≠ 0 → k ∈ T) (S : Finset ι) (hS : k ∉ S) :
        v S = 0 := by
      rw [← sum_powerset_dividend v S]
      exact sum_eq_zero fun T hT ↦ by_contra fun h ↦ hS (mem_powerset.1 hT (hk T h))
    obtain rfl | hij := eq_or_ne i j
    · rfl
    · refine symm v hv i j fun S hiS hjS ↦ ?_
      rw [worth j hj _ (by simp [hij.symm, hjS]), worth i hi _ (by simp [hij, hiS])]
  ext i
  by_cases hi : ∀ T, dividend v T ≠ 0 → i ∈ T
  swap
  · exact off i hi
  -- Every payoff is `0` or `δ v i`, so the products `δ v i * δ v j` are nonnegative; their sum
  -- over `j` is zero, so the term `j = i` is zero.
  have hsum : ∑ j, δ v i * δ v j = 0 := by rw [← mul_sum, sum_eq v hv, mul_zero]
  refine mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ ↦ ?_).1 hsum i (mem_univ i))
  by_cases hj : ∀ T, dividend v T ≠ 0 → j ∈ T
  · rw [← on i j hi hj]
    exact mul_self_nonneg _
  · rw [off j hj, mul_zero]

/-- **Young's characterization of the Shapley value.** Let `ψ` assign a payoff vector to every
set function on a finite player set. Suppose that on the games, the set functions `v` with
`v ∅ = 0`, the payoffs sum to `v univ`, two players have equal payoffs when adding either one to
any coalition containing neither yields the same worth, and a player has the same payoff in two
games in which all its marginal contributions agree. Then `ψ` is the Shapley value on every
game. -/
theorem eq_shapleyValue_of_efficient_of_symmetric_of_marginal
    (ψ : (Finset ι → ℝ) → ι → ℝ)
    (eff : ∀ v : Finset ι → ℝ, v ∅ = 0 → ∑ i, ψ v i = v univ)
    (symm : ∀ v : Finset ι → ℝ, v ∅ = 0 → ∀ i j,
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j)
    (marg : ∀ v w : Finset ι → ℝ, v ∅ = 0 → w ∅ = 0 → ∀ i,
      (∀ S : Finset ι, v (insert i S) - v S = w (insert i S) - w S) → ψ v i = ψ w i) :
    ∀ v : Finset ι → ℝ, v ∅ = 0 → ψ v = shapleyValue v := by
  intro v hv
  refine sub_eq_zero.1 (eq_zero_of_sum_eq_zero_of_symmetric_of_marginal
    (δ := fun v ↦ ψ v - shapleyValue v) (fun v hv ↦ ?_) (fun v hv i j h ↦ ?_)
    (fun v w hv hw i h ↦ ?_) v hv)
  · simp [eff v hv, hv]
  · simp only [Pi.sub_apply, symm v hv i j h, shapleyValue_eq_shapleyValue_of_forall_insert_eq h]
  · simp only [Pi.sub_apply, marg v w hv hw i h]
    rw [le_antisymm (shapleyValue_le_shapleyValue_of_forall_sub_le fun S _ ↦ (h S).le)
      (shapleyValue_le_shapleyValue_of_forall_sub_le fun S _ ↦ (h S).ge)]

end TauCeti
