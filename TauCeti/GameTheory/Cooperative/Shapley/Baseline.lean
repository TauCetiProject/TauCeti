/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Shapley.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Logic.Function.DependsOn
import TauCeti.GameTheory.Cooperative.Shapley.Properties

/-!
# The baseline game of a function of several variables

For a real function `f` of several variables, an input `x` and a baseline `x₀`, the baseline
game assigns to a coalition `S` of coordinates the change of `f` when the coordinates in `S`
move from the baseline to the input:
`baselineGame f x x₀ S = f (S.piecewise x x₀) - f x₀`. Its Shapley value attributes the
difference `f x - f x₀` to the coordinates.

## Main definitions

* `TauCeti.baselineGame`: the baseline game of `f` at the input `x` with the baseline `x₀`.

## Main statements

* `TauCeti.sum_shapleyValue_baselineGame`: completeness, the Shapley values sum to
  `f x - f x₀`.
* `TauCeti.shapleyValue_baselineGame_of_additive`: for `f z = c + ∑ j, g j (z j)`, the Shapley
  value of the coordinate `i` is `g i (x i) - g i (x₀ i)`.
* `TauCeti.shapleyValue_baselineGame_eq_zero_of_eq` and
  `DependsOn.shapleyValue_baselineGame_eq_zero`: a coordinate where the input equals the
  baseline, or on which `f` does not depend, has Shapley value zero.
* `TauCeti.shapleyValue_baselineGame_symm`: the exchange of the input and the baseline negates
  the Shapley values.
* `TauCeti.shapleyValue_baselineGame_of_pair`: the Shapley value for two coordinates.

## References

* M. Sundararajan and A. Najmi, *The many Shapley values for model explanation*, ICML 2020,
  arXiv:1908.08474, Section 2.3, equation (3). The set function there is
  `S ↦ f (S.piecewise x x₀)`, which has the same marginal contributions as `baselineGame f x x₀`.
-/

public noncomputable section

open Finset Function

namespace TauCeti

variable {ι : Type*} {α : ι → Type*}

section DecidableEq

variable [DecidableEq ι]

/-- The baseline game of a function `f` of several variables at the input `x` with the baseline
`x₀`: the coalition `S` is worth the change of `f` when the coordinates in `S` move from the
baseline to the input. -/
def baselineGame (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) : Finset ι → ℝ :=
  fun S ↦ f (S.piecewise x x₀) - f x₀

/-- The worth of a coalition in the baseline game. -/
@[simp]
theorem baselineGame_apply (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) (S : Finset ι) :
    baselineGame f x x₀ S = f (S.piecewise x x₀) - f x₀ := (rfl)

/-- The baseline game is a game: the empty coalition has worth zero. -/
theorem baselineGame_empty (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) :
    baselineGame f x x₀ ∅ = 0 := by
  rw [baselineGame_apply, piecewise_empty, sub_self]

/-- Adding the coordinate `i` to a coalition moves the coordinate `i` to the input. -/
theorem baselineGame_insert (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) (i : ι) (S : Finset ι) :
    baselineGame f x x₀ (insert i S) = f (update (S.piecewise x x₀) i (x i)) - f x₀ := by
  rw [baselineGame_apply, piecewise_insert]

/-- The baseline game is additive in the function. -/
@[simp]
theorem baselineGame_add (f g : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) :
    baselineGame (f + g) x x₀ = baselineGame f x x₀ + baselineGame g x x₀ := by
  ext S
  simp only [baselineGame_apply, Pi.add_apply, add_sub_add_comm]

/-- The baseline game is homogeneous in the function. -/
@[simp]
theorem baselineGame_smul (c : ℝ) (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) :
    baselineGame (c • f) x x₀ = c • baselineGame f x x₀ := by
  ext S
  simp only [baselineGame_apply, Pi.smul_apply, smul_eq_mul, mul_sub]

end DecidableEq

variable [Fintype ι] [DecidableEq ι]

/-- The grand coalition of the baseline game is worth `f x - f x₀`. -/
theorem baselineGame_univ (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) :
    baselineGame f x x₀ univ = f x - f x₀ := by
  rw [baselineGame_apply, piecewise_univ]

/-- The exchange of the input and the baseline: the coalition `S` of the exchanged game is
worth the worth of `Sᶜ` minus the worth of the grand coalition in the original game. -/
theorem baselineGame_symm (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) (S : Finset ι) :
    baselineGame f x₀ x S = baselineGame f x x₀ Sᶜ - baselineGame f x x₀ univ := by
  rw [baselineGame_apply, baselineGame_apply, baselineGame_univ, piecewise_compl,
    sub_sub_sub_cancel_right]

/-- The baseline game of an additive function `z ↦ c + ∑ j, g j (z j)` is the additive game
with the payoffs `g j (x j) - g j (x₀ j)`. -/
theorem baselineGame_fun_add_sum (c : ℝ) (g : ∀ i, α i → ℝ) (x x₀ : ∀ i, α i) :
    baselineGame (fun z ↦ c + ∑ j, g j (z j)) x x₀ =
      fun S ↦ ∑ j ∈ S, (g j (x j) - g j (x₀ j)) := by
  ext S
  rw [baselineGame_apply, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  calc ∑ j, (g j (S.piecewise x x₀ j) - g j (x₀ j))
      = ∑ j ∈ S, (g j (S.piecewise x x₀ j) - g j (x₀ j)) :=
        (sum_subset (subset_univ S) fun j _ hj ↦ by
          rw [piecewise_eq_of_notMem _ _ _ hj, sub_self]).symm
    _ = ∑ j ∈ S, (g j (x j) - g j (x₀ j)) :=
        sum_congr rfl fun j hj ↦ by rw [piecewise_eq_of_mem _ _ _ hj]

/-- **Completeness**: the Shapley values of the baseline game sum to `f x - f x₀`. -/
theorem sum_shapleyValue_baselineGame (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) :
    ∑ i, shapleyValue (baselineGame f x x₀) i = f x - f x₀ := by
  rw [sum_shapleyValue, baselineGame_univ, baselineGame_empty, sub_zero]

/-- For an additive function, the Shapley value of the baseline game at the coordinate `i` is
the change of the `i`-th summand. -/
theorem shapleyValue_baselineGame_of_additive (c : ℝ) (g : ∀ i, α i → ℝ) (x x₀ : ∀ i, α i)
    (i : ι) :
    shapleyValue (baselineGame (fun z ↦ c + ∑ j, g j (z j)) x x₀) i =
      g i (x i) - g i (x₀ i) := by
  rw [baselineGame_fun_add_sum, shapleyValue_fun_sum_eq_self]

/-- A coordinate where the input equals the baseline has Shapley value zero in the baseline
game. -/
theorem shapleyValue_baselineGame_eq_zero_of_eq (f : (∀ i, α i) → ℝ) {x x₀ : ∀ i, α i} {i : ι}
    (h : x i = x₀ i) : shapleyValue (baselineGame f x x₀) i = 0 := by
  refine shapleyValue_eq_zero_of_forall_insert_eq fun S hS ↦ ?_
  rw [baselineGame_insert, h, ← piecewise_eq_of_notMem S x x₀ hS, update_eq_self,
    baselineGame_apply]

/-- If `f` depends only on the coordinates in `s`, a coordinate outside `s` has Shapley value
zero in the baseline game. -/
theorem _root_.DependsOn.shapleyValue_baselineGame_eq_zero {f : (∀ i, α i) → ℝ} {s : Set ι}
    (hf : DependsOn f s) (x x₀ : ∀ i, α i) {i : ι} (hi : i ∉ s) :
    shapleyValue (baselineGame f x x₀) i = 0 := by
  refine shapleyValue_eq_zero_of_forall_insert_eq fun S _ ↦ ?_
  rw [baselineGame_insert, baselineGame_apply,
    hf fun j hj ↦ update_of_ne (hj.ne_of_notMem hi) _ _]

/-- **Exchange**: exchanging the input and the baseline negates the Shapley values of the
baseline game. -/
theorem shapleyValue_baselineGame_symm (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) :
    shapleyValue (baselineGame f x₀ x) = -shapleyValue (baselineGame f x x₀) := by
  have h : baselineGame f x₀ x =
      -fun S ↦ baselineGame f x x₀ univ - baselineGame f x x₀ Sᶜ := by
    ext S
    rw [baselineGame_symm, Pi.neg_apply, neg_sub]
  rw [h, shapleyValue_neg, shapleyValue_fun_sub_compl]

/-- For two coordinates `i ≠ j`, the Shapley value of `i` in the baseline game is the average of
the change of `f` when the coordinate `i` moves from the baseline to the input, with the
coordinate `j` at the baseline and with the coordinate `j` at the input. -/
theorem shapleyValue_baselineGame_of_pair (f : (∀ i, α i) → ℝ) (x x₀ : ∀ i, α i) {i j : ι}
    (hij : i ≠ j) (hu : (univ : Finset ι) = {i, j}) :
    shapleyValue (baselineGame f x x₀) i =
      ((f (update x₀ i (x i)) - f x₀) + (f x - f (update x₀ j (x j)))) / 2 := by
  rw [shapleyValue_of_pair _ hij hu, ← hu, baselineGame_univ, baselineGame_empty, sub_zero]
  simp only [baselineGame_apply, piecewise_singleton, sub_sub_sub_cancel_right]

end TauCeti
