/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Rearranging a vector after a strictly antitone shift

Let `x y : Fin n → R` with `y` strictly antitone, and let `x ∘ e` be an antitone rearrangement of
`x`. If `x + y` is a rearrangement of `x ∘ e + y`, then `x` is already antitone
(`TauCeti.comp_eq_of_add_comp_eq_add`). Comparing the sums of squares shows that `x` and `x ∘ e`
have the same pairing with `y`, so `x` monovaries with `y` by the equality case of the
rearrangement inequality.

In general `x + y` is majorized by `x ∘ e + y` (`TauCeti.Majorizes.add`), and this is the case in
which the two majorize each other. On beta-numbers, it says that sorting the shifted exponents
`dᵢ + (N - 1 - i)` of a rearrangement `d` of the parts of a partition `λ` gives the beta-numbers
of `λ` only when `d` is decreasing.

## Main results

* `TauCeti.comp_eq_of_add_comp_eq_add`: if `x + y` rearranges `x ∘ e + y`, then `x ∘ e = x`.
-/

public section

open Finset

namespace TauCeti

/-- **Equality in the shifted rearrangement.** Let `x ∘ e` be an antitone rearrangement of
`x : Fin n → R` and let `y` be strictly antitone. If `x + y`, rearranged by `w`, is `x ∘ e + y`,
then `x` is already antitone: `x ∘ e = x`. -/
theorem comp_eq_of_add_comp_eq_add {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {n : ℕ} {x y : Fin n → R}
    {e w : Equiv.Perm (Fin n)} (he : Antitone (x ∘ e)) (hy : StrictAnti y)
    (h : (x + y) ∘ w = x ∘ e + y) : x ∘ e = x := by
  -- Comparing the sums of squares of the two sides of `h` gives `∑ xᵢ yᵢ = ∑ (x ∘ e)ᵢ yᵢ`.
  have hsq : ∑ i, (x i + y i) ^ 2 = ∑ i, (x (e i) + y i) ^ 2 := by
    rw [← Equiv.sum_comp w fun j ↦ (x j + y j) ^ 2]
    exact sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (congrFun h i)
  have hx2 : ∑ i, x (e i) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp e fun j ↦ x j ^ 2
  have hxy : ∑ i, x i * y i = ∑ i, x (e i) * y i :=
    mul_left_cancel₀ two_ne_zero <| add_left_cancel (a := ∑ i, x i ^ 2) <|
      add_right_cancel (b := ∑ i, y i ^ 2) <| by
        simpa only [add_sq, sum_add_distrib, hx2, mul_assoc, ← mul_sum] using hsq
  -- By the equality case of the rearrangement inequality, `x` monovaries with `y`.
  have key := (he.monovary hy.antitone).sum_comp_perm_mul_eq_sum_mul_iff (σ := e.symm)
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at key
  have hx : Antitone x := hy.trans_monovary
    (key.1 (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hxy))
  simpa using Tuple.unique_antitone (τ := 1) he hx

end TauCeti
