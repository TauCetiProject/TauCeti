/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.Order.Filter.Germ
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Tendsto
import TauCeti.Data.Pi.Countable

/-!
# Uncountable reduced products

* `Filter.Product.uncountable_of_tendsto_card`: for a nontrivial filter, the reduced product
  of nonempty finite types is uncountable if their cardinalities tend to infinity.
* `Ultrafilter.uncountable_product_zmod`: the ultraproduct of `ZMod j` over a nonprincipal
  ultrafilter on the positive integers is uncountable.

## References

* Bhatt and Mathew, *The arc-topology*, §3, Example 3.12, Construction 3.13 and Definition 3.15
  for the relation between product sheaves and ultraproducts.
-/

public section

open Filter

/-- For a nontrivial filter `l`, the reduced product of nonempty finite types is uncountable
if their cardinalities tend to infinity along `l`. -/
theorem Filter.Product.uncountable_of_tendsto_card {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {l : Filter ι} [l.NeBot]
    (h : Tendsto (fun i ↦ Fintype.card (A i)) l atTop) : Uncountable (l.Product A) := by
  -- At index i, encode as many initial bits as fit in A i.
  let n (i : ι) := Nat.log 2 (Fintype.card (A i))
  have fits (i : ι) : Fintype.card (Fin (n i) → Bool) ≤ Fintype.card (A i) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_log_le_self 2 Fintype.card_ne_zero
  let e (i : ι) := Classical.choice (Function.Embedding.nonempty_of_card_le (fits i))
  let f (x : ℕ → Bool) : l.Product A :=
    (fun i ↦ e i (fun k ↦ x k.val) : ∀ i, A i)
  refine Function.Injective.uncountable (f := f) fun x y hxy ↦ ?_
  funext k
  obtain ⟨i, hi, he⟩ :=
    ((tendsto_atTop.mp h (2 ^ (k + 1))).and (Filter.Product.coe_eq_coe.mp hxy)).exists
  have hk : k < n i := Nat.le_log_of_pow_le (by decide) hi
  exact congrFun ((e i).injective he) ⟨k, hk⟩

/-- For a nonprincipal ultrafilter on the positive integers, the ultraproduct of the
residue rings `ZMod j` is uncountable. -/
theorem Ultrafilter.uncountable_product_zmod (U : Ultrafilter ℕ+)
    (hU : ∀ j, U ≠ pure j) :
    Uncountable ((U : Filter ℕ+).Product fun j ↦ ZMod j.val) := by
  have h : (U : Filter ℕ+) ≤ cofinite :=
    U.le_cofinite_or_eq_pure.resolve_right fun ⟨j, hj⟩ ↦ hU j hj
  have hj := PNat.coe_injective.tendsto_cofinite.mono_left h
  rw [Nat.cofinite_eq_atTop] at hj
  apply Filter.Product.uncountable_of_tendsto_card
  simpa only [ZMod.card] using hj
