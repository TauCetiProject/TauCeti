/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Forcing.LtPartialFunction

/-!
# Regression examples: partial functions of size less than `κ`

* The collapse of the reals to `ℵ₁`, by countable partial functions from `ω₁` to `ℕ → Bool`, is
  countably closed, and its range requirements are dense.
* For the finite cardinal `κ = 2`, whose conditions decide at most one coordinate, the conditions
  `{0 ↦ true}` and `{1 ↦ true}` agree but have no common strengthening. So the hypothesis
  `ℵ₀ ≤ κ` of `TauCeti.Forcing.LtPartialFunction.exists_le_le_iff_agree` cannot be dropped.
-/

open Cardinal TauCeti.Forcing LtPartialFunction

-- The collapse of the reals to `ℵ₁` is countably closed.
example :
    IsCountablyClosed (LtPartialFunction ℵ₁ fun _ : (ℵ₁ : Cardinal.{0}).ord.ToType => ℕ → Bool) :=
  isLtClosed_aleph_one_iff.1 (isLtClosed isRegular_aleph_one)

-- Every real is densely a value of a condition of the collapse.
example (x : ℕ → Bool) :
    IsCoinitial {p : LtPartialFunction ℵ₁ fun _ : (ℵ₁ : Cardinal.{0}).ord.ToType => ℕ → Bool |
      ∃ i, p.lookup i = some x} :=
  isCoinitial_setOf_exists_lookup_eq_some aleph0_lt_aleph_one.le (mk_ord_toType _).ge x

-- For `κ = 2`, agreement does not give a common strengthening.
example : ∃ p q : LtPartialFunction 2 (fun _ : ℕ => Bool), p.Agree q ∧ ¬∃ r, r ≤ p ∧ r ≤ q := by
  have hlt (n : ℕ) : #{i | (if i = n then some true else none : Option Bool).isSome} < 2 := by
    have : {i | (if i = n then some true else none : Option Bool).isSome} = {n} := by
      ext
      simp
    rw [this, mk_singleton]
    exact one_lt_two
  refine ⟨⟨_, hlt 0⟩, ⟨_, hlt 1⟩, agree_iff.2 fun i b b' hb hb' => ?_, ?_⟩
  · dsimp only at hb hb'
    split_ifs at hb hb'
    simp_all
  · rintro ⟨r, hr0, hr1⟩
    -- A common strengthening would decide both `0` and `1`.
    have h0 : r.lookup 0 = some true := le_def.1 hr0 (by simp)
    have h1 : r.lookup 1 = some true := le_def.1 hr1 (by simp)
    have hsub : ({0, 1} : Set ℕ) ⊆ r.dom := by
      simp [Set.insert_subset_iff, h0, h1]
    have := (mk_le_mk_of_subset hsub).trans_lt r.mk_dom_lt
    rw [mk_insert (by simp), mk_singleton] at this
    simp [one_add_one_eq_two] at this
