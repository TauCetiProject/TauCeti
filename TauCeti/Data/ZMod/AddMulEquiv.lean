/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Residues modulo `p ^ 2` as pairs of residues modulo `p`

For `p ≠ 0`, every residue modulo `p ^ 2` is `a + p * b` for unique residues `a`, `b` modulo `p`,
read through their canonical representatives: the base-`p` digits of the representative in
`[0, p ^ 2)`. This is an equivalence of types, not of rings: the digit `b` is not additive in the
residue. It is the form in which the residues modulo `p ^ 2` are counted fibrewise over their
reduction modulo `p`, for instance in local density computations for polynomials.

## Main definitions

* `TauCeti.zmodAddMulEquiv p`: the equivalence `(a, b) ↦ a + p * b` from `ZMod p × ZMod p` to
  `ZMod (p ^ 2)`. It takes a modulus rather than a `ZMod` value, so it is not dot notation on
  `ZMod` and lives in `TauCeti`.

## Main results

* `TauCeti.val_zmodAddMulEquiv`: the representative of `a + p * b` is `a.val + p * b.val`.
* `TauCeti.zmodAddMulEquiv_symm_apply`: the inverse sends `x` to the base-`p` digits
  `(x.val % p, x.val / p)` of its representative.
-/

public section

namespace TauCeti

variable {p : ℕ} [NeZero p]

/-- A residue `a + p * b` modulo `p ^ 2` built from the canonical lifts of residues `a`, `b`
modulo `p` has canonical lift `a.val + p * b.val`. -/
private theorem val_natCast_val_add_mul_val (a b : ZMod p) :
    ((a.val + p * b.val : ℕ) : ZMod (p ^ 2)).val = a.val + p * b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := a.val_lt
  have := b.val_lt
  nlinarith

variable (p) in
/-- A residue modulo `p ^ 2` is `a + p * b` for unique residues `a`, `b` modulo `p`, read through
their canonical lifts. -/
noncomputable def zmodAddMulEquiv : ZMod p × ZMod p ≃ ZMod (p ^ 2) :=
  Equiv.ofBijective (fun x => ((x.1.val + p * x.2.val : ℕ) : ZMod (p ^ 2))) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, by simp [ZMod.card, sq]⟩
    have h' := congrArg ZMod.val h
    simp only [val_natCast_val_add_mul_val] at h'
    have hp : 0 < p := Nat.pos_of_neZero p
    have h₁ : x.1.val = y.1.val := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· % p) h'
    have h₂ : x.2.val = y.2.val := by
      simpa [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· / p) h'
    exact Prod.ext (ZMod.val_injective _ h₁) (ZMod.val_injective _ h₂)

/-- The canonical representative of `TauCeti.zmodAddMulEquiv p (a, b)` is `a.val + p * b.val`. -/
@[simp]
theorem val_zmodAddMulEquiv (x : ZMod p × ZMod p) :
    (zmodAddMulEquiv p x).val = x.1.val + p * x.2.val :=
  val_natCast_val_add_mul_val x.1 x.2

/-- The inverse of `TauCeti.zmodAddMulEquiv p` reads off the base-`p` digits of the canonical
representative: `x ↦ (x.val % p, x.val / p)`. -/
@[simp]
theorem zmodAddMulEquiv_symm_apply (x : ZMod (p ^ 2)) :
    (zmodAddMulEquiv p).symm x = (((x.val % p : ℕ) : ZMod p), ((x.val / p : ℕ) : ZMod p)) := by
  have hdiv : x.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using x.val_lt)
  rw [Equiv.symm_apply_eq]
  refine ZMod.val_injective _ ?_
  rw [val_zmodAddMulEquiv, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod,
    Nat.mod_eq_of_lt hdiv, Nat.mod_add_div]

end TauCeti
