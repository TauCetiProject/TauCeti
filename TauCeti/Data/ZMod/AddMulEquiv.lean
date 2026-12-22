/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Residues modulo `m * n` as pairs of residues modulo `m` and `n`

For `m, n ≠ 0`, every residue modulo `m * n` is `a + m * b` for unique residues `a` modulo `m` and
`b` modulo `n`, read through their canonical representatives: the mixed-radix digits of the
representative in `[0, m * n)`. This is an equivalence of types, not of rings: the digit `b` is not
additive in the residue. At `m = n = p` it is the form in which the residues modulo `p * p` are
counted fibrewise over their reduction modulo `p`, for instance in local density computations for
polynomials. For a composite length `m * n` it is the input reindexing of the Cooley–Tukey
splitting of the discrete Fourier transform.

## Main definitions

* `TauCeti.zmodAddMulEquiv m n`: the equivalence `(a, b) ↦ a + m * b` from `ZMod m × ZMod n` to
  `ZMod (m * n)`. It takes moduli rather than `ZMod` values, so it is not dot notation on
  `ZMod` and lives in `TauCeti`.
* `TauCeti.zmodSqPairEquiv p n`: tuples of `n` residues modulo `p ^ 2` as pairs of tuples of
  residues modulo `p`, through `(a, b) ↦ a.val + p * b.val` in each slot.

## Main results

* `TauCeti.val_zmodAddMulEquiv`: the representative of `a + m * b` is `a.val + m * b.val`.
* `TauCeti.zmodAddMulEquiv_symm_apply`: the inverse sends `x` to the digits
  `(x.val % m, x.val / m)` of its representative.
* `TauCeti.val_zmodSqPairEquiv_apply`: the representative of slot `i` of
  `TauCeti.zmodSqPairEquiv p n (a, b)` is `(a i).val + p * (b i).val`.
-/

public section

namespace TauCeti

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- A residue `a + m * b` modulo `m * n` built from the canonical lifts of residues `a` modulo `m`
and `b` modulo `n` has canonical lift `a.val + m * b.val`. -/
private theorem val_natCast_val_add_mul_val (a : ZMod m) (b : ZMod n) :
    ((a.val + m * b.val : ℕ) : ZMod (m * n)).val = a.val + m * b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := a.val_lt
  have := b.val_lt
  nlinarith

variable (m n) in
/-- A residue modulo `m * n` is `a + m * b` for unique residues `a` modulo `m` and `b` modulo `n`,
read through their canonical lifts. -/
noncomputable def zmodAddMulEquiv : ZMod m × ZMod n ≃ ZMod (m * n) :=
  Equiv.ofBijective (fun x => ((x.1.val + m * x.2.val : ℕ) : ZMod (m * n))) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, by simp [ZMod.card]⟩
    have h' := congrArg ZMod.val h
    simp only [val_natCast_val_add_mul_val] at h'
    have hm : 0 < m := Nat.pos_of_neZero m
    have h₁ : x.1.val = y.1.val := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· % m) h'
    have h₂ : x.2.val = y.2.val := by
      simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· / m) h'
    exact Prod.ext (ZMod.val_injective _ h₁) (ZMod.val_injective _ h₂)

/-- `TauCeti.zmodAddMulEquiv m n` sends `(a, b)` to the cast of `a.val + m * b.val`. -/
theorem zmodAddMulEquiv_apply (x : ZMod m × ZMod n) :
    zmodAddMulEquiv m n x = ((x.1.val + m * x.2.val : ℕ) : ZMod (m * n)) := by
  rw [zmodAddMulEquiv, Equiv.ofBijective_apply]

/-- The canonical representative of `TauCeti.zmodAddMulEquiv m n (a, b)` is
`a.val + m * b.val`. -/
@[simp]
theorem val_zmodAddMulEquiv (x : ZMod m × ZMod n) :
    (zmodAddMulEquiv m n x).val = x.1.val + m * x.2.val :=
  val_natCast_val_add_mul_val x.1 x.2

/-- The inverse of `TauCeti.zmodAddMulEquiv m n` reads off the digits of the canonical
representative: `x ↦ (x.val % m, x.val / m)`. -/
@[simp]
theorem zmodAddMulEquiv_symm_apply (x : ZMod (m * n)) :
    (zmodAddMulEquiv m n).symm x = (((x.val % m : ℕ) : ZMod m), ((x.val / m : ℕ) : ZMod n)) := by
  have hdiv : x.val / m < n := Nat.div_lt_of_lt_mul x.val_lt
  have hmod : x.val % m < m := Nat.mod_lt _ (Nat.pos_of_neZero m)
  rw [Equiv.symm_apply_eq]
  refine ZMod.val_injective _ ?_
  rw [val_zmodAddMulEquiv, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmod,
    Nat.mod_eq_of_lt hdiv, Nat.mod_add_div]

/-- Tuples of `n` residues modulo `p ^ 2` as pairs `(a, b)` of tuples of residues modulo `p`: the
residue in slot `i` is the class of `(a i).val + p * (b i).val`. -/
noncomputable def zmodSqPairEquiv (p n : ℕ) [NeZero p] :
    (Fin n → ZMod p) × (Fin n → ZMod p) ≃ (Fin n → ZMod (p ^ 2)) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (zmodAddMulEquiv p p).trans (ZMod.ringEquivCongr (sq p).symm).toEquiv)

/-- The canonical representative of slot `i` of `TauCeti.zmodSqPairEquiv p n (a, b)` is
`(a i).val + p * (b i).val`. -/
@[simp]
theorem val_zmodSqPairEquiv_apply [NeZero p] {n : ℕ} (ab : (Fin n → ZMod p) × (Fin n → ZMod p))
    (i : Fin n) : (zmodSqPairEquiv p n ab i).val = (ab.1 i).val + p * (ab.2 i).val := by
  simp [zmodSqPairEquiv, ZMod.ringEquivCongr_val]

end TauCeti
