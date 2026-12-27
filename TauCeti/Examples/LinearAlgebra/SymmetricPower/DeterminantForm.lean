/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.DeterminantForm
public import TauCeti.LinearAlgebra.SymmetricPower.FinTwo

/-!
# The determinant form on binary monomials over a field

Checks of `TauCeti.LinearAlgebra.SymmetricPower.DeterminantForm` on `K²` for a field `K`. Write
`x, y` for the standard basis and `v i = x ^ (d - i) * y ^ i`.

* The form pairs `v i` with `v (d - i)` to `(-1) ^ i / d.choose i` times `(x ∧ y) ^ d`.
* For `d = 2` this gives `1` on `x ^ 2, y ^ 2` and `-1 / 2` on `x * y, x * y`.
* Over `𝔽₂` the form is defined for `d = 3`, where `3! = 0`.
-/

public section

open Module SymmetricPower
open scoped TensorProduct

namespace TauCeti.Examples

variable {K : Type*} [Field K] {d : ℕ}

/-- The form pairs `x ^ (d - i) * y ^ i` with `x ^ i * y ^ (d - i)` to `(-1) ^ i / d.choose i` times
`(x ∧ y) ^ d`. -/
theorem determinantForm_symFinTwoMonomial (hd : ∀ i ≤ d, IsUnit (d.choose i : K)) {i : ℕ}
    (hi : i ≤ d) :
    determinantForm ⟨Pi.basisFun K (Fin 2)⟩ hd (symFinTwoMonomial K d i)
        (symFinTwoMonomial K d (d - i)) =
      ((-1) ^ i / d.choose i : K) •
        ⨂ₛ[K] (_ : Fin d), exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] := by
  have hrev : (⟨d - i, by omega⟩ : Fin (d + 1)) = (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (d + 1)).rev :=
    Fin.ext (by simp [Fin.val_rev])
  have hsub : (⟨d - (d - i), by omega⟩ : Fin (d + 1)) = ⟨i, Nat.lt_succ_of_le hi⟩ :=
    Fin.ext (Nat.sub_sub_self hi)
  rw [symFinTwoMonomial_eq_symmetricPower, symFinTwoMonomial_eq_symmetricPower, hsub, hrev,
    Basis.symmetricPower_apply, Basis.symmetricPower_apply, determinantForm_tprodOfSym,
    ite_eq_left rfl, Ring.inverse_eq_inv', div_eq_mul_inv]
  simp only [Pi.basisFun_apply]

/-- For `d = 2` the form pairs `x ^ 2` with `y ^ 2` to `(x ∧ y) ^ 2`. -/
example (hd : ∀ i ≤ 2, IsUnit (Nat.choose 2 i : K)) :
    determinantForm ⟨Pi.basisFun K (Fin 2)⟩ hd (symFinTwoMonomial K 2 0)
        (symFinTwoMonomial K 2 2) =
      ⨂ₛ[K] (_ : Fin 2), exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] := by
  simpa using determinantForm_symFinTwoMonomial hd (Nat.zero_le 2)

/-- For `d = 2` the form pairs `x * y` with itself to `-1 / 2` times `(x ∧ y) ^ 2`. -/
example (hd : ∀ i ≤ 2, IsUnit (Nat.choose 2 i : K)) :
    determinantForm ⟨Pi.basisFun K (Fin 2)⟩ hd (symFinTwoMonomial K 2 1)
        (symFinTwoMonomial K 2 1) =
      (-1 / 2 : K) •
        ⨂ₛ[K] (_ : Fin 2), exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] := by
  simpa using determinantForm_symFinTwoMonomial hd one_le_two

/-- Over `𝔽₂` the hypothesis of the form holds in degree `3`, where `3!` vanishes. -/
example : (∀ i ≤ 3, IsUnit (Nat.choose 3 i : ZMod 2)) ∧ ((3).factorial : ZMod 2) = 0 := by decide

end TauCeti.Examples
