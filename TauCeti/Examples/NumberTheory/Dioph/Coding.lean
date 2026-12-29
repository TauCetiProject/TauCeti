/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dioph.RE
import TauCeti.Examples.NumberTheory.Dioph.NormalForm

/-!
# Checks for effective polynomial coding and witness search

These checks exercise `FreeAlgebra.Pre ℤ`, `FreeAlgebra.liftFun ℤ`,
`FreeAlgebra.Pre.commNormalize`, zero-witness evaluation, and `Dioph.rePred`:

* `X - 2` evaluates to `-2` at `0`, retaining signed integer coefficients.
* `free X - witness Y` keeps the free and witness variable blocks distinct.
* `FreeAlgebra.Pre.commNormalize` identifies `(X + 1) * (X - 1)` with `X * X - 1`.
* In the zero-witness case (`m = 0`), `X₀ - 2` vanishes for some `y : Fin 0 → ℕ` exactly when
  `x 0 = 2`.
* The even natural numbers are recursively enumerable by `Dioph.rePred`.
-/

public section

namespace TauCeti.Examples.Dioph

open FreeAlgebra FreeAlgebra.Pre

/-- The polynomial code `X - 2` evaluates to `-2` at `0`, retaining signed coefficients. -/
theorem freeAlgebraPre_sub_two_eval_zero :
    liftFun ℤ (Fin 1) (fun _ => 0) (sub (of (0 : Fin 1)) (ofScalar 2)) = -2 := by
  simp

/-- The code `free X - witness Y` distinguishes the free variable block from the witness block. -/
theorem freeAlgebraPre_free_sub_witness_eval :
    liftFun ℤ (Fin 1 ⊕ ℕ) (Sum.elim (![5] : Fin 1 → ℤ) fun _ => 2)
      (sub (of (Sum.inl (0 : Fin 1))) (of (Sum.inr (0 : ℕ)))) = 3 := by
  simp

/-- Commutative normalization identifies `(X + 1) * (X - 1)` with `X * X - 1`. -/
theorem freeAlgebraPre_commNormalize_diff_squares :
    (mul (add (of (0 : Fin 1)) (ofScalar 1)) (sub (of 0) (ofScalar 1))).commNormalize =
      (sub (mul (of 0) (of 0)) (ofScalar 1)).commNormalize := by
  rw [commNormalize_eq_iff]
  simp only [liftFun_mul, liftFun_add, liftFun_sub, liftFun_of, liftFun_ofScalar, map_one]
  ring

/-- In the zero-witness case (`m = 0`), `X₀ - 2` vanishes for some `y : Fin 0 → ℕ` exactly when
`x 0 = 2`. -/
theorem freeAlgebraPre_sub_two_zero_witness (x : Fin 1 → ℕ) :
    (∃ y : Fin 0 → ℕ,
      liftFun ℤ (Fin 1 ⊕ ℕ)
        ((Nat.cast : ℕ → ℤ) ∘ Sum.elim x fun j => if h : j < 0 then y ⟨j, h⟩ else 0)
        (sub (of (Sum.inl 0)) (ofScalar 2)) = 0) ↔
      x 0 = 2 := by
  constructor
  · rintro ⟨_, hy⟩
    simp only [liftFun_sub, liftFun_of, liftFun_ofScalar, map_ofNat, Function.comp_apply,
      Sum.elim_inl, sub_eq_zero] at hy
    exact_mod_cast hy
  · intro hx
    refine ⟨Fin.elim0, ?_⟩
    simp [hx]

/-- The even natural numbers form a recursively enumerable set, by `Dioph.rePred` applied to
`TauCeti.Examples.Dioph.dioph_even`. -/
theorem rePred_even : REPred fun x : Fin 1 → ℕ => Even (x 0) :=
  dioph_even.rePred

end TauCeti.Examples.Dioph
