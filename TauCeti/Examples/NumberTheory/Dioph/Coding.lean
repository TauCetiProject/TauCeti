/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.List
public import TauCeti.NumberTheory.Dioph.RE
import TauCeti.Examples.NumberTheory.Dioph.NormalForm

/-!
# Checks for effective polynomial coding and witness search

These checks exercise `TauCeti.PolyExpr`, its canonical normalization, Mathlib's native
primitive-recursive enumeration `Denumerable.ofNat (List ℕ)`, and `Dioph.rePred`:

* `X - 2` evaluates to `-2` at `0`, retaining signed integer coefficients.
* `free X - witness Y` keeps the free and witness variable blocks distinct.
* `PolyExpr.normalize` identifies `(X + 1) * (X - 1)` with `X * X - 1`.
* `Denumerable.ofNat (List ℕ)` is primitive recursive (`Primrec.ofNat`), visits every finite
  tuple (`Denumerable.ofNat_encode`), and in the zero-witness case (`m = 0`) visits `[]` at `0`
  while `X₀ - 2` cuts out `{x | x 0 = 2}`.
* The even natural numbers are recursively enumerable by `Dioph.rePred`.
-/

public section

namespace TauCeti.Examples.Dioph

open PolyExpr

/-- The polynomial code `X - 2` evaluates to `-2` at `0`, retaining signed coefficients. -/
theorem polyExpr_sub_two_eval_zero :
    (sub (var (0 : Fin 1)) (const 2)).eval (fun _ => 0) = -2 := by
  simp

/-- The code `free X - witness Y` distinguishes the free variable block from the witness block. -/
theorem polyExpr_free_sub_witness_eval :
    (sub (var (Sum.inl (0 : Fin 1))) (var (Sum.inr (0 : ℕ)))).eval
      (Sum.elim ![5] fun _ => 2) = 3 := by
  simp

/-- Canonical normalization identifies `(X + 1) * (X - 1)` with `X * X - 1`. -/
theorem polyExpr_normalize_diff_squares :
    (mul (add (var (0 : Fin 1)) (const 1)) (sub (var 0) (const 1))).normalize =
      (sub (mul (var 0) (var 0)) (const 1)).normalize := by
  rw [normalize_eq_iff]
  simp only [toMvPolynomial_mul, toMvPolynomial_add, toMvPolynomial_sub, toMvPolynomial_var,
    toMvPolynomial_const, map_one]
  ring

/-- Mathlib's `Denumerable.ofNat (List ℕ)` is primitive recursive, visits every finite tuple, and
in the zero-witness case (`m = 0`) visits `[]` at `0` while `X₀ - 2` vanishes for some
`y : Fin 0 → ℕ` exactly when `x 0 = 2`. -/
theorem denumerable_list_and_zero_witness (x : Fin 1 → ℕ) :
    Primrec (Denumerable.ofNat (List ℕ)) ∧
      (∀ {m : ℕ} (y : Fin m → ℕ), ∃ k, Denumerable.ofNat (List ℕ) k = List.ofFn y) ∧
      Denumerable.ofNat (List ℕ) 0 = [] ∧
      ((∃ y : Fin 0 → ℕ,
        (sub (var (Sum.inl 0)) (const 2) : PolyExpr (Fin 1 ⊕ ℕ)).eval
          (Nat.cast ∘ Sum.elim x fun j => if h : j < 0 then y ⟨j, h⟩ else 0) = 0) ↔
        x 0 = 2) := by
  refine ⟨Primrec.ofNat (List ℕ), fun y => ⟨Encodable.encode (List.ofFn y),
      Denumerable.ofNat_encode _⟩, by simp, ?_⟩
  constructor
  · rintro ⟨_, hy⟩
    simp only [eval_sub, eval_var, eval_const, Function.comp_apply, Sum.elim_inl, sub_eq_zero] at hy
    exact_mod_cast hy
  · intro hx
    refine ⟨Fin.elim0, ?_⟩
    simp [hx]

/-- The even natural numbers form a recursively enumerable set, by `Dioph.rePred` applied to
`TauCeti.Examples.Dioph.dioph_even`. -/
theorem rePred_even : REPred fun x : Fin 1 → ℕ => Even (x 0) :=
  dioph_even.rePred

end TauCeti.Examples.Dioph
