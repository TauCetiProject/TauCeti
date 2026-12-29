/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Primrec.FreeAlgebra
public import TauCeti.Computability.Primrec.Int
public import TauCeti.NumberTheory.Dioph.MvPolynomial
import TauCeti.Computability.Primrec.Basic

/-!
# Effective coding of integer polynomials for Diophantine witness search

Mathlib's `Poly α` is a subtype of functions `(α → ℕ) → ℤ` carrying a propositional polynomiality
certificate, so a bare `Poly` supplies no syntactic tree for computable algorithms. Rather than
defining a parallel expression type, we represent integer polynomials in variables `α` directly by
Mathlib's `FreeAlgebra.Pre ℤ α` and evaluate them with `FreeAlgebra.liftFun ℤ α`:

* into `MvPolynomial α ℤ` via `FreeAlgebra.liftFun ℤ α MvPolynomial.X`,
* into `Poly α` via `FreeAlgebra.liftFun ℤ α Poly.proj`, and
* into `ℤ` via `FreeAlgebra.liftFun ℤ α v`.

The algebraic properties, `MvPolynomial` comparison, and commutative canonical normalization live
in `TauCeti.Algebra.FreeAlgebra.Pre`; the `Encodable`/`Primcodable` instances, structural
recursion, evaluation, and normalization primitive-recursiveness live in
`TauCeti.Computability.Primrec.FreeAlgebra`. This file supplies the Diophantine specialization
to `ℤ` and `Poly α`:

* `FreeAlgebra.toPoly_liftFun_X`, `FreeAlgebra.liftFun_polyProj_apply`, and
  `FreeAlgebra.liftFun_polyProj_map` connect `FreeAlgebra.liftFun ℤ α Poly.proj` to
  `MvPolynomial.toPoly` and integer evaluation on natural casts;
* `Poly.exists_freeAlgebraPre` records classical existence of a `FreeAlgebra.Pre ℤ α`
  representative for every bare `Poly α` (no computable reification from a bare `Poly` is
  asserted);
* `Primrec₂.freeAlgebra_liftFun_int` and its specializations to `Fin n → ℤ`, `Fin n → ℕ`, and
  `(Fin n → ℤ) × List ℤ` certify primitive-recursive evaluation.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
-/

public section

namespace FreeAlgebra

variable {α β : Type*}

/-- Decoding a pre-term into `MvPolynomial α ℤ` and applying `MvPolynomial.toPoly` agrees with
evaluating directly into `Poly α` via `FreeAlgebra.liftFun ℤ α Poly.proj`. -/
theorem toPoly_liftFun_X (e : Pre ℤ α) :
    MvPolynomial.toPoly (liftFun ℤ α MvPolynomial.X e) = liftFun ℤ α Poly.proj e := by
  have h := map_liftFun (MvPolynomial.toPoly (α := α)).toIntAlgHom MvPolynomial.X e
  exact h.trans (by congr 1; funext i; exact MvPolynomial.toPoly_X i)

/-- Evaluating `FreeAlgebra.liftFun ℤ α Poly.proj e` at a natural assignment equals evaluating
`e` at its integer casts. -/
@[simp]
theorem liftFun_polyProj_apply (e : Pre ℤ α) (x : α → ℕ) :
    liftFun ℤ α Poly.proj e x = liftFun ℤ α (Nat.cast ∘ x) e := by
  rw [← toPoly_liftFun_X, MvPolynomial.toPoly_apply, eval_liftFun_X]

/-- Variable renaming commutes with decoding a pre-term into `Poly α`. -/
theorem liftFun_polyProj_map (f : α → β) (e : Pre ℤ α) :
    liftFun ℤ β Poly.proj (e.map f) = (liftFun ℤ α Poly.proj e).map f := by
  rw [← toPoly_liftFun_X, ← toPoly_liftFun_X, ← rename_liftFun_X, MvPolynomial.toPoly_rename]

end FreeAlgebra

/-- Every native `Poly α` is represented by some `FreeAlgebra.Pre ℤ α` under
`FreeAlgebra.liftFun ℤ α Poly.proj`. This is a classical existence statement: a bare `Poly`
carries only a propositional polynomiality proof and supplies no computable extraction
procedure. -/
theorem Poly.exists_freeAlgebraPre {α : Type*} (f : Poly α) :
    ∃ e : FreeAlgebra.Pre ℤ α, FreeAlgebra.liftFun ℤ α Poly.proj e = f := by
  obtain ⟨e, he⟩ := ((MvPolynomial.polyEquiv α).symm f).exists_liftFun_X
  exact ⟨e, by rw [← FreeAlgebra.toPoly_liftFun_X, he, MvPolynomial.toPoly_polyEquiv_symm]⟩

/-- Integer evaluation of `FreeAlgebra.Pre ℤ α` is primitive recursive whenever variable
evaluation is. -/
theorem Primrec₂.freeAlgebra_liftFun_int {α β : Type*} [Primcodable α] [Primcodable β]
    {v : β → α → ℤ} (hv : Primrec₂ v) :
    Primrec₂ fun (b : β) (e : FreeAlgebra.Pre ℤ α) => FreeAlgebra.liftFun ℤ α (v b) e :=
  hv.freeAlgebra_liftFun Primrec.id Primrec.int_add Primrec.int_mul

namespace FreeAlgebra

/-- Evaluating a `FreeAlgebra.Pre ℤ (Fin n)` at an integer tuple is primitive recursive. -/
theorem primrec₂_liftFun_int_fin (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℤ) (e : Pre ℤ (Fin n)) => liftFun ℤ (Fin n) x e :=
  Primrec.fin_app.freeAlgebra_liftFun_int

/-- Evaluating a `FreeAlgebra.Pre ℤ (Fin n)` at a natural tuple (cast to `ℤ`) is primitive
recursive. -/
theorem primrec₂_liftFun_int_fin_nat (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℕ) (e : Pre ℤ (Fin n)) =>
      liftFun ℤ (Fin n) ((Nat.cast : ℕ → ℤ) ∘ x) e :=
  Primrec₂.freeAlgebra_liftFun_int (v := fun (x : Fin n → ℕ) i => (x i : ℤ))
    (Primrec.int_natCast.comp Primrec.fin_app)

/-- Evaluating a `FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)` at a tuple of `n` free integer variables and a
list of integer witnesses (defaulting to `0` past the end of the list) is primitive recursive. -/
theorem primrec₂_liftFun_int_sum_fin_list (n : ℕ) :
    Primrec₂ fun (p : (Fin n → ℤ) × List ℤ) (e : Pre ℤ (Fin n ⊕ ℕ)) =>
      liftFun ℤ (Fin n ⊕ ℕ) (Sum.elim p.1 fun j => p.2.getD j 0) e :=
  (Primrec₂.sumElim
    (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD 0).comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).freeAlgebra_liftFun_int

end FreeAlgebra
