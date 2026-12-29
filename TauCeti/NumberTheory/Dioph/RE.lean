/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import TauCeti.Computability.Primrec.FreeAlgebra
public import TauCeti.NumberTheory.Dioph.NormalForm
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.RE
import TauCeti.Data.List.OfFn

/-!
# Diophantine sets are recursively enumerable

Given a finite syntactic code `e : FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)` for an integer polynomial in
`n` free variables and natural-number witness indices, a witness arity `m : ℕ`, and an input tuple
`x : Fin n → ℕ`, the existence of a length-`m` witness tuple `y : Fin m → ℕ` making `e` evaluate
to `0` is recursively enumerable (`REPred`), uniformly in `(e, m, x)`. The search runs via
`REPred.exists_ofFn` and `REPred.exists` (which uniformizes c.e. relations using `decode` and
`Nat.rfindOpt`). In both uniform searches, witness indices `j ≥ m` outside the supplied arity `m`
are silently assigned `0`; in particular, `m = 0` sets every witness variable to `0` without
requiring the expressions to be witness-free.

Combined with the finite Diophantine normal form (`Dioph.exists_fin_mvPolynomial`), this shows
that every Diophantine subset of `Fin n → ℕ` is recursively enumerable (`Dioph.rePred`), which is
one direction of the theorem of Matiyasevich, Robinson, Davis and Putnam. Separately, for
witness-free codes over `Fin n`, testing vanishing at an input tuple is primitive recursive
(`primrecPred_liftFun_nat_eq_zero`, `primrecPred_liftFun_int_eq_zero`), and the analogous uniform
witness search holds for finite systems of polynomial equations with integer witnesses.

## Main results

* `TauCeti.primrecPred_liftFun_nat_eq_zero`, `TauCeti.primrecPred_liftFun_int_eq_zero`:
  standalone primitive-recursive zero tests for witness-free codes over `Fin n`.
* `TauCeti.rePred_exists_liftFun_nat_eq_zero`: uniform witness search over `ℕ`.
* `MvPolynomial.rePred_exists_eval_nat_eq_zero`: for a fixed integer polynomial `p`, the set of
  natural tuples `x` such that `p (x, y) = 0` has a natural solution `y` is recursively
  enumerable.
* `Dioph.rePred`: every Diophantine set `S : Set (Fin n → ℕ)` is recursively enumerable.
* `TauCeti.rePred_exists_forall_mem_liftFun_int_eq_zero`: uniform finite-system witness search
  over `ℤ`.
* `TauCeti.rePred_exists_forall_mvPolynomial_eval_int_eq_zero`: for a fixed finite system of
  integer polynomials, the set of integer tuples `x` admitting an integer solution `y` is
  recursively enumerable.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §8,
  Theorem 8.1 (the witness-search direction).
-/

public section

namespace TauCeti

/-- For a witness-free code over `Fin n`, testing whether it vanishes at a natural input tuple
(cast to `ℤ`) is primitive recursive. -/
theorem primrecPred_liftFun_nat_eq_zero (n : ℕ) :
    PrimrecPred fun p : FreeAlgebra.Pre ℤ (Fin n) × (Fin n → ℕ) =>
      FreeAlgebra.liftFun ℤ (Fin n) ((Nat.cast : ℕ → ℤ) ∘ p.2) p.1 = 0 :=
  Primrec.eq.comp ((FreeAlgebra.primrec₂_liftFun_int_fin_nat n).comp Primrec.snd Primrec.fst)
    (Primrec.const 0)

/-- For a witness-free code over `Fin n`, testing whether it vanishes at an integer input tuple is
primitive recursive. -/
theorem primrecPred_liftFun_int_eq_zero (n : ℕ) :
    PrimrecPred fun p : FreeAlgebra.Pre ℤ (Fin n) × (Fin n → ℤ) =>
      FreeAlgebra.liftFun ℤ (Fin n) p.2 p.1 = 0 :=
  Primrec.eq.comp ((FreeAlgebra.primrec₂_liftFun_int_fin n).comp Primrec.snd Primrec.fst)
    (Primrec.const 0)

/-- **Uniform witness search over `ℕ`.** Given a polynomial expression `e` in `n` free variables
and natural-number witness variables, a witness arity `m`, and an input tuple `x : Fin n → ℕ`, the
existence of `y : Fin m → ℕ` making `e` vanish is recursively enumerable uniformly in `(e, m, x)`.
Witness indices `j ≥ m` outside the supplied arity are assigned `0`; in particular, for `m = 0`
every witness variable is evaluated at `0`, without requiring `e` to be witness-free. -/
theorem rePred_exists_liftFun_nat_eq_zero (n : ℕ) :
    REPred fun p : (FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ) =>
      ∃ y : Fin p.1.2 → ℕ,
        FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ)
          ((Nat.cast : ℕ → ℤ) ∘ Sum.elim p.2 fun j => if h : j < p.1.2 then y ⟨j, h⟩ else 0) p.1.1 =
          0 := by
  have hv : Primrec₂ fun (q : ((FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) × List ℕ)
      (v : Fin n ⊕ ℕ) =>
      ((Nat.cast : ℕ → ℤ) ∘ Sum.elim q.1.2 fun j => q.2.getD j 0) v :=
    Primrec.int_natCast.comp (Primrec₂.sumElim
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
  have heval : PrimrecPred
      fun q : ((FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) × List ℕ =>
      FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ)
        ((Nat.cast : ℕ → ℤ) ∘ Sum.elim q.1.2 fun j => q.2.getD j 0) q.1.1.1 = 0 :=
    Primrec.eq.comp
      (hv.freeAlgebra_liftFun_int.comp Primrec.id (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 0)
  exact (REPred.exists_ofFn (Primrec.snd.comp Primrec.fst).to_comp
    heval.computablePred.to_re).of_eq fun p =>
      exists_congr fun y => by simp only [List.getD_ofFn]

private theorem sumElim_zeroExtend_comp_map_val {α β : Type*} [Zero β] {m : ℕ}
    (x : α → β) (y : Fin m → β) :
    (Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) ∘ Sum.map id Fin.val =
      Sum.elim x y := by
  ext (i | j)
  · rfl
  · simp [j.isLt]

/-- For any integer polynomial `p` in `n` free variables and `m` witness variables, the set of
natural tuples `x` for which `p (x, y) = 0` has a natural solution `y` is recursively
enumerable. -/
theorem _root_.MvPolynomial.rePred_exists_eval_nat_eq_zero {n m : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ, MvPolynomial.eval (Nat.cast ∘ Sum.elim x y) p = 0 := by
  obtain ⟨e, he⟩ := p.exists_liftFun_X
  let e' : FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ) := e.map (Sum.map id Fin.val)
  have hre : REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ,
        FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ)
          ((Nat.cast : ℕ → ℤ) ∘ Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) e' = 0 :=
    (rePred_exists_liftFun_nat_eq_zero n).comp
      ((Computable.const (e', m)).pair Computable.id)
  refine hre.of_eq fun x => exists_congr fun y => ?_
  rw [← he, FreeAlgebra.eval_liftFun_X, FreeAlgebra.liftFun_map, Function.comp_assoc,
    sumElim_zeroExtend_comp_map_val]

/-- **Uniform finite-system witness search over `ℤ`.** Given a finite list of polynomial
expressions in `n` free variables and integer witness variables, a witness arity `m`, and an input
tuple `x : Fin n → ℤ`, the existence of `y : Fin m → ℤ` solving all equations simultaneously is
recursively enumerable uniformly in `(es, m, x)`. Witness indices `j ≥ m` outside the supplied
arity are assigned `0`; in particular, for `m = 0` every witness variable is evaluated at `0`,
without requiring the expressions to be witness-free. -/
theorem rePred_exists_forall_mem_liftFun_int_eq_zero (n : ℕ) :
    REPred fun p : (List (FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ) =>
      ∃ y : Fin p.1.2 → ℤ,
        ∀ e ∈ p.1.1,
          FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ)
            (Sum.elim p.2 fun j => if h : j < p.1.2 then y ⟨j, h⟩ else 0) e = 0 := by
  have henv : Primrec
      fun q : ((List (FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × List ℤ =>
      (q.1.2, q.2) :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
  have heq : PrimrecRel fun (e : FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ))
      (q : ((List (FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × List ℤ) =>
      FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ) (Sum.elim q.1.2 fun j => q.2.getD j 0) e = 0 :=
    Primrec.eq.comp
      ((FreeAlgebra.primrec₂_liftFun_int_sum_fin_list n).comp (henv.comp Primrec.snd) Primrec.fst)
      (Primrec.const 0)
  have hall : PrimrecPred
      fun q : ((List (FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × List ℤ =>
      ∀ e ∈ q.1.1.1,
        FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ) (Sum.elim q.1.2 fun j => q.2.getD j 0) e = 0 :=
    heq.forall_mem_list.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.id
  exact (REPred.exists_ofFn (Primrec.snd.comp Primrec.fst).to_comp
    hall.computablePred.to_re).of_eq fun p =>
      exists_congr fun y => by simp only [List.getD_ofFn]

/-- For any finite system of integer polynomials in `n` free variables and `m` witness variables,
the set of integer tuples `x` for which the system has an integer solution `y` is recursively
enumerable. -/
theorem rePred_exists_forall_mvPolynomial_eval_int_eq_zero {n m r : ℕ}
    (p : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j : Fin r, MvPolynomial.eval (Sum.elim x y) (p j) = 0 := by
  choose e he using fun j : Fin r => (p j).exists_liftFun_X
  let es : List (FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)) :=
    List.ofFn fun j => (e j).map (Sum.map id Fin.val)
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ,
        ∀ f ∈ es,
          FreeAlgebra.liftFun ℤ (Fin n ⊕ ℕ)
            (Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) f = 0 :=
    (rePred_exists_forall_mem_liftFun_int_eq_zero n).comp
      ((Computable.const (es, m)).pair Computable.id)
  refine hre.of_eq fun x => exists_congr fun y => ?_
  simp only [es, List.forall_mem_ofFn_iff]
  refine forall_congr' fun j => ?_
  rw [← he j, FreeAlgebra.eval_liftFun_X, FreeAlgebra.liftFun_map,
    sumElim_zeroExtend_comp_map_val]

end TauCeti

namespace Dioph

/-- **Every Diophantine set is recursively enumerable** (the witness-search direction of the
Matiyasevich–Robinson–Davis–Putnam theorem). -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (d : Dioph S) : REPred fun x => x ∈ S := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  exact p.rePred_exists_eval_nat_eq_zero.of_eq fun x => (hp x).symm

end Dioph
