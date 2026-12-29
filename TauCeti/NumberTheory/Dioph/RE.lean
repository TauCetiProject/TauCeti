/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import TauCeti.Computability.Primrec.Tuple
public import TauCeti.NumberTheory.Dioph.Coding
public import TauCeti.NumberTheory.Dioph.NormalForm
import TauCeti.Computability.RE

/-!
# Diophantine sets are recursively enumerable

Given a finite syntactic code `e : PolyExpr (Fin n ⊕ ℕ)` for an integer polynomial in `n` free
variables and a finite block of `m` witness variables, searching through the primitive-recursive
witness enumeration `TauCeti.enumTuple m` and halting when `e` evaluates to `0` defines a
recursively enumerable predicate (`REPred`), uniformly in the code, witness arity and input.

Combined with the finite Diophantine normal form (`Dioph.exists_fin_mvPolynomial`), this shows
that every Diophantine subset of `Fin n → ℕ` is recursively enumerable (`Dioph.rePred`), which is
one direction of the theorem of Matiyasevich, Robinson, Davis and Putnam. The zero-witness case
reduces directly to a primitive-recursive equality test (`primrecPred_polyExpr_eval_nat_eq_zero`,
`primrecPred_polyExpr_eval_int_eq_zero`), and the analogous uniform witness search holds for
finite systems of polynomial equations with integer witnesses.

## Main results

* `TauCeti.primrecPred_polyExpr_eval_nat_eq_zero`,
  `TauCeti.primrecPred_polyExpr_eval_int_eq_zero`: zero-witness evaluation is primitive recursive.
* `TauCeti.rePred_exists_polyExpr_eval_nat_eq_zero`: uniform witness search over `ℕ`.
* `TauCeti.rePred_exists_mvPolynomial_nat_eq_zero`: existence of a natural root of an integer
  polynomial is recursively enumerable.
* `Dioph.rePred`: every Diophantine set `S : Set (Fin n → ℕ)` is recursively enumerable.
* `TauCeti.rePred_exists_forall_mem_polyExpr_eval_int_eq_zero`,
  `TauCeti.rePred_exists_mvPolynomial_int_eq_zero`: uniform finite-system witness search over `ℤ`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §8,
  Theorem 8.1 (the witness-search direction).
-/

public section

namespace TauCeti

/-- In the zero-witness case over `ℕ`, testing whether a coded polynomial vanishes at an input
tuple is primitive recursive. -/
theorem primrecPred_polyExpr_eval_nat_eq_zero (n : ℕ) :
    PrimrecPred fun p : PolyExpr (Fin n) × (Fin n → ℕ) => p.1.eval (Nat.cast ∘ p.2) = 0 :=
  Primrec.eq.comp ((PolyExpr.primrec_eval_fin_nat n).comp Primrec.snd Primrec.fst)
    (Primrec.const 0)

/-- In the zero-witness case over `ℤ`, testing whether a coded polynomial vanishes at an input
tuple is primitive recursive. -/
theorem primrecPred_polyExpr_eval_int_eq_zero (n : ℕ) :
    PrimrecPred fun p : PolyExpr (Fin n) × (Fin n → ℤ) => p.1.eval p.2 = 0 :=
  Primrec.eq.comp ((PolyExpr.primrec_eval_fin n).comp Primrec.snd Primrec.fst)
    (Primrec.const 0)

private theorem eval_sum_elim_natCast_list {n : ℕ} (e : PolyExpr (Fin n ⊕ ℕ))
    (x : Fin n → ℕ) (l : List ℕ) :
    e.eval (Sum.elim (fun i => (x i : ℤ)) fun j => (l.map (Nat.cast : ℕ → ℤ)).getD j 0) =
      e.eval ((Nat.cast : ℕ → ℤ) ∘ Sum.elim x fun j => l.getD j 0) := by
  congr 1
  ext (i | j)
  · rfl
  · simp only [Sum.elim_inr, Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[j]? <;> simp

/-- **Uniform witness search over `ℕ`.** Given a polynomial expression `e` in `n` free variables
and natural-number witness variables, a witness arity `m`, and an input tuple `x : Fin n → ℕ`, the
existence of `y : Fin m → ℕ` making `e` vanish is recursively enumerable uniformly in `(e, m, x)`.
For `m = 0` the witness block is empty and the condition reduces to evaluating `e` at `x`. -/
theorem rePred_exists_polyExpr_eval_nat_eq_zero (n : ℕ) :
    REPred fun p : (PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ) =>
      ∃ y : Fin p.1.2 → ℕ,
        p.1.1.eval (Nat.cast ∘ Sum.elim p.2 fun j => if h : j < p.1.2 then y ⟨j, h⟩ else 0) =
          0 := by
  have hcast : Primrec fun q : ((PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) × ℕ =>
      (fun i : Fin n => (q.1.2 i : ℤ), (enumTuple q.1.1.2 q.2).map (Nat.cast : ℕ → ℤ)) :=
    Primrec.pair
      (Primrec.fin_curry.2 (Primrec.int_natCast.comp
        (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
      (Primrec.list_map
        (primrec₂_enumTuple.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.int_natCast.comp Primrec.snd).to₂)
  have htest : PrimrecPred fun q : ((PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) × ℕ =>
      q.1.1.1.eval (Sum.elim (fun i => (q.1.2 i : ℤ))
        fun j => ((enumTuple q.1.1.2 q.2).map (Nat.cast : ℕ → ℤ)).getD j 0) = 0 :=
    Primrec.eq.comp
      ((PolyExpr.primrec_eval_sum_fin_list n).comp hcast
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 0)
  refine (ComputablePred.rePred_exists
    (p := fun (p : (PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) (k : ℕ) =>
      p.1.1.eval (Sum.elim (fun i => (p.2 i : ℤ))
        fun j => ((enumTuple p.1.2 k).map (Nat.cast : ℕ → ℤ)).getD j 0) = 0)
    htest.computablePred).of_eq fun p => ?_
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun j => (enumTuple p.1.2 k).getD j.val 0, ?_⟩
    rw [eval_sum_elim_natCast_list] at hk
    convert hk using 2
    ext (i | j)
    · rfl
    · by_cases hj : j < p.1.2
      · simp [hj]
      · simp [hj, List.getD_eq_getElem?_getD]
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := exists_enumTuple_ofFn y
    refine ⟨k, ?_⟩
    rw [hk, eval_sum_elim_natCast_list]
    convert hy using 2
    ext (i | j)
    · rfl
    · simp only [Sum.elim_inr, Function.comp_apply, List.getD_eq_getElem?_getD]
      by_cases hj : j < p.1.2 <;> simp [hj]

/-- For any integer polynomial `p` in `n` free variables and `m` witness variables, the set of
natural tuples `x` for which `p (x, y) = 0` has a natural solution `y` is recursively
enumerable. -/
theorem rePred_exists_mvPolynomial_nat_eq_zero {n m : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ, MvPolynomial.eval (Nat.cast ∘ Sum.elim x y) p = 0 := by
  obtain ⟨e, he⟩ := PolyExpr.exists_toMvPolynomial_eq p
  let e' : PolyExpr (Fin n ⊕ ℕ) := e.map (Sum.map id Fin.val)
  have hre : REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ,
        e'.eval (Nat.cast ∘ Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) = 0 :=
    (rePred_exists_polyExpr_eval_nat_eq_zero n).comp
      ((Computable.const (e', m)).pair Computable.id)
  refine hre.of_eq fun x => exists_congr fun y => ?_
  have harg : ((Nat.cast : ℕ → ℤ) ∘ Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) ∘
      Sum.map id Fin.val = (Nat.cast : ℕ → ℤ) ∘ Sum.elim x y := by
    ext (i | j)
    · rfl
    · simp [j.isLt]
  rw [← he, ← PolyExpr.eval_eq_mvPolynomial_eval, PolyExpr.eval_map, harg]

/-- **Uniform finite-system witness search over `ℤ`.** Given a finite list of polynomial
expressions in `n` free variables and integer witness variables, a witness arity `m`, and an input
tuple `x : Fin n → ℤ`, the existence of `y : Fin m → ℤ` solving all equations simultaneously is
recursively enumerable uniformly in `(es, m, x)`. -/
theorem rePred_exists_forall_mem_polyExpr_eval_int_eq_zero (n : ℕ) :
    REPred fun p : (List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ) =>
      ∃ y : Fin p.1.2 → ℤ,
        ∀ e ∈ p.1.1,
          e.eval (Sum.elim p.2 fun j => if h : j < p.1.2 then y ⟨j, h⟩ else 0) = 0 := by
  let env (q : ((List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × ℕ) :
      (Fin n → ℤ) × List ℤ :=
    (q.1.2, enumIntTuple q.1.1.2 q.2)
  have henv : Primrec env :=
    Primrec.pair
      (Primrec.snd.comp Primrec.fst)
      (primrec₂_enumIntTuple.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have heq : PrimrecRel fun (e : PolyExpr (Fin n ⊕ ℕ))
      (q : ((List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × ℕ) =>
      e.eval (Sum.elim (env q).1 fun j => (env q).2.getD j 0) = 0 :=
    Primrec.eq.comp
      ((PolyExpr.primrec_eval_sum_fin_list n).comp (henv.comp Primrec.snd) Primrec.fst)
      (Primrec.const 0)
  have htest : PrimrecPred fun q : ((List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × ℕ =>
      ∀ e ∈ q.1.1.1, e.eval (Sum.elim (env q).1 fun j => (env q).2.getD j 0) = 0 :=
    heq.forall_mem_list.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.id
  refine (ComputablePred.rePred_exists
    (p := fun (p : (List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) (k : ℕ) =>
      ∀ e ∈ p.1.1, e.eval (Sum.elim (env (p, k)).1 fun j => (env (p, k)).2.getD j 0) = 0)
    htest.computablePred).of_eq fun p => ?_
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun j => (enumIntTuple p.1.2 k).getD j.val 0, fun e he => ?_⟩
    convert hk e he using 2
    ext (i | j)
    · rfl
    · simp only [Sum.elim_inr]
      by_cases hj : j < p.1.2
      · simp [hj, env]
      · simp [hj, env, List.getD_eq_getElem?_getD]
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := exists_enumIntTuple_ofFn y
    refine ⟨k, fun e he => ?_⟩
    convert hy e he using 2
    ext (i | j)
    · rfl
    · simp only [Sum.elim_inr, env, hk, List.getD_eq_getElem?_getD]
      by_cases hj : j < p.1.2
      · simp [hj]
      · simp [hj]

/-- For any finite system of integer polynomials in `n` free variables and `m` witness variables,
the set of integer tuples `x` for which the system has an integer solution `y` is recursively
enumerable. -/
theorem rePred_exists_mvPolynomial_int_eq_zero {n m r : ℕ}
    (p : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j : Fin r, MvPolynomial.eval (Sum.elim x y) (p j) = 0 := by
  choose e he using fun j : Fin r => PolyExpr.exists_toMvPolynomial_eq (p j)
  let es : List (PolyExpr (Fin n ⊕ ℕ)) := List.ofFn fun j => (e j).map (Sum.map id Fin.val)
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ,
        ∀ f ∈ es, f.eval (Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) = 0 :=
    (rePred_exists_forall_mem_polyExpr_eval_int_eq_zero n).comp
      ((Computable.const (es, m)).pair Computable.id)
  refine hre.of_eq fun x => exists_congr fun y => ?_
  simp only [es, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun j => ?_
  have harg : (Sum.elim x fun k => if h : k < m then y ⟨k, h⟩ else 0) ∘
      Sum.map id Fin.val = Sum.elim x y := by
    ext (i | k)
    · rfl
    · simp [k.isLt]
  rw [← he j, ← PolyExpr.eval_eq_mvPolynomial_eval, PolyExpr.eval_map, harg]

end TauCeti

namespace Dioph

/-- **Every Diophantine set is recursively enumerable** (the witness-search direction of the
Matiyasevich–Robinson–Davis–Putnam theorem). -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (d : Dioph S) : REPred fun x => x ∈ S := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  exact (TauCeti.rePred_exists_mvPolynomial_nat_eq_zero p).of_eq fun x => (hp x).symm

end Dioph
