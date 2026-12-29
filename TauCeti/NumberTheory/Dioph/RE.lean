/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import TauCeti.NumberTheory.Dioph.Coding
public import TauCeti.NumberTheory.Dioph.NormalForm
import Mathlib.Data.List.GetD
import TauCeti.Computability.RE

/-!
# Diophantine sets are recursively enumerable

Given a finite syntactic code `e : PolyExpr (Fin n ⊕ ℕ)` for an integer polynomial in `n` free
variables and natural-number witness indices, searching over `List ℕ` via `REPred.exists`
(using Mathlib's native `Primcodable`/`Denumerable` encoding of lists, whose enumeration
`Denumerable.ofNat (List ℕ)` is primitive recursive by `Primrec.ofNat` and visits every tuple by
`Denumerable.ofNat_encode`) and halting when the list has length `m` and `e` evaluates to `0`
defines a recursively enumerable predicate (`REPred`), uniformly in the code, witness arity and
input. In both uniform searches, witness indices `j ≥ m` outside the supplied arity `m` are
silently assigned `0`; in particular, `m = 0` sets every witness variable to `0` without requiring
the expressions to be witness-free.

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
* `MvPolynomial.rePred_exists_eval_nat_eq_zero`: existence of a natural root of an integer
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
  · simpa using List.getD_map l 0 (Nat.cast : ℕ → ℤ)

private theorem getD_ofFn {A : Type*} {m : ℕ} (y : Fin m → A) (d : A) (j : ℕ) :
    (List.ofFn y).getD j d = if h : j < m then y ⟨j, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

private theorem exists_list_length_eq_iff {A : Type*} (m : ℕ) (d : A)
    (P : (ℕ → A) → Prop) :
    (∃ l : List A, l.length = m ∧ P (fun j => l.getD j d)) ↔
      ∃ y : Fin m → A, P (fun j => if h : j < m then y ⟨j, h⟩ else d) := by
  rw [List.exists_iff_exists_tuple]
  constructor
  · rintro ⟨k, y, hk, hP⟩
    rw [List.length_ofFn] at hk
    subst hk
    exact ⟨y, by simpa only [getD_ofFn] using hP⟩
  · rintro ⟨y, hP⟩
    exact ⟨m, y, List.length_ofFn, by simpa only [getD_ofFn] using hP⟩

private theorem rePred_exists_fin_zeroExtend {ι A : Type*} [Primcodable ι] [Primcodable A]
    [Zero A] {arity : ι → ℕ} (harity : Primrec arity)
    {P : ι → (ℕ → A) → Prop}
    (hP : PrimrecPred fun q : ι × List A => P q.1 fun j => q.2.getD j 0) :
    REPred fun a : ι =>
      ∃ y : Fin (arity a) → A, P a fun j => if h : j < arity a then y ⟨j, h⟩ else 0 := by
  have hlen : PrimrecPred fun q : ι × List A => q.2.length = arity q.1 :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (harity.comp Primrec.fst)
  exact (REPred.exists (β := List A) (hlen.and hP).computablePred.to_re).of_eq fun a =>
    exists_list_length_eq_iff (arity a) 0 (P a)

/-- **Uniform witness search over `ℕ`.** Given a polynomial expression `e` in `n` free variables
and natural-number witness variables, a witness arity `m`, and an input tuple `x : Fin n → ℕ`, the
existence of `y : Fin m → ℕ` making `e` vanish is recursively enumerable uniformly in `(e, m, x)`.
Witness indices `j ≥ m` outside the supplied arity are assigned `0`; in particular, for `m = 0`
every witness variable is evaluated at `0`, without requiring `e` to be witness-free. -/
theorem rePred_exists_polyExpr_eval_nat_eq_zero (n : ℕ) :
    REPred fun p : (PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ) =>
      ∃ y : Fin p.1.2 → ℕ,
        p.1.1.eval (Nat.cast ∘ Sum.elim p.2 fun j => if h : j < p.1.2 then y ⟨j, h⟩ else 0) =
          0 := by
  have hcast : Primrec fun q : ((PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) × List ℕ =>
      (fun i : Fin n => (q.1.2 i : ℤ), q.2.map (Nat.cast : ℕ → ℤ)) :=
    Primrec.pair
      (Primrec.fin_curry.2 (Primrec.int_ofNat.comp
        (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
      (Primrec.list_map Primrec.snd (Primrec.int_ofNat.comp Primrec.snd).to₂)
  have heval : PrimrecPred fun q : ((PolyExpr (Fin n ⊕ ℕ) × ℕ) × (Fin n → ℕ)) × List ℕ =>
      q.1.1.1.eval (Sum.elim (fun i => (q.1.2 i : ℤ))
        fun j => (q.2.map (Nat.cast : ℕ → ℤ)).getD j 0) = 0 :=
    Primrec.eq.comp
      ((PolyExpr.primrec_eval_sum_fin_list n).comp hcast
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 0)
  exact rePred_exists_fin_zeroExtend
    (P := fun p w => p.1.1.eval (Nat.cast ∘ Sum.elim p.2 w) = 0)
    (Primrec.snd.comp Primrec.fst)
    (heval.of_eq fun q => by rw [eval_sum_elim_natCast_list])

/-- For any integer polynomial `p` in `n` free variables and `m` witness variables, the set of
natural tuples `x` for which `p (x, y) = 0` has a natural solution `y` is recursively
enumerable. -/
theorem _root_.MvPolynomial.rePred_exists_eval_nat_eq_zero {n m : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ, MvPolynomial.eval (Nat.cast ∘ Sum.elim x y) p = 0 := by
  obtain ⟨e, he⟩ := p.exists_polyExpr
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
recursively enumerable uniformly in `(es, m, x)`. Witness indices `j ≥ m` outside the supplied
arity are assigned `0`; in particular, for `m = 0` every witness variable is evaluated at `0`,
without requiring the expressions to be witness-free. -/
theorem rePred_exists_forall_mem_polyExpr_eval_int_eq_zero (n : ℕ) :
    REPred fun p : (List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ) =>
      ∃ y : Fin p.1.2 → ℤ,
        ∀ e ∈ p.1.1,
          e.eval (Sum.elim p.2 fun j => if h : j < p.1.2 then y ⟨j, h⟩ else 0) = 0 := by
  have henv : Primrec fun q : ((List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × List ℤ =>
      (q.1.2, q.2) :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
  have heq : PrimrecRel fun (e : PolyExpr (Fin n ⊕ ℕ))
      (q : ((List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × List ℤ) =>
      e.eval (Sum.elim q.1.2 fun j => q.2.getD j 0) = 0 :=
    Primrec.eq.comp
      ((PolyExpr.primrec_eval_sum_fin_list n).comp (henv.comp Primrec.snd) Primrec.fst)
      (Primrec.const 0)
  have hall : PrimrecPred fun q : ((List (PolyExpr (Fin n ⊕ ℕ)) × ℕ) × (Fin n → ℤ)) × List ℤ =>
      ∀ e ∈ q.1.1.1, e.eval (Sum.elim q.1.2 fun j => q.2.getD j 0) = 0 :=
    heq.forall_mem_list.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.id
  exact rePred_exists_fin_zeroExtend
    (P := fun p w => ∀ e ∈ p.1.1, PolyExpr.eval (Sum.elim p.2 w) e = 0)
    (Primrec.snd.comp Primrec.fst) hall

/-- For any finite system of integer polynomials in `n` free variables and `m` witness variables,
the set of integer tuples `x` for which the system has an integer solution `y` is recursively
enumerable. -/
theorem rePred_exists_mvPolynomial_int_eq_zero {n m r : ℕ}
    (p : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j : Fin r, MvPolynomial.eval (Sum.elim x y) (p j) = 0 := by
  choose e he using fun j : Fin r => (p j).exists_polyExpr
  let es : List (PolyExpr (Fin n ⊕ ℕ)) := List.ofFn fun j => (e j).map (Sum.map id Fin.val)
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ,
        ∀ f ∈ es, f.eval (Sum.elim x fun j => if h : j < m then y ⟨j, h⟩ else 0) = 0 :=
    (rePred_exists_forall_mem_polyExpr_eval_int_eq_zero n).comp
      ((Computable.const (es, m)).pair Computable.id)
  refine hre.of_eq fun x => exists_congr fun y => ?_
  simp only [es, List.forall_mem_ofFn_iff]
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
  exact p.rePred_exists_eval_nat_eq_zero.of_eq fun x => (hp x).symm

end Dioph
