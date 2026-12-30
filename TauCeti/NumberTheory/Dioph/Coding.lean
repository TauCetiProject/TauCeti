/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import TauCeti.ModelTheory.Algebra.Ring.Encoding
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Effective coding of integer polynomials and witness search

Terms of `FirstOrder.Language.ring` (with the primitive-recursive encoding and evaluator from
`TauCeti.ModelTheory.Algebra.Ring.Encoding` and `TauCeti.ModelTheory.Encoding.Term`) provide an
explicit finite syntax for integer-coefficient multivariate polynomials, making the polynomial
itself an input to algorithms as needed to state undecidability on polynomial codes
(`TauCeti.not_computablePred_exists_realize_int_eq_zero`).

This file proves uniform recursive enumerability of existential solvability for finite systems of
ring terms over free (`Sum.inl i`) and witness (`Sum.inr j`) variables indexed by `ℕ`, together
with the single-equation corollary for any primitive-recursive map `f : α → ℤ` and its `ℤ` and `ℕ`
specializations:

* `TauCeti.rePred_exists_forall_realize_eq_zero`: existential solvability of a finite list of
  `Language.ring.Term (ℕ ⊕ ℕ)` equations with witnesses mapped through a primitive-recursive
  function `f : α → ℤ` is uniformly recursively enumerable in the list of terms and a list of
  free-variable values;
* `TauCeti.rePred_exists_realize_eq_zero`: existential solvability of a single
  `Language.ring.Term ℕ` over assignments `y : ℕ → α` mapped through a primitive-recursive
  function `f : α → ℤ` is recursively enumerable;
* `TauCeti.rePred_exists_realize_int_eq_zero`: existential solvability of a single
  `Language.ring.Term ℕ` over `y : ℕ → ℤ` is recursively enumerable;
* `TauCeti.rePred_exists_realize_nat_eq_zero`: existential solvability of a single
  `Language.ring.Term ℕ` over `y : ℕ → ℕ` is recursively enumerable.

Separate non-uniform counterparts for fixed polynomials—`Dioph.rePred` and
`TauCeti.rePred_exists_forall_eval_eq_zero`, the latter covering arbitrary (possibly infinite)
systems via Hilbert's basis theorem—are proved independently in `TauCeti.NumberTheory.Dioph.RE`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
-/

public section

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- Replacing a finite list of witnesses (padded with a default `d`) by a total function `ℕ → α`
does not change existential solvability of a finite list of ring terms, because the terms mention
only finitely many witness variables. -/
private theorem exists_list_getD_realize_iff {α : Type*}
    (ts : List (Language.ring.Term (ℕ ⊕ ℕ))) (f : α → ℤ) (d : α) (x : ℕ → ℤ) :
    letI := FirstOrder.Ring.compatibleRingOfRing ℤ
    (∃ l : List α, ∀ t ∈ ts, t.realize (Sum.elim x fun j => f (l.getD j d)) = 0) ↔
      ∃ y : ℕ → α, ∀ t ∈ ts, t.realize (Sum.elim x (f ∘ y)) = 0 := by
  let := FirstOrder.Ring.compatibleRingOfRing ℤ
  classical
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨fun j => l.getD j d, hl⟩
  · rintro ⟨y, hy⟩
    let S : Finset ℕ := ts.toFinset.biUnion fun t => (t.relabel Sum.swap).varFinsetLeft
    let N : ℕ := S.sup id + 1
    let l : List α := List.ofFn fun j : Fin N => y j
    refine ⟨l, fun t ht => ?_⟩
    rw [← hy t ht]
    have hswap (v : ℕ → ℤ) :
        t.realize (Sum.elim x v) = (t.relabel Sum.swap).realize (Sum.elim v x) := by
      rw [Term.realize_relabel]
      exact congrArg (fun g => t.realize g) (by ext (i | j) <;> rfl)
    rw [hswap, hswap]
    refine Term.realize_congr_varFinsetLeft (fun j hj => ?_) x
    have hjS : j ∈ S :=
      Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, hj⟩
    have hjlt : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hjS)
    simp only [Function.comp_apply, l, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      hjlt, ↓reduceDIte, Option.getD_some]

/-- Uniform recursive enumerability of existential solvability for a finite system of
`Language.ring.Term (ℕ ⊕ ℕ)` equations: free variables `inl i` are read from the input list `p.2`
with default `d`, and witness variables `inr j` range over all `y : ℕ → α`, mapped into `ℤ` by a
primitive-recursive function `f`. -/
theorem rePred_exists_forall_realize_eq_zero {α : Type*} [Primcodable α]
    {f : α → ℤ} (hf : Primrec f) (d : α) :
    letI := FirstOrder.Ring.compatibleRingOfRing ℤ
    REPred fun p : List (Language.ring.Term (ℕ ⊕ ℕ)) × List α =>
      ∃ y : ℕ → α, ∀ t ∈ p.1,
        t.realize (Sum.elim (fun i => f (p.2.getD i d)) (f ∘ y)) = 0 := by
  let := FirstOrder.Ring.compatibleRingOfRing ℤ
  have hv : Primrec₂ fun (xy : List α × List α) (v : ℕ ⊕ ℕ) =>
      Sum.elim (fun i => f (xy.1.getD i d)) (fun j => f (xy.2.getD j d)) v :=
    Primrec₂.sumElim
      (hf.comp ((Primrec.list_getD d).comp (Primrec.fst.comp .fst) .snd)).to₂
      (hf.comp ((Primrec.list_getD d).comp (Primrec.snd.comp .fst) .snd)).to₂
  have heval : Primrec₂ fun (xy : List α × List α) (t : Language.ring.Term (ℕ ⊕ ℕ)) =>
      t.realize (Sum.elim (fun i => f (xy.1.getD i d)) (fun j => f (xy.2.getD j d))) :=
    FirstOrder.Ring.primrec₂_realize Primrec.int_add Primrec.int_mul Primrec.int_neg hv
  have hrel : PrimrecRel fun (t : Language.ring.Term (ℕ ⊕ ℕ)) (xy : List α × List α) =>
      t.realize (Sum.elim (fun i => f (xy.1.getD i d)) (fun j => f (xy.2.getD j d))) = 0 :=
    Primrec.eq.comp (heval.comp .snd .fst) (.const (0 : ℤ))
  have hpred : PrimrecPred fun q : (List (Language.ring.Term (ℕ ⊕ ℕ)) × List α) × List α =>
      ∀ t ∈ q.1.1,
        t.realize (Sum.elim (fun i => f (q.1.2.getD i d)) (fun j => f (q.2.getD j d))) = 0 :=
    hrel.forall_mem_list.comp (Primrec.fst.comp .fst)
      (Primrec.pair (Primrec.snd.comp .fst) .snd)
  exact (REPred.exists hpred.computablePred.to_re).of_eq fun ⟨ts, x⟩ =>
    exists_list_getD_realize_iff ts f d (fun i => f (x.getD i d))

/-- Existential solvability of a single `Language.ring.Term ℕ` over assignments `y : ℕ → α`
mapped into `ℤ` by a primitive-recursive function `f` is recursively enumerable. -/
theorem rePred_exists_realize_eq_zero {α : Type*} [Primcodable α]
    {f : α → ℤ} (hf : Primrec f) (d : α) :
    letI := FirstOrder.Ring.compatibleRingOfRing ℤ
    REPred fun t : Language.ring.Term ℕ => ∃ y : ℕ → α, t.realize (f ∘ y) = 0 := by
  let := FirstOrder.Ring.compatibleRingOfRing ℤ
  have hre := (rePred_exists_forall_realize_eq_zero hf d).comp
    ((Computable.list_cons.comp
      (Term.primrec_relabel (g := Sum.inr) Primrec.sumInr).to_comp (.const [])).pair
      (.const ([] : List α)))
  refine REPred.of_eq hre fun t => ?_
  simp only [List.mem_singleton, forall_eq, Term.realize_relabel, Sum.elim_comp_inr]

/-- Existential solvability of a `Language.ring.Term ℕ` over integer assignments `y : ℕ → ℤ` is
recursively enumerable. -/
theorem rePred_exists_realize_int_eq_zero :
    letI := FirstOrder.Ring.compatibleRingOfRing ℤ
    REPred fun t : Language.ring.Term ℕ => ∃ y : ℕ → ℤ, t.realize y = 0 :=
  (rePred_exists_realize_eq_zero (α := ℤ) Primrec.id 0).of_eq fun _ => by
    simp only [Function.id_comp]

/-- Existential solvability of a `Language.ring.Term ℕ` over natural-number assignments
`y : ℕ → ℕ` is recursively enumerable. -/
theorem rePred_exists_realize_nat_eq_zero :
    letI := FirstOrder.Ring.compatibleRingOfRing ℤ
    REPred fun t : Language.ring.Term ℕ =>
      ∃ y : ℕ → ℕ, t.realize (fun j => (y j : ℤ)) = 0 :=
  (rePred_exists_realize_eq_zero (α := ℕ) Primrec.int_natCast 0).of_eq fun _ => by
    simp only [Function.comp_def]

end TauCeti
