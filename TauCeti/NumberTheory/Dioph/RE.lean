/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
public import TauCeti.NumberTheory.Dioph.Coding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Data.List.OfFn
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Diophantine sets are recursively enumerable

Using the explicit finite polynomial syntax `TauCeti.PolyCode` from
`TauCeti.NumberTheory.Dioph.Coding`, this file proves by uniform witness search that existential
natural solvability and finite integer-system solvability of coded polynomials are recursively
enumerable.

## Main results

* `TauCeti.PolyCode.rePred_exists_nat`: natural witness search over lists is RE, uniformly in the
  polynomial code and witness arity.
* `TauCeti.PolyCode.rePred_exists_fin_nat`: natural witness search over `Fin m → ℕ` is RE.
* `TauCeti.PolyCode.rePred_exists_fin_int_system`: integer witness search for a finite system of
  coded polynomials is RE.
* `TauCeti.rePred_exists_fin_mvPolynomial_int`: integer solvability of any finite system of
  multivariate integer polynomials with arbitrary witness index type is RE.
* `TauCeti.exists_primrec_polyCodeToCode`: the reverse MRDP translation is primitive recursive,
  uniformly across all free arities.
* `Dioph.rePred`: every Diophantine subset of `Fin n → ℕ` is recursively enumerable.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §8,
  Definition 8.1 and Theorem 8.1.
-/

public section

open MvPolynomial

namespace TauCeti.PolyCode

/-- Natural witness search for a coded polynomial with an explicit witness arity `m` is
recursively enumerable, uniformly in `(e, m)` and the free assignment list. -/
theorem rePred_exists_nat :
    REPred fun p : (PolyCode × ℕ) × List ℕ =>
      ∃ y : List ℕ, y.length = p.1.2 ∧ p.1.1.evalNat p.2 y = 0 := by
  have hpred : PrimrecPred fun q : ((PolyCode × ℕ) × List ℕ) × List ℕ =>
      q.2.length = q.1.1.2 ∧ q.1.1.1.evalNat q.1.2 q.2 = 0 :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).and
      (Primrec.eq.comp
        (primrec_evalNat.comp
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
        (Primrec.const (0 : ℤ)))
  exact REPred.exists hpred.computablePred.to_re

/-- Natural witness search for a coded polynomial in `n` free variables and `m` witness variables
is recursively enumerable, uniformly in `(e, m)` and the free tuple. -/
theorem rePred_exists_fin_nat (n : ℕ) :
    REPred fun p : (PolyCode × ℕ) × (Fin n → ℕ) =>
      ∃ y : Fin p.1.2 → ℕ,
        eval (Nat.cast ∘ Sum.elim p.2 y) (p.1.1.toMvPolynomial n p.1.2) = 0 := by
  have hofFn : Primrec (List.ofFn : (Fin n → ℕ) → List ℕ) :=
    Primrec.list_ofFn fun i => Primrec.fin_app.comp .id (Primrec.const i)
  have hre : REPred fun p : (PolyCode × ℕ) × (Fin n → ℕ) =>
      ∃ y : List ℕ, y.length = p.1.2 ∧ p.1.1.evalNat (List.ofFn p.2) y = 0 :=
    rePred_exists_nat.comp (Primrec.fst.pair (hofFn.comp Primrec.snd)).to_comp
  exact REPred.of_eq hre fun ⟨⟨e, m⟩, x⟩ =>
    List.exists_length_eq_iff_exists_ofFn.trans <|
      exists_congr fun y => iff_of_eq (congrArg (· = 0) (eval_toMvPolynomial_nat e x y).symm)

/-- Integer witness search for a finite system of coded polynomials in `n` free variables and `m`
witness variables is recursively enumerable, uniformly in `(es, m)` and the free tuple. -/
theorem rePred_exists_fin_int_system (n : ℕ) :
    REPred fun p : (List PolyCode × ℕ) × (Fin n → ℤ) =>
      ∃ y : Fin p.1.2 → ℤ,
        ∀ e ∈ p.1.1, eval (Sum.elim p.2 y) (e.toMvPolynomial n p.1.2) = 0 := by
  have hofFn : Primrec (List.ofFn : (Fin n → ℤ) → List ℤ) :=
    Primrec.list_ofFn fun i => Primrec.fin_app.comp .id (Primrec.const i)
  have heq0 : PrimrecRel fun (e : PolyCode) (env : List ℤ × List ℤ) =>
      e.evalInt env.1 env.2 = 0 :=
    Primrec.eq.comp (primrec_evalInt.comp (Primrec.fst.pair Primrec.snd)) (Primrec.const (0 : ℤ))
  have hpred : PrimrecPred fun q : ((List PolyCode × ℕ) × List ℤ) × List ℤ =>
      q.2.length = q.1.1.2 ∧ ∀ e ∈ q.1.1.1, e.evalInt q.1.2 q.2 = 0 :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).and
      ((PrimrecRel.forall_mem_list heq0).comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hre : REPred fun p : (List PolyCode × ℕ) × (Fin n → ℤ) =>
      ∃ y : List ℤ, y.length = p.1.2 ∧ ∀ e ∈ p.1.1, e.evalInt (List.ofFn p.2) y = 0 :=
    (REPred.exists hpred.computablePred.to_re).comp
      (Primrec.fst.pair (hofFn.comp Primrec.snd)).to_comp
  exact REPred.of_eq hre fun ⟨⟨es, m⟩, x⟩ =>
    List.exists_length_eq_iff_exists_ofFn.trans <|
      exists_congr fun y => forall₂_congr fun e _ =>
        iff_of_eq (congrArg (· = 0) (eval_toMvPolynomial e x y).symm)

end TauCeti.PolyCode

namespace TauCeti

/-- Integer solvability of any finite system of multivariate integer polynomials over an
arbitrary witness index type `β` is recursively enumerable. -/
theorem rePred_exists_fin_mvPolynomial_int {n : ℕ} {ι β : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n ⊕ β) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : β → ℤ, ∀ j, eval (Sum.elim x y) (p j) = 0 := by
  classical
  let := Fintype.ofFinite ι
  let F : MvPolynomial (Fin n ⊕ β) ℤ := ∑ j : ι, p j ^ 2
  obtain ⟨m, f, hf, q, hq⟩ := MvPolynomial.exists_fin_right_rename F
  obtain ⟨e, he⟩ := q.exists_polyCode
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ z : Fin m → ℤ,
        ∀ c ∈ ([e] : List PolyCode), eval (Sum.elim x z) (c.toMvPolynomial n m) = 0 :=
    (PolyCode.rePred_exists_fin_int_system n).comp
      ((Computable.const ([e], m)).pair Computable.id)
  refine REPred.of_eq hre fun x => ?_
  simp only [List.forall_mem_singleton, he]
  have hren := MvPolynomial.exists_eval_rename_sumMap_eq_zero_iff (W := ℤ) id x hf q
  simp only [Function.id_comp] at hren
  rw [← hren, ← hq]
  refine exists_congr fun y => ?_
  simp only [F, map_sum, map_pow, Finset.sum_sq_eq_zero_iff, Finset.mem_univ, forall_const]

/-- The reverse translation of the theorem of Matiyasevich, Robinson, Davis and Putnam is
primitive recursive in the polynomial code and witness arity, uniformly across all free
arities `n`. Here `Encodable.encode (List.ofFn x)` is the encoding of `Fin n → ℕ` induced by
`Primcodable.finArrow`. -/
theorem exists_primrec_polyCodeToCode :
    ∃ g : PolyCode × ℕ → Nat.Partrec.Code, Primrec g ∧
      ∀ (n : ℕ) (e : PolyCode) (m : ℕ) (x : Fin n → ℕ),
        ((g (e, m)).eval (Encodable.encode (List.ofFn x))).Dom ↔
          ∃ y : Fin m → ℕ,
            eval (Nat.cast ∘ Sum.elim x y) (e.toMvPolynomial n m) = 0 := by
  have hp : Partrec fun p : (PolyCode × ℕ) × List ℕ =>
      Part.assert (∃ y : List ℕ, y.length = p.1.2 ∧ p.1.1.evalNat p.2 y = 0)
        fun _ => Part.some 0 :=
    PolyCode.rePred_exists_nat.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
  refine ⟨fun em => Nat.Partrec.Code.curry c (Encodable.encode em),
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode,
    fun n e m x => ?_⟩
  rw [Nat.Partrec.Code.eval_curry, hc]
  dsimp only
  rw [← Encodable.encode_prod_val]
  simp only [Encodable.encode_prod_val, Encodable.encode_nat, Denumerable.decode_eq_ofNat,
    Denumerable.ofEquiv_ofNat, Equiv.symm_symm, Denumerable.sigma_ofNat_val, Nat.unpair_pair,
    Denumerable.ofNat_encode, Denumerable.ofNat_nat, Equiv.sigmaEquivProd_apply, Part.coe_some,
    Part.bind_some, Part.map_Dom, Part.assert, Part.some_dom, exists_true_iff_nonempty,
    nonempty_prop]
  exact (List.exists_length_eq_iff_exists_ofFn (m := m)
      (P := fun y => e.evalNat (List.ofFn x) y = 0)).trans <|
    exists_congr fun y =>
      iff_of_eq (congrArg (· = 0) (PolyCode.eval_toMvPolynomial_nat e x y).symm)

end TauCeti

namespace Dioph

/-- **Diophantine sets are recursively enumerable.** Every Diophantine subset of `Fin n → ℕ` is
semidecidable, by searching for a natural witness tuple of the finite normal form. -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (d : Dioph S) : REPred fun x => x ∈ S := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  obtain ⟨e, rfl⟩ := p.exists_polyCode
  have hre : REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ, eval (Nat.cast ∘ Sum.elim x y) (e.toMvPolynomial n m) = 0 :=
    (TauCeti.PolyCode.rePred_exists_fin_nat n).comp
      ((Computable.const (e, m)).pair Computable.id)
  exact REPred.of_eq hre fun x => (hp x).symm

end Dioph
