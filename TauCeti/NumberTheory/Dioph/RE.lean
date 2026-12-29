/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
public import TauCeti.NumberTheory.Dioph.PolyCode.Basic
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Witness enumeration and recursive enumerability of Diophantine sets

Combining the effective polynomial syntax `TauCeti.PolyCode` with a primitive-recursive
enumeration of finite witness tuples gives the witness-search direction of the theorem of
Matiyasevich, Robinson, Davis and Putnam:

* Every finite tuple of natural numbers (or integers) occurs in the primitive-recursive
  enumeration `TauCeti.decodeNatTuple` (respectively `TauCeti.decodeIntTuple`), built by
  iterating `Nat.unpair` (and mapping `Denumerable.ofNat ℤ`).
* For a zero-witness polynomial code (or finite system), vanishing is primitive recursive.
* Existential solvability is recursively enumerable (`REPred`), uniformly in a finite polynomial
  code (or finite list of codes) and witness arity, over both `ℕ` and `ℤ`.
* Consequently, every Diophantine set `S ⊆ ℕⁿ` satisfies `REPred (· ∈ S)` (`Dioph.rePred`), and
  every finite polynomial system over `ℤ` has a recursively enumerable solvability set
  (`TauCeti.rePred_exists_int_system`).

## Main definitions

* `TauCeti.decodeNatTuple`, `TauCeti.encodeNatTuple`: primitive-recursive decoding and coding of
  fixed-length natural tuples.
* `TauCeti.decodeIntTuple`: primitive-recursive decoding of fixed-length integer tuples.

## Main results

* `TauCeti.exists_decodeNatTuple_eq`, `TauCeti.exists_decodeIntTuple_eq`: every finite tuple
  appears in the witness enumeration.
* `TauCeti.primrec₂_decodeNatTuple`, `TauCeti.primrec₂_decodeIntTuple`: both enumerations are
  primitive recursive.
* `TauCeti.PolyCode.rePred_exists_nat_witness_uniform`,
  `TauCeti.PolyCode.rePred_exists_int_system_uniform`: uniform witness search over `ℕ` and finite
  systems over `ℤ`.
* `Dioph.rePred`: every Diophantine subset of `Fin n → ℕ` is recursively enumerable.
* `MvPolynomial.rePred_exists_nat_root`, `MvPolynomial.rePred_exists_int_root`,
  `TauCeti.rePred_exists_int_system`: polynomial-level and finite-system versions.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8,
  pp. 260–264.
-/

public section

namespace TauCeti

section TupleEnumeration

/-- Decode a natural number `k` as a list of `m` natural numbers by iterating `Nat.unpair`. -/
def decodeNatTuple : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, k => k.unpair.1 :: decodeNatTuple m k.unpair.2

/-- Encode a list of natural numbers as a single natural number by iterating `Nat.pair`. -/
def encodeNatTuple : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeNatTuple l)

@[simp]
theorem decodeNatTuple_zero (k : ℕ) : decodeNatTuple 0 k = [] := (rfl)

@[simp]
theorem decodeNatTuple_succ (m k : ℕ) :
    decodeNatTuple (m + 1) k = k.unpair.1 :: decodeNatTuple m k.unpair.2 := (rfl)

@[simp]
theorem encodeNatTuple_nil : encodeNatTuple [] = 0 := (rfl)

@[simp]
theorem encodeNatTuple_cons (a : ℕ) (l : List ℕ) :
    encodeNatTuple (a :: l) = Nat.pair a (encodeNatTuple l) := (rfl)

@[simp]
theorem length_decodeNatTuple : ∀ m k : ℕ, (decodeNatTuple m k).length = m
  | 0, _ => by simp
  | m + 1, k => by simp [length_decodeNatTuple m k.unpair.2]

@[simp]
theorem decodeNatTuple_encodeNatTuple :
    ∀ l : List ℕ, decodeNatTuple l.length (encodeNatTuple l) = l
  | [] => by simp
  | a :: l => by simp [decodeNatTuple_encodeNatTuple l]

/-- Every finite tuple of natural numbers occurs in `decodeNatTuple m`. -/
theorem exists_decodeNatTuple_eq {m : ℕ} (y : Fin m → ℕ) :
    ∃ k, decodeNatTuple m k = List.ofFn y :=
  ⟨encodeNatTuple (List.ofFn y), by
    simpa only [List.length_ofFn] using decodeNatTuple_encodeNatTuple (List.ofFn y)⟩

private def decodeNatTupleStep (s : ℕ × List ℕ) : ℕ × List ℕ :=
  (s.1.unpair.2, s.1.unpair.1 :: s.2)

private theorem iterate_decodeNatTupleStep :
    ∀ m k acc, (decodeNatTupleStep^[m] (k, acc)).2 = (decodeNatTuple m k).reverse ++ acc
  | 0, _, _ => by simp
  | m + 1, k, acc => by
    rw [Function.iterate_succ_apply, iterate_decodeNatTupleStep m]
    simp [decodeNatTupleStep, List.reverse_cons, List.append_assoc]

/-- `decodeNatTuple` is primitive recursive in both arity and code. -/
theorem primrec₂_decodeNatTuple : Primrec₂ decodeNatTuple := by
  have hstep : Primrec₂ fun (_ : ℕ × ℕ) (s : ℕ × List ℕ) => decodeNatTupleStep s :=
    ((Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).pair
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        Primrec.snd)).comp Primrec.snd |>.to₂
  have hiter : Primrec fun p : ℕ × ℕ => (decodeNatTupleStep^[p.1] (p.2, [])).2.reverse :=
    Primrec.list_reverse.comp <| Primrec.snd.comp <|
      Primrec.nat_iterate Primrec.fst (Primrec.pair Primrec.snd (Primrec.const [])) hstep
  exact hiter.to₂.of_eq fun m k => by
    simp [iterate_decodeNatTupleStep]

/-- Decode a natural number `k` as a list of `m` integers via `Denumerable.ofNat ℤ`. -/
def decodeIntTuple (m k : ℕ) : List ℤ :=
  (decodeNatTuple m k).map (Denumerable.ofNat ℤ)

@[simp]
theorem decodeIntTuple_zero (k : ℕ) : decodeIntTuple 0 k = [] := by
  simp [decodeIntTuple]

@[simp]
theorem length_decodeIntTuple (m k : ℕ) : (decodeIntTuple m k).length = m := by
  simp [decodeIntTuple]

/-- Every finite tuple of integers occurs in `decodeIntTuple m`. -/
theorem exists_decodeIntTuple_eq {m : ℕ} (y : Fin m → ℤ) :
    ∃ k, decodeIntTuple m k = List.ofFn y := by
  obtain ⟨k, hk⟩ := exists_decodeNatTuple_eq (fun i => Equiv.intEquivNat (y i))
  refine ⟨k, ?_⟩
  simp only [decodeIntTuple, hk, List.map_ofFn]
  congr 1
  funext i
  simp [Denumerable.ofNat, Encodable.decode, Equiv.symm_apply_apply]

/-- `decodeIntTuple` is primitive recursive in both arity and code. -/
theorem primrec₂_decodeIntTuple : Primrec₂ decodeIntTuple :=
  have hofNat : Primrec (Denumerable.ofNat ℤ) := Primrec.ofNat ℤ
  (Primrec.list_map primrec₂_decodeNatTuple (hofNat.comp Primrec.snd).to₂).to₂

end TupleEnumeration

private theorem primrec_list_ofFn {α : Type*} [Primcodable α] (n : ℕ) :
    Primrec (List.ofFn : (Fin n → α) → List α) :=
  (Primrec.vector_toList.comp Primrec.vector_ofFn').of_eq fun f => List.Vector.toList_ofFn f

private theorem rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred fun a => p (f a) :=
  Partrec.comp hp hf

namespace PolyCode

/-- For a polynomial code with no witness variables, vanishing on natural assignments is
primitive recursive. -/
theorem primrecPred_evalNat_zero_witness {n : ℕ} (c : PolyCode (Fin n ⊕ Fin 0)) :
    PrimrecPred fun x : Fin n → ℕ => c.evalNat (Sum.elim x Fin.elim0) = 0 := by
  have heval : Primrec fun x : Fin n → ℕ => c.evalNat (Sum.elim x Fin.elim0) :=
    (primrec_evalNatList.comp <|
      Primrec.pair (Primrec.const c.toNatCode)
        (Primrec.pair (primrec_list_ofFn n) (Primrec.const []))).of_eq fun x => by
      simpa [List.ofFn_zero] using evalNatList_toNatCode_ofFn c x Fin.elim0
  exact Primrec.eq.comp heval (Primrec.const (0 : ℤ))

/-- For a finite list of polynomial codes with no witness variables, simultaneous vanishing on
integer assignments is primitive recursive. -/
theorem primrecPred_eval_zero_witness_list {n : ℕ} (cs : List (PolyCode (Fin n ⊕ Fin 0))) :
    PrimrecPred fun x : Fin n → ℤ => ∀ c ∈ cs, c.eval (Sum.elim x Fin.elim0) = 0 := by
  have hrel : PrimrecRel fun (c : PolyCode (Fin n ⊕ Fin 0)) (x : Fin n → ℤ) =>
      c.eval (Sum.elim x Fin.elim0) = 0 :=
    Primrec.eq.comp
      (primrec_eval_sum_fin.comp <|
        Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const Fin.elim0)))
      (Primrec.const (0 : ℤ))
  exact hrel.forall_mem_list.comp (Primrec.const cs) Primrec.id

/-- Uniform witness search over `ℕ`: given a polynomial code, a witness arity `m`, and a list of
free inputs `x`, existence of a witness list of length `m` at which the code vanishes is
recursively enumerable. -/
theorem rePred_exists_nat_witness_uniform :
    REPred fun p : PolyCode (ℕ ⊕ ℕ) × ℕ × List ℕ =>
      ∃ y : List ℕ, y.length = p.2.1 ∧ p.1.evalNatList p.2.2 y = 0 := by
  let P (p : PolyCode (ℕ ⊕ ℕ) × ℕ × List ℕ) (k : ℕ) : Prop :=
    p.1.evalNatList p.2.2 (decodeNatTuple p.2.1 k) = 0
  have hpred : ComputablePred fun q : (PolyCode (ℕ ⊕ ℕ) × ℕ × List ℕ) × ℕ => P q.1 q.2 :=
    (Primrec.eq.comp
      (primrec_evalNatList.comp <|
        Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (primrec₂_decodeNatTuple.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
              Primrec.snd)))
      (Primrec.const (0 : ℤ))).computablePred
  refine (ComputablePred.rePred_exists (p := P) hpred).of_eq fun ⟨c, m, x⟩ => ?_
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨decodeNatTuple m k, length_decodeNatTuple m k, hk⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨encodeNatTuple y, by simpa only [P, decodeNatTuple_encodeNatTuple] using hy⟩

/-- Uniform witness search over `ℕ` with fixed free arity `n` and varying witness arity `m`. -/
theorem rePred_exists_nat_witness_fin_uniform (n : ℕ) :
    REPred fun p : PolyCode (ℕ ⊕ ℕ) × ℕ × (Fin n → ℕ) =>
      ∃ y : Fin p.2.1 → ℕ, p.1.evalNatList (List.ofFn p.2.2) (List.ofFn y) = 0 := by
  have hcomp : Computable fun p : PolyCode (ℕ ⊕ ℕ) × ℕ × (Fin n → ℕ) =>
      (p.1, p.2.1, List.ofFn p.2.2) :=
    (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        ((primrec_list_ofFn n).comp (Primrec.snd.comp Primrec.snd)))).to_comp
  refine (rePred_comp rePred_exists_nat_witness_uniform hcomp).of_eq fun ⟨c, m, x⟩ => ?_
  constructor
  · rintro ⟨l, hl, hzero⟩
    dsimp only at hl hzero
    let y : Fin m → ℕ := fun i => l[i.val]'(by omega)
    have heq : List.ofFn y = l := List.ext_getElem (by simp [hl]) fun i hi _ => by simp [y]
    exact ⟨y, by simpa only [heq] using hzero⟩
  · rintro ⟨y, hy⟩
    exact ⟨List.ofFn y, List.length_ofFn, hy⟩

/-- For any fixed polynomial code `c : PolyCode (Fin n ⊕ Fin m)`, existence of a natural witness
tuple `y : Fin m → ℕ` making `c` vanish is recursively enumerable. -/
theorem rePred_exists_evalNat_eq_zero {n m : ℕ} (c : PolyCode (Fin n ⊕ Fin m)) :
    REPred fun x : Fin n → ℕ => ∃ y : Fin m → ℕ, c.evalNat (Sum.elim x y) = 0 := by
  have hcomp : Computable fun x : Fin n → ℕ => (c.toNatCode, m, x) :=
    (Primrec.pair (Primrec.const c.toNatCode) (Primrec.pair (Primrec.const m) Primrec.id)).to_comp
  refine (rePred_comp (rePred_exists_nat_witness_fin_uniform n) hcomp).of_eq fun x => ?_
  exact exists_congr fun y => by
    simp only [evalNatList_toNatCode_ofFn]

/-- Uniform witness search for finite systems over `ℤ`: given a list of polynomial codes, a
witness arity `m`, and a list of free integers `x`, existence of an integer witness list of
length `m` solving every code in the list is recursively enumerable. -/
theorem rePred_exists_int_system_uniform :
    REPred fun p : List (PolyCode (ℕ ⊕ ℕ)) × ℕ × List ℤ =>
      ∃ y : List ℤ, y.length = p.2.1 ∧ ∀ c ∈ p.1, c.evalList p.2.2 y = 0 := by
  let P (p : List (PolyCode (ℕ ⊕ ℕ)) × ℕ × List ℤ) (k : ℕ) : Prop :=
    ∀ c ∈ p.1, c.evalList p.2.2 (decodeIntTuple p.2.1 k) = 0
  have heval : PrimrecRel fun (c : PolyCode (ℕ ⊕ ℕ))
      (q : (List (PolyCode (ℕ ⊕ ℕ)) × ℕ × List ℤ) × ℕ) =>
      c.evalList q.1.2.2 (decodeIntTuple q.1.2.1 q.2) = 0 :=
    Primrec.eq.comp
      (primrec_evalList.comp <|
        Primrec.pair Primrec.fst
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
            (primrec₂_decodeIntTuple.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
              (Primrec.snd.comp Primrec.snd))))
      (Primrec.const (0 : ℤ))
  have hpred : ComputablePred fun q : (List (PolyCode (ℕ ⊕ ℕ)) × ℕ × List ℤ) × ℕ => P q.1 q.2 :=
    (heval.forall_mem_list.comp (Primrec.fst.comp Primrec.fst) Primrec.id).computablePred
  refine (ComputablePred.rePred_exists (p := P) hpred).of_eq fun ⟨cs, m, x⟩ => ?_
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨decodeIntTuple m k, length_decodeIntTuple m k, hk⟩
  · rintro ⟨y, rfl, hy⟩
    obtain ⟨k, hk⟩ := exists_decodeIntTuple_eq (fun i : Fin y.length => y[i.val])
    have heq : List.ofFn (fun i : Fin y.length => y[i.val]) = y := List.ofFn_getElem
    rw [heq] at hk
    exact ⟨k, by simpa only [P, hk] using hy⟩

/-- Uniform witness search for finite systems over `ℤ` with fixed free arity `n` and varying
witness arity `m`. -/
theorem rePred_exists_int_system_fin_uniform (n : ℕ) :
    REPred fun p : List (PolyCode (ℕ ⊕ ℕ)) × ℕ × (Fin n → ℤ) =>
      ∃ y : Fin p.2.1 → ℤ, ∀ c ∈ p.1, c.evalList (List.ofFn p.2.2) (List.ofFn y) = 0 := by
  have hcomp : Computable fun p : List (PolyCode (ℕ ⊕ ℕ)) × ℕ × (Fin n → ℤ) =>
      (p.1, p.2.1, List.ofFn p.2.2) :=
    (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        ((primrec_list_ofFn n).comp (Primrec.snd.comp Primrec.snd)))).to_comp
  refine (rePred_comp rePred_exists_int_system_uniform hcomp).of_eq fun ⟨cs, m, x⟩ => ?_
  constructor
  · rintro ⟨l, hl, hzero⟩
    dsimp only at hl hzero
    let y : Fin m → ℤ := fun i => l[i.val]'(by omega)
    have heq : List.ofFn y = l := List.ext_getElem (by simp [hl]) fun i hi _ => by simp [y]
    exact ⟨y, by simpa only [heq] using hzero⟩
  · rintro ⟨y, hy⟩
    exact ⟨List.ofFn y, List.length_ofFn, hy⟩

/-- For any fixed finite list of polynomial codes `cs`, existence of an integer witness tuple
solving every code in `cs` is recursively enumerable. -/
theorem rePred_exists_eval_system_eq_zero {n m : ℕ} (cs : List (PolyCode (Fin n ⊕ Fin m))) :
    REPred fun x : Fin n → ℤ => ∃ y : Fin m → ℤ, ∀ c ∈ cs, c.eval (Sum.elim x y) = 0 := by
  have hcomp : Computable fun x : Fin n → ℤ => (cs.map toNatCode, m, x) :=
    (Primrec.pair (Primrec.const (cs.map toNatCode))
      (Primrec.pair (Primrec.const m) Primrec.id)).to_comp
  refine (rePred_comp (rePred_exists_int_system_fin_uniform n) hcomp).of_eq fun x => ?_
  refine exists_congr fun y => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    evalList_toNatCode_ofFn]

end PolyCode

/-- Every finite system of integer multivariate polynomials has a recursively enumerable integer
solvability predicate. -/
theorem rePred_exists_int_system {n m r : ℕ} (ps : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j, MvPolynomial.eval (Sum.elim x y) (ps j) = 0 := by
  choose cs hcs using fun j => PolyCode.exists_toMvPolynomial_eq (ps j)
  refine (PolyCode.rePred_exists_eval_system_eq_zero (List.ofFn cs)).of_eq fun x => ?_
  refine exists_congr fun y => ?_
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    PolyCode.eval_eq_mvPolynomial_eval, hcs]

end TauCeti

namespace MvPolynomial

/-- Existence of a finite natural witness tuple making an integer multivariate polynomial vanish
is recursively enumerable. -/
theorem rePred_exists_nat_root {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℕ => ∃ y : Fin m → ℕ, eval (Nat.cast ∘ Sum.elim x y) p = 0 := by
  obtain ⟨c, rfl⟩ := TauCeti.PolyCode.exists_toMvPolynomial_eq p
  refine (TauCeti.PolyCode.rePred_exists_evalNat_eq_zero c).of_eq fun x => ?_
  exact exists_congr fun y => by
    simp only [TauCeti.PolyCode.evalNat_eq_mvPolynomial_eval]

/-- Existence of a finite integer witness tuple making an integer multivariate polynomial vanish
is recursively enumerable. -/
theorem rePred_exists_int_root {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ => ∃ y : Fin m → ℤ, eval (Sum.elim x y) p = 0 := by
  refine (TauCeti.rePred_exists_int_system (r := 1) fun _ => p).of_eq fun x => ?_
  simp

end MvPolynomial

namespace Dioph

/-- **Diophantine sets are recursively enumerable** (the witness-search direction of the theorem
of Matiyasevich, Robinson, Davis and Putnam). -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (d : Dioph S) : REPred fun x => x ∈ S := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  exact (MvPolynomial.rePred_exists_nat_root p).of_eq fun x => (hp x).symm

end Dioph
