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
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.Beta
import TauCeti.NumberTheory.Dioph.BoundedForall
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Diophantine computation graphs and the MRDP theorem

This file completes the theorem of Matiyasevich, Robinson, Davis and Putnam (MRDP): a subset of
`Fin n → ℕ` is recursively enumerable (`REPred`) if and only if it is Diophantine (`Dioph`),
equivalently cut out by a single multivariate integer polynomial with finitely many natural
witnesses.

The proof shows by structural induction on `Nat.Partrec` that every partial recursive function
`f : ℕ →. ℕ` has a Diophantine graph (`Nat.Partrec.dioph_graph`). Primitive recursion is
encoded as a single sequence number via Gödel's β-function (`Dioph.beta_dioph` and
`Nat.exists_beta_eq`), with transition correctness enforced by bounded universal Diophantine
closure (`Dioph.vec_forall_lt_dioph`). Minimization explicitly requires defined nonzero values at
every earlier index, so divergence at an earlier index is never skipped.

Combining `Nat.Partrec.dioph_graph` with the Diophantineness of the standard encoding of finite
tuples (`Dioph.encode_fin_dioph`) gives `Partrec.diophPFun`, `Partrec.dioph_dom`, and
`REPred.dioph`. Together with `Dioph.rePred` from `TauCeti.NumberTheory.Dioph.Coding`, this
establishes `TauCeti.rePred_iff_dioph`, the normal-form characterization
`TauCeti.rePred_iff_exists_fin_mvPolynomial`, and the primitive-recursive forward translations
`TauCeti.exists_primrec_codeToPolyCode` and `TauCeti.exists_primrec_codeToPolyCode_graph`.

## Main results

* `Nat.Partrec.dioph_graph`, `Nat.Partrec.dioph_dom`: every partial recursive function on `ℕ`
  has a Diophantine graph and domain.
* `Dioph.encode_fin_dioph`: the standard encoding `Fin n → ℕ → ℕ` is Diophantine.
* `Partrec.diophPFun`, `Partrec.dioph_dom`, `REPred.dioph`: partial recursive functions and
  recursively enumerable predicates on `Fin n → ℕ` are Diophantine.
* `TauCeti.rePred_iff_dioph`: the MRDP theorem.
* `TauCeti.rePred_iff_exists_fin_mvPolynomial`: MRDP in finite integer-polynomial normal form.
* `TauCeti.exists_primrec_codeToPolyCode`, `TauCeti.exists_primrec_codeToPolyCode_graph`:
  primitive-recursive translations from `Nat.Partrec.Code` to `TauCeti.PolyCode`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §6 (Theorem
  6.1) and §8 (Definition 8.1 and Theorem 8.1).
-/

public section

open MvPolynomial

namespace Nat.Partrec

open Dioph Vector3

open scoped Vector3

/-- Characterizes a primitive-recursion step sequence by a single Gödel β-code. -/
private theorem mem_prec_iff_exists_beta (f g : ℕ →. ℕ) (a n z : ℕ) :
    z ∈ n.rec (motive := fun _ => Part ℕ) (f a)
        (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i))) ↔
      ∃ u : ℕ, Nat.beta u 0 ∈ f a ∧
        (∀ y < n, Nat.beta u (y + 1) ∈ g (Nat.pair a (Nat.pair y (Nat.beta u y)))) ∧
        Nat.beta u n = z := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro hz
      obtain ⟨u, hu⟩ := Nat.exists_beta_eq (fun _ : Fin 1 => z)
      have h0 : Nat.beta u 0 = z := hu 0
      exact ⟨u, h0.symm ▸ hz, by simp, h0⟩
    · rintro ⟨u, h0, -, rfl⟩
      exact h0
  | succ n ih =>
    simp only [Part.mem_bind_iff]
    constructor
    · rintro ⟨i, hi, hz⟩
      obtain ⟨u, h0, hstep, hui⟩ := (ih i).1 hi
      let s : Fin (n + 2) → ℕ := Fin.snoc (fun k : Fin (n + 1) => Nat.beta u k.val) z
      obtain ⟨u', hu'⟩ := Nat.exists_beta_eq s
      have heq (k : ℕ) (hk : k ≤ n) : Nat.beta u' k = Nat.beta u k := by
        have h1 : Nat.beta u' k = s ⟨k, by omega⟩ := hu' ⟨k, by omega⟩
        have h2 : s ⟨k, by omega⟩ = Nat.beta u k :=
          Fin.snoc_castSucc (α := fun _ => ℕ) z (fun j : Fin (n + 1) => Nat.beta u j.val)
            ⟨k, by omega⟩
        exact h1.trans h2
      have hlast : Nat.beta u' (n + 1) = z := by
        have h1 : Nat.beta u' (n + 1) = s (Fin.last (n + 1)) := hu' (Fin.last (n + 1))
        exact h1.trans (Fin.snoc_last _ _)
      refine ⟨u', (heq 0 (Nat.zero_le n)).symm ▸ h0, fun y hy => ?_, hlast⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hlt | rfl
      · rw [heq y hlt.le, heq (y + 1) hlt]
        exact hstep y hlt
      · rw [heq y le_rfl, hui, hlast]
        exact hz
    · rintro ⟨u, h0, hstep, rfl⟩
      refine ⟨Nat.beta u n, (ih _).2 ⟨u, h0, fun y hy => hstep y (by omega), rfl⟩, ?_⟩
      exact hstep n (Nat.lt_succ_self n)

/-- Inductive step for primitive recursion in `Nat.Partrec.dioph_graph`. -/
private theorem dioph_graph_prec {f g : ℕ →. ℕ}
    (df : Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)})
    (dg : Dioph {v : Vector3 ℕ 2 | v &1 ∈ g (v &0)}) :
    Dioph {v : Vector3 ℕ 2 | v &1 ∈ (Nat.unpaired fun a n =>
      n.rec (motive := fun _ => Part ℕ) (f a)
        (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i)))) (v &0)} := by
  let a : Vector3 ℕ 2 → ℕ := fun v => (v &0).unpair.1
  let n : Vector3 ℕ 2 → ℕ := fun v => (v &0).unpair.2
  -- Under `∃ u`, coordinates are `[u, p, z]`.
  have dbase : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) 0 ∈ f (v &1).unpair.1} :=
    dioph_comp df [fun v => (v &1).unpair.1, fun v => Nat.beta (v &0) 0]
      ⟨unpair_left_dioph (D&1), beta_dioph (D&0) (D.0)⟩
  -- Under `∀ y < n`, coordinates are `[y, u, p, z]`.
  have dstep : Dioph {v : Vector3 ℕ 4 |
      Nat.beta (v &1) (v &0 + 1) ∈
        g (Nat.pair (v &2).unpair.1 (Nat.pair (v &0) (Nat.beta (v &1) (v &0))))} :=
    dioph_comp dg
      [fun v => Nat.pair (v &2).unpair.1 (Nat.pair (v &0) (Nat.beta (v &1) (v &0))),
       fun v => Nat.beta (v &1) (v &0 + 1)]
      ⟨pair_dioph (unpair_left_dioph (D&2)) (pair_dioph (D&0) (beta_dioph (D&1) (D&0))),
       beta_dioph (D&1) (D&0 D+ D.1)⟩
  have dlast : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) (v &1).unpair.2 = v &2} :=
    beta_dioph (D&0) (unpair_right_dioph (D&1)) D= D&2
  have hall : Dioph {v : Vector3 ℕ 2 | ∃ u : ℕ,
      Nat.beta u 0 ∈ f (a v) ∧
      (∀ y < n v, Nat.beta u (y + 1) ∈ g (Nat.pair (a v) (Nat.pair y (Nat.beta u y)))) ∧
      Nat.beta u (n v) = v &1} :=
    (D∃) 2 (dbase D∧ vec_forall_lt_dioph (unpair_right_dioph (D&1)) dstep D∧ dlast)
  exact hall.ext fun v => by
    dsimp [a, n]
    exact (mem_prec_iff_exists_beta f g (v &0).unpair.1 (v &0).unpair.2 (v &1)).symm

/-- Inductive step for minimization in `Nat.Partrec.dioph_graph`. -/
private theorem dioph_graph_rfind {f : ℕ →. ℕ}
    (df : Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)}) :
    Dioph {v : Vector3 ℕ 2 | v &1 ∈ Nat.rfind fun n =>
      (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) n)} := by
  have dhit : Dioph {v : Vector3 ℕ 2 | 0 ∈ f (Nat.pair (v &0) (v &1))} :=
    dioph_comp df [fun v => Nat.pair (v &0) (v &1), fun _ => 0]
      ⟨pair_dioph (D&0) (D&1), D.0⟩
  -- Under `∀ m < z` and `∃ k`, coordinates are `[k, m, a, z]`.
  have dmiss : Dioph {v : Vector3 ℕ 3 | ∃ k, k ∈ f (Nat.pair (v &1) (v &0)) ∧ 0 < k} :=
    ((D∃) 3 (dioph_comp2 (S := fun x y => y ∈ f x) (pair_dioph (D&2) (D&1)) (D&0) df D∧
      D.0 D< D&0)).ext fun v => Iff.rfl
  refine (dhit D∧ vec_forall_lt_dioph (D&1) dmiss).ext fun v => ?_
  change 0 ∈ f (Nat.pair (v &0) (v &1)) ∧
      (∀ m < v &1, ∃ k, k ∈ f (Nat.pair (v &0) m) ∧ 0 < k) ↔
    v &1 ∈ Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) n)
  refine (Nat.mem_rfind.trans ?_).symm
  refine and_congr ?_ (forall₂_congr fun m _ => ?_)
  · simp [Part.mem_map_iff]
  · simp [Part.mem_map_iff, Nat.pos_iff_ne_zero]

/-- **Every partial recursive function has a Diophantine graph.** -/
theorem dioph_graph {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)} := by
  induction hf with
  | zero =>
    exact (D&1 D= D.0).ext fun v => by
      simp only [Function.const_apply, Set.mem_ofPred_eq, Pure.pure, PFun.pure, Part.mem_some_iff]
      exact Iff.rfl
  | succ =>
    exact (D&1 D= D&0 D+ D.1).ext fun v => by
      simp only [Function.const_apply, Set.mem_ofPred_eq, PFun.coe_val, succ_eq_add_one,
        Part.mem_some_iff]
      exact Iff.rfl
  | left =>
    exact (unpair_left_dioph (D&0) D= D&1).ext fun v => by
      simp only [Set.mem_ofPred_eq, PFun.coe_val, Part.mem_some_iff]
      exact eq_comm
  | right =>
    exact (unpair_right_dioph (D&0) D= D&1).ext fun v => by
      simp only [Set.mem_ofPred_eq, PFun.coe_val, Part.mem_some_iff]
      exact eq_comm
  | @pair f g _ _ df dg =>
    have h : Dioph {v : Vector3 ℕ 2 |
        ∃ x y, x ∈ f (v &0) ∧ y ∈ g (v &0) ∧ Nat.pair x y = v &1} :=
      ((D∃) 2 <| (D∃) 3 <|
        dioph_comp2 (S := fun x y => y ∈ f x) (D&2) (D&1) df D∧
        dioph_comp2 (S := fun x y => y ∈ g x) (D&2) (D&0) dg D∧
        pair_dioph (D&1) (D&0) D= D&3).ext fun v => Iff.rfl
    exact h.ext fun v => by
      simp [Seq.seq, Part.mem_bind_iff, Part.mem_map_iff]
  | @comp f g _ _ df dg =>
    have h : Dioph {v : Vector3 ℕ 2 | ∃ y, y ∈ g (v &0) ∧ v &1 ∈ f y} :=
      ((D∃) 2 <|
        dioph_comp2 (S := fun x y => y ∈ g x) (D&1) (D&0) dg D∧
        dioph_comp2 (S := fun x y => y ∈ f x) (D&0) (D&2) df).ext fun v => Iff.rfl
    exact h.ext fun v => by
      change (∃ y, y ∈ g (v &0) ∧ v &1 ∈ f y) ↔ v &1 ∈ (g (v &0)).bind f
      exact Part.mem_bind_iff.symm
  | prec _ _ df dg =>
    exact dioph_graph_prec df dg
  | rfind _ df =>
    exact dioph_graph_rfind df

/-- Every partial recursive function on `ℕ` has a Diophantine domain. -/
theorem dioph_dom {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Vector3 ℕ 1 | (f (v &0)).Dom} :=
  ((D∃) 1 (hf.dioph_graph.reindex_dioph (Fin2 2) [&1, &0])).ext fun v => by
    change (∃ x, x ∈ f (v &0)) ↔ (f (v &0)).Dom
    exact (Part.dom_iff_mem).symm

end Nat.Partrec

namespace Dioph

open Vector3

open scoped Vector3

/-- The encoding `fun x : Fin n → ℕ => Encodable.encode (List.ofFn x)` (matching
`Primcodable.finArrow`) is a Diophantine function. -/
theorem encode_fin_dioph (n : ℕ) :
    DiophFn fun x : Fin n → ℕ => Encodable.encode (List.ofFn x) := by
  induction n with
  | zero =>
    exact (const_dioph 0).ext fun v => by
      change 0 = v none ↔ Encodable.encode (List.ofFn (v ∘ some : Fin 0 → ℕ)) = v none
      rw [List.ofFn_zero]
      rfl
  | succ n ih =>
    have hhead : DiophFn fun x : Fin (n + 1) → ℕ => x 0 := proj_dioph 0
    have htail : DiophFn fun x : Fin (n + 1) → ℕ =>
        Encodable.encode (List.ofFn (x ∘ Fin.succ)) :=
      reindex_diophFn Fin.succ ih
    have hrec : DiophFn fun x : Fin (n + 1) → ℕ =>
        Nat.pair (x 0) (Encodable.encode (List.ofFn (x ∘ Fin.succ))) + 1 :=
      pair_dioph hhead htail D+ D.1
    exact hrec.ext fun v => by
      change Nat.pair (v (some 0)) (Encodable.encode (List.ofFn (v ∘ some ∘ Fin.succ))) + 1 =
          v none ↔
        Encodable.encode (List.ofFn (v ∘ some : Fin (n + 1) → ℕ)) = v none
      rw [List.ofFn_succ, Encodable.encode_list_cons]
      exact Iff.rfl

end Dioph

namespace Partrec

open Dioph Vector3

open scoped Vector3

/-- Every partial recursive function on finite tuples of natural numbers has a Diophantine graph. -/
theorem diophPFun {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (hf : Partrec f) : DiophPFun f := by
  let enc (x : Fin n → ℕ) : ℕ := Encodable.encode (List.ofFn x)
  have hd : Dioph {v : Option (Fin n) → ℕ |
      v Option.none ∈ (fun k => Part.bind (Part.ofOption
        (@Encodable.decode (Fin n → ℕ) Primcodable.finArrow.toEncodable k)) f)
        (enc (v ∘ some))} :=
    dioph_comp (α := Option (Fin n)) (n := 2) hf.dioph_graph
      [fun v => enc (v ∘ some), fun v => v Option.none]
      ⟨reindex_diophFn some (Dioph.encode_fin_dioph n), proj_dioph Option.none⟩
  refine hd.ext fun v => ?_
  have henc : enc (v ∘ some) =
      @Encodable.encode (Fin n → ℕ) Primcodable.finArrow.toEncodable (v ∘ some) :=
    congrArg Encodable.encode (List.Vector.toList_ofFn (v ∘ some)).symm
  simp only [henc, @Encodable.encodek (Fin n → ℕ) Primcodable.finArrow.toEncodable (v ∘ some),
    PFun.graph, Set.mem_ofPred_eq, Part.coe_some]
  exact (Part.mem_bind_iff (g := fun a => (f a : Part ℕ))).trans (by simp)

/-- Every partial recursive function on finite tuples of natural numbers has a Diophantine
domain. -/
theorem dioph_dom {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (hf : Partrec f) : Dioph f.Dom :=
  Dioph.dom_dioph hf.diophPFun

end Partrec

namespace REPred

/-- Every recursively enumerable subset of `Fin n → ℕ` is Diophantine. -/
theorem dioph {n : ℕ} {S : Set (Fin n → ℕ)} (h : REPred fun x => x ∈ S) : Dioph S := by
  have hf : Partrec fun x : Fin n → ℕ => Part.assert (x ∈ S) fun _ => Part.some 0 :=
    h.map (Computable.const 0).to₂
  exact hf.dioph_dom.ext fun x => by simp [Part.dom_iff_mem]

end REPred

namespace TauCeti

/-- **Theorem of Matiyasevich, Robinson, Davis and Putnam (MRDP).** A subset of `Fin n → ℕ` is
recursively enumerable if and only if it is Diophantine. -/
theorem rePred_iff_dioph {n : ℕ} {S : Set (Fin n → ℕ)} :
    REPred (fun x => x ∈ S) ↔ Dioph S :=
  ⟨REPred.dioph, Dioph.rePred⟩

/-- **MRDP in finite integer-polynomial normal form.** A subset of `Fin n → ℕ` is recursively
enumerable if and only if it is cut out by a single multivariate integer polynomial with finitely
many natural witnesses. -/
theorem rePred_iff_exists_fin_mvPolynomial {n : ℕ} {S : Set (Fin n → ℕ)} :
    REPred (fun x => x ∈ S) ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ),
        ∀ x, x ∈ S ↔ ∃ y : Fin m → ℕ, eval (Nat.cast ∘ Sum.elim x y) p = 0 :=
  rePred_iff_dioph.trans dioph_iff_exists_fin_mvPolynomial

/-- **Uniform forward MRDP translation.** There are a fixed witness arity `m` and a
primitive-recursive map sending each `Nat.Partrec.Code` to a `PolyCode` representing its domain
on `Fin n → ℕ`. Here `Encodable.encode (List.ofFn x)` is the encoding of `Fin n → ℕ` induced by
`Primcodable.finArrow`. -/
theorem exists_primrec_codeToPolyCode (n : ℕ) :
    ∃ (m : ℕ) (f : Nat.Partrec.Code → PolyCode), Primrec f ∧
      ∀ (c : Nat.Partrec.Code) (x : Fin n → ℕ),
        (c.eval (Encodable.encode (List.ofFn x))).Dom ↔
          ∃ y : Fin m → ℕ,
            eval (Nat.cast ∘ Sum.elim x y) ((f c).toMvPolynomial n m) = 0 := by
  let U : Set (Fin (n + 1) → ℕ) :=
    {v | ((Denumerable.ofNat Nat.Partrec.Code (v 0)).eval
      (Encodable.encode (List.ofFn (v ∘ Fin.succ)))).Dom}
  have hcode : Computable fun v : Fin (n + 1) → ℕ =>
      Denumerable.ofNat Nat.Partrec.Code (v 0) :=
    ((Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.fin_app.comp .id (Primrec.const 0))).to_comp
  have harg : Computable fun v : Fin (n + 1) → ℕ =>
      Encodable.encode (List.ofFn (v ∘ Fin.succ)) :=
    (Primrec.encode.comp (Primrec.list_ofFn fun i =>
      Primrec.fin_app.comp .id (Primrec.const i.succ))).to_comp
  have hU : REPred fun v => v ∈ U :=
    (Nat.Partrec.Code.eval_part.comp hcode harg).dom_re
  obtain ⟨m, p, hp⟩ := (REPred.dioph hU).exists_fin_mvPolynomial
  obtain ⟨e, rfl⟩ := PolyCode.exists_toMvPolynomial_eq p
  refine ⟨m, fun c => e.substFree0 (Encodable.encode c : ℤ),
    PolyCode.primrec_substFree0.comp (Primrec.int_natCast.comp Primrec.encode) (Primrec.const e),
    fun c x => ?_⟩
  have hmem : Fin.cons (Encodable.encode c) x ∈ U ↔
      (c.eval (Encodable.encode (List.ofFn x))).Dom := by
    simp [U]
  rw [← hmem, hp]
  refine exists_congr fun y => ?_
  have hcons : ((Nat.cast : ℕ → ℤ) ∘ Sum.elim (Fin.cons (Encodable.encode c) x) y) =
      Sum.elim (Fin.cons (Encodable.encode c : ℤ) ((Nat.cast : ℕ → ℤ) ∘ x))
        ((Nat.cast : ℕ → ℤ) ∘ y) := by
    ext (i | j)
    · refine Fin.cases ?_ ?_ i <;> simp
    · rfl
  have hxy : ((Nat.cast : ℕ → ℤ) ∘ Sum.elim x y) =
      Sum.elim ((Nat.cast : ℕ → ℤ) ∘ x) ((Nat.cast : ℕ → ℤ) ∘ y) := by
    ext (_ | _) <;> rfl
  rw [hcons, hxy, ← PolyCode.eval_toMvPolynomial_substFree0]

/-- **Uniform forward MRDP translation for graphs.** There are a fixed witness arity `m` and a
primitive-recursive map sending each `Nat.Partrec.Code` to a `PolyCode` representing the graph
of `c.eval : ℕ →. ℕ`. -/
theorem exists_primrec_codeToPolyCode_graph :
    ∃ (m : ℕ) (f : Nat.Partrec.Code → PolyCode), Primrec f ∧
      ∀ (c : Nat.Partrec.Code) (x y : ℕ),
        y ∈ c.eval x ↔
          ∃ w : Fin m → ℕ,
            eval (Nat.cast ∘ Sum.elim ![x, y] w) ((f c).toMvPolynomial 2 m) = 0 := by
  let U : Set (Fin 3 → ℕ) :=
    {v | v 2 ∈ (Denumerable.ofNat Nat.Partrec.Code (v 0)).eval (v 1)}
  have hcode : Computable fun v : Fin 3 → ℕ => Denumerable.ofNat Nat.Partrec.Code (v 0) :=
    ((Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.fin_app.comp .id (Primrec.const 0))).to_comp
  have hx : Computable fun v : Fin 3 → ℕ => v 1 :=
    (Primrec.fin_app.comp .id (Primrec.const 1)).to_comp
  have hy : Computable fun v : Fin 3 → ℕ => v 2 :=
    (Primrec.fin_app.comp .id (Primrec.const 2)).to_comp
  have hU : REPred fun v => v ∈ U := by
    let evalPFun : Nat.Partrec.Code × ℕ →. ℕ := fun p => p.1.eval p.2
    have h : REPred fun v : Fin 3 → ℕ =>
        ((Denumerable.ofNat Nat.Partrec.Code (v 0), v 1), v 2) ∈ evalPFun.graph :=
      (Partrec.rePred_mem_graph (f := evalPFun) Nat.Partrec.Code.eval_part).comp
        ((hcode.pair hx).pair hy)
    exact REPred.of_eq h fun v => by simp [U, evalPFun, PFun.graph]
  obtain ⟨m, p, hp⟩ := (REPred.dioph hU).exists_fin_mvPolynomial
  obtain ⟨e, rfl⟩ := PolyCode.exists_toMvPolynomial_eq p
  refine ⟨m, fun c => e.substFree0 (Encodable.encode c : ℤ),
    PolyCode.primrec_substFree0.comp (Primrec.int_natCast.comp Primrec.encode) (Primrec.const e),
    fun c x y => ?_⟩
  have hmem : Fin.cons (Encodable.encode c) ![x, y] ∈ U ↔ y ∈ c.eval x := by
    simp [U]
  rw [← hmem, hp]
  refine exists_congr fun w => ?_
  have hcons : ((Nat.cast : ℕ → ℤ) ∘ Sum.elim (Fin.cons (Encodable.encode c) ![x, y]) w) =
      Sum.elim (Fin.cons (Encodable.encode c : ℤ) ((Nat.cast : ℕ → ℤ) ∘ ![x, y]))
        ((Nat.cast : ℕ → ℤ) ∘ w) := by
    ext (i | j)
    · refine Fin.cases ?_ ?_ i <;> simp
    · rfl
  have hxy : ((Nat.cast : ℕ → ℤ) ∘ Sum.elim ![x, y] w) =
      Sum.elim ((Nat.cast : ℕ → ℤ) ∘ ![x, y]) ((Nat.cast : ℕ → ℤ) ∘ w) := by
    ext (_ | _) <;> rfl
  rw [hcons, hxy, ← PolyCode.eval_toMvPolynomial_substFree0]

end TauCeti
