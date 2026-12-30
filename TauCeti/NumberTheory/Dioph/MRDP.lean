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
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.Beta
import TauCeti.NumberTheory.Dioph.BoundedForall
import TauCeti.NumberTheory.Dioph.NormalForm
import TauCeti.NumberTheory.Dioph.RE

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
tuples (`Dioph.encode_fin_dioph` from `TauCeti.NumberTheory.Dioph.Beta`) gives
`Partrec.diophPFun`, `Partrec.dioph_dom`, and `REPred.dioph`. Together with `Dioph.rePred` from
`TauCeti.NumberTheory.Dioph.RE`, this establishes `TauCeti.rePred_iff_dioph`, the normal-form
characterization `TauCeti.rePred_iff_exists_fin_mvPolynomial`, the uniform section
parametrization `REPred.exists_primrec_polyCode_cons`, and the primitive-recursive forward
translations `TauCeti.exists_primrec_codeToPolyCode` and
`TauCeti.exists_primrec_codeToPolyCode_graph`.

## Main results

* `Dioph.graph_prec_dioph`, `Dioph.graph_rfind_dioph`: closure of Diophantine graphs of partial
  functions `ℕ →. ℕ` under primitive recursion and minimization.
* `Nat.Partrec.dioph_graph`, `Nat.Partrec.dioph_dom`: every partial recursive function on `ℕ`
  has a Diophantine graph and domain.
* `Partrec.diophPFun`, `Partrec.dioph_dom`, `REPred.dioph`: partial recursive functions and
  recursively enumerable predicates on `Fin n → ℕ` are Diophantine.
* `REPred.exists_primrec_polyCode_cons`: uniform primitive-recursive polynomial coding of
  sections of an RE subset of `Fin (n + 1) → ℕ`.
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

namespace Dioph

open Vector3

open scoped Vector3

/-- Primitive recursion preserves Diophantineness of graphs of partial functions `ℕ →. ℕ`:
if `f` and `g` have Diophantine graphs, then so does their primitive-recursive combination
via `Nat.unpaired` and `Nat.rec`. -/
theorem graph_prec_dioph {f g : ℕ →. ℕ}
    (df : Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)})
    (dg : Dioph {v : Vector3 ℕ 2 | v &1 ∈ g (v &0)}) :
    Dioph {v : Vector3 ℕ 2 | v &1 ∈ (Nat.unpaired fun a n =>
      n.rec (motive := fun _ => Part ℕ) (f a)
        (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i)))) (v &0)} := by
  let a : Vector3 ℕ 2 → ℕ := fun v => (v &0).unpair.1
  let n : Vector3 ℕ 2 → ℕ := fun v => (v &0).unpair.2
  -- Under `∃ u`, coordinates are `[u, p, z]`.
  have dbase : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) 0 ∈ f (v &1).unpair.1} :=
    dioph_comp2 (S := fun x y => y ∈ f x) (unpair_left_dioph (D&1)) (beta_dioph (D&0) (D.0)) df
  -- Under `∀ y < n`, coordinates are `[y, u, p, z]`.
  have dstep : Dioph {v : Vector3 ℕ 4 |
      Nat.beta (v &1) (v &0 + 1) ∈
        g (Nat.pair (v &2).unpair.1 (Nat.pair (v &0) (Nat.beta (v &1) (v &0))))} :=
    dioph_comp2 (S := fun x y => y ∈ g x)
      (pair_dioph (unpair_left_dioph (D&2)) (pair_dioph (D&0) (beta_dioph (D&1) (D&0))))
      (beta_dioph (D&1) (D&0 D+ D.1)) dg
  have dlast : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) (v &1).unpair.2 = v &2} :=
    beta_dioph (D&0) (unpair_right_dioph (D&1)) D= D&2
  have hall : Dioph {v : Vector3 ℕ 2 | ∃ u : ℕ,
      Nat.beta u 0 ∈ f (a v) ∧
      (∀ y < n v, Nat.beta u (y + 1) ∈ g (Nat.pair (a v) (Nat.pair y (Nat.beta u y)))) ∧
      Nat.beta u (n v) = v &1} :=
    (D∃) 2 (dbase D∧ vec_forall_lt_dioph (unpair_right_dioph (D&1)) dstep D∧ dlast)
  exact hall.ext fun v => by
    dsimp [a, n]
    exact (Nat.mem_prec_iff_exists_beta f g (v &0).unpair.1 (v &0).unpair.2 (v &1)).symm

/-- Unbounded minimization (`Nat.rfind`) preserves Diophantineness of graphs of partial
functions `ℕ →. ℕ`: if `f` has a Diophantine graph, then so does
`fun a => Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)`. -/
theorem graph_rfind_dioph {f : ℕ →. ℕ}
    (df : Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)}) :
    Dioph {v : Vector3 ℕ 2 | v &1 ∈ Nat.rfind fun n =>
      (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) n)} := by
  have dhit : Dioph {v : Vector3 ℕ 2 | 0 ∈ f (Nat.pair (v &0) (v &1))} :=
    dioph_comp2 (S := fun x y => y ∈ f x) (pair_dioph (D&0) (D&1)) (D.0) df
  -- Under `∀ m < z` and `∃ k`, coordinates are `[k, m, a, z]`.
  have dmiss : Dioph {v : Vector3 ℕ 3 | ∃ k, k ∈ f (Nat.pair (v &1) (v &0)) ∧ 0 < k} :=
    ((D∃) 3 (dioph_comp2 (S := fun x y => y ∈ f x) (pair_dioph (D&2) (D&1)) (D&0) df D∧
      D.0 D< D&0)).ext fun v => Iff.rfl
  refine (dhit D∧ vec_forall_lt_dioph (D&1) dmiss).ext fun v => ?_
  -- `Dioph` conjunction and `vec_forall_lt_dioph` unfold to intersection and bounded ∀.
  change 0 ∈ f (Nat.pair (v &0) (v &1)) ∧
      (∀ m < v &1, ∃ k, k ∈ f (Nat.pair (v &0) m) ∧ 0 < k) ↔
    v &1 ∈ Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) n)
  refine (Nat.mem_rfind.trans ?_).symm
  refine and_congr ?_ (forall₂_congr fun m _ => ?_)
  · simp [Part.mem_map_iff]
  · simp [Part.mem_map_iff, Nat.pos_iff_ne_zero]

end Dioph

namespace Nat.Partrec

open Dioph Vector3

open scoped Vector3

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
      -- Set membership and `Bind.bind` on `Part` unfold to `Part.mem_bind_iff`.
      change (∃ y, y ∈ g (v &0) ∧ v &1 ∈ f y) ↔ v &1 ∈ (g (v &0)).bind f
      exact Part.mem_bind_iff.symm
  | prec _ _ df dg =>
    exact Dioph.graph_prec_dioph df dg
  | rfind _ df =>
    exact Dioph.graph_rfind_dioph df

/-- Every partial recursive function on `ℕ` has a Diophantine domain. -/
theorem dioph_dom {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Vector3 ℕ 1 | (f (v &0)).Dom} :=
  ((D∃) 1 (hf.dioph_graph.reindex_dioph (Fin2 2) [&1, &0])).ext fun v => by
    -- Reindexing `[&1, &0]` swaps the existential witness into the output coordinate.
    change (∃ x, x ∈ f (v &0)) ↔ (f (v &0)).Dom
    exact Part.dom_iff_mem.symm

end Nat.Partrec

namespace Partrec

open Dioph Vector3

open scoped Vector3

/-- Every partial recursive function on finite tuples of natural numbers has a Diophantine graph. -/
theorem diophPFun {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (hf : Partrec f) : DiophPFun f := by
  have hf' : Nat.Partrec fun k =>
      Part.bind (Part.ofOption
        (@Encodable.decode (Fin n → ℕ) Primcodable.finArrow.toEncodable k)) (fun a => f a) :=
    Partrec.nat_iff.1 (Computable.decode.ofOption.bind (hf.comp Computable.snd).to₂)
  let enc (x : Fin n → ℕ) : ℕ := Encodable.encode (List.ofFn x)
  have hd : Dioph {v : Option (Fin n) → ℕ |
      v Option.none ∈ (fun k => Part.bind (Part.ofOption
        (@Encodable.decode (Fin n → ℕ) Primcodable.finArrow.toEncodable k)) (fun a => f a))
        (enc (v ∘ some))} :=
    dioph_comp2 (S := fun k y => y ∈ Part.bind (Part.ofOption
        (@Encodable.decode (Fin n → ℕ) Primcodable.finArrow.toEncodable k)) (fun a => f a))
      (reindex_diophFn some (Dioph.encode_fin_dioph n)) (proj_dioph Option.none) hf'.dioph_graph
  refine hd.ext fun v => ?_
  have henc : enc (v ∘ some) =
      @Encodable.encode (Fin n → ℕ) Primcodable.finArrow.toEncodable (v ∘ some) :=
    (Primcodable.encode_finArrow (v ∘ some)).symm
  simp only [henc, @Encodable.encodek (Fin n → ℕ) Primcodable.finArrow.toEncodable (v ∘ some),
    PFun.graph, Set.mem_ofPred_eq, Part.coe_some, Part.bind_some]

/-- Every partial recursive function on finite tuples of natural numbers has a Diophantine
domain. -/
theorem dioph_dom {n : ℕ} {β : Type*} [Primcodable β] {f : (Fin n → ℕ) →. β} (hf : Partrec f) :
    Dioph f.Dom :=
  (Dioph.dom_dioph (hf.map (Computable.const (0 : ℕ)).to₂).diophPFun).ext fun x => by
    simp [PFun.mem_dom, Part.dom_iff_mem]

end Partrec

namespace REPred

/-- Every recursively enumerable subset of `Fin n → ℕ` is Diophantine. -/
theorem dioph {n : ℕ} {S : Set (Fin n → ℕ)} (h : REPred fun x => x ∈ S) : Dioph S :=
  (Partrec.dioph_dom h).ext fun x => by simp [Part.dom_iff_mem]

/-- Every recursively enumerable subset of `Fin (n + 1) → ℕ` admits a uniform Diophantine
parametrization of its sections: there are a fixed witness arity `m` and a
primitive-recursive map `f : ℕ → TauCeti.PolyCode` representing `Fin.cons k x ∈ U`. -/
theorem exists_primrec_polyCode_cons {n : ℕ} {U : Set (Fin (n + 1) → ℕ)}
    (hU : REPred fun v => v ∈ U) :
    ∃ (m : ℕ) (f : ℕ → TauCeti.PolyCode), Primrec f ∧
      ∀ (k : ℕ) (x : Fin n → ℕ),
        Fin.cons k x ∈ U ↔
          ∃ y : Fin m → ℕ,
            eval (Nat.cast ∘ Sum.elim x y) ((f k).toMvPolynomial n m) = 0 := by
  obtain ⟨m, p, hp⟩ := hU.dioph.exists_fin_mvPolynomial
  obtain ⟨e, rfl⟩ := p.exists_polyCode
  refine ⟨m, fun k => e.substFree0 (k : ℤ),
    TauCeti.PolyCode.primrec₂_substFree0.comp Primrec.int_natCast (Primrec.const e),
    fun k x => (hp (Fin.cons k x)).trans <| exists_congr fun y => ?_⟩
  rw [TauCeti.PolyCode.eval_toMvPolynomial_nat_substFree0]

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
on `Fin n → ℕ`. Here `Encodable.encode (List.ofFn x)` is the encoding of `Fin n → ℕ` induced
by `Primcodable.finArrow`. -/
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
  obtain ⟨m, f, hf, hspec⟩ := hU.exists_primrec_polyCode_cons
  exact ⟨m, fun c => f (Encodable.encode c), hf.comp Primrec.encode, fun c x => by
    simpa [U] using hspec (Encodable.encode c) x⟩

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
  obtain ⟨m, f, hf, hspec⟩ := hU.exists_primrec_polyCode_cons
  exact ⟨m, fun c => f (Encodable.encode c), hf.comp Primrec.encode, fun c x y => by
    simpa [U] using hspec (Encodable.encode c) ![x, y]⟩

end TauCeti
