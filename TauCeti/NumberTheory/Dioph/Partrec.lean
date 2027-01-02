/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
import TauCeti.Computability.Partrec.Search
import TauCeti.Logic.Encodable.Pi
import TauCeti.NumberTheory.Dioph.Beta
import TauCeti.NumberTheory.Dioph.BoundedForall
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Partial recursive functions have Diophantine graphs

Every partial recursive function `f : ℕ →. ℕ` has a Diophantine graph:
`{(x, z) | z ∈ f x}` is Diophantine. The proof proceeds by structural induction on
`Nat.Partrec`. The initial functions use basic arithmetic together with
`Dioph.unpair_left_dioph` and `Dioph.unpair_right_dioph`, pairing uses `Dioph.pair_dioph`, and
composition uses existential projection. Primitive recursion encodes the finite computation run
with Gödel's β-function (`Dioph.beta_dioph`, `Nat.exists_beta_eq`) and verifies every transition
using bounded universal closure (`Dioph.vec_forall_lt_dioph`). Minimization `Nat.rfind` requires
`0 ∈ f (Nat.pair a n)` together with `∀ m < n, ∃ k, k + 1 ∈ f (Nat.pair a m)` via
`Dioph.vec_forall_lt_dioph`, certifying defined nonzero outputs at all earlier indices and
excluding divergence before `n`.

Lifting through `Encodable.decode₂` and the Diophantine encoding of `Fin n → ℕ` extends this
characterization to `Partrec`, `Computable`, `Primrec`, and `REPred`, giving the
`REPred → Dioph` direction of the Matiyasevich–Robinson–Davis–Putnam theorem and a universal
Diophantine graph (and finite integer-polynomial normal form) for `Nat.Partrec.Code.eval`.

## Main results

* `Nat.Partrec.dioph_mem`, `Nat.Partrec.diophPFun`, `Nat.Partrec.dioph_dom_comp`:
  graphs and domains of `Nat.Partrec` functions are Diophantine.
* `Nat.Primrec.diophFn`, `Nat.Primrec.diophFn_comp`:
  primitive recursive functions on `ℕ` are Diophantine.
* `TauCeti.encode_finArrow_dioph`: the `Primcodable.finArrow` encoding
  `(Fin n → ℕ) → ℕ` is Diophantine.
* `Partrec.dioph_encoded_mem`, `Partrec.diophPFun`, `Computable.diophFn`, `Primrec.diophFn`:
  partial recursive, computable, and primitive recursive functions have Diophantine graphs.
* `REPred.dioph_encoded`, `REPred.dioph`, `REPred.dioph_nat`:
  recursively enumerable predicates on `Primcodable` types, `Fin n → ℕ`, and `ℕ` are
  Diophantine.
* `REPred.exists_mvPolynomial_int`: a recursively enumerable predicate on `ℕ` is the solvability
  in integers of a one-parameter integer polynomial family.
* `TauCeti.eval_graph_dioph`, `TauCeti.eval_diophPFun`, `TauCeti.eval_dom_dioph`,
  `TauCeti.exists_universal_code_mvPolynomial`, `TauCeti.exists_universal_dom_mvPolynomial`:
  universal Diophantine computation graph and finite integer-polynomial normal forms for
  `Nat.Partrec.Code.eval`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§6–8.
* M. M. Carneiro, *Formalizing computability theory via partial recursive functions*,
  Mathlib documentation (`Mathlib.Computability.Partrec`).
-/

public section

namespace Nat.Partrec

open Dioph Vector3

open scoped Vector3

/-- The finite iteration used by `Nat.Partrec.prec`. -/
private def precIter (f g : ℕ →. ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i))

private theorem exists_run_of_mem_precIter {f g : ℕ →. ℕ} {a : ℕ} :
    ∀ {n z : ℕ}, z ∈ precIter f g a n →
      ∃ s : Fin (n + 1) → ℕ, s 0 ∈ f a ∧
        (∀ y (hy : y < n),
          s ⟨y + 1, by omega⟩ ∈ g (Nat.pair a (Nat.pair y (s ⟨y, by omega⟩)))) ∧
        s ⟨n, by omega⟩ = z
  | 0, z, hz => ⟨fun _ => z, hz, fun _ hy => absurd hy (Nat.not_lt_zero _), rfl⟩
  | n + 1, z, hz => by
    unfold precIter at hz
    obtain ⟨i, hi, hzi⟩ := Part.mem_bind_iff.1 <|
      (Nat.rec_add_one (motive := fun _ => Part ℕ) (f a)
        (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i))) n) ▸ hz
    obtain ⟨s, hs0, hsstep, hslast⟩ := exists_run_of_mem_precIter hi
    refine ⟨Fin.snoc s z, ?_, ?_, Fin.snoc_last _ _⟩
    · simpa [Fin.snoc_castSucc] using hs0
    · intro y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with hlt | hy_eq
      · have h1 : (⟨y + 1, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨y + 1, by omega⟩ := rfl
        have h2 : (⟨y, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨y, by omega⟩ := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hsstep y hlt
      · subst hy_eq
        have h1 : (⟨y + 1, by omega⟩ : Fin (y + 2)) = Fin.last (y + 1) := rfl
        have h2 : (⟨y, by omega⟩ : Fin (y + 2)) = Fin.castSucc ⟨y, by omega⟩ := rfl
        rw [h1, h2, Fin.snoc_last, Fin.snoc_castSucc, hslast]
        exact hzi

private theorem mem_precIter_of_beta {f g : ℕ →. ℕ} {a n u : ℕ}
    (h0 : Nat.beta u 0 ∈ f a)
    (hstep : ∀ y < n, Nat.beta u (y + 1) ∈ g (Nat.pair a (Nat.pair y (Nat.beta u y)))) :
    ∀ k ≤ n, Nat.beta u k ∈ precIter f g a k
  | 0, _ => h0
  | k + 1, hk => by
    unfold precIter
    exact (Nat.rec_add_one (motive := fun _ => Part ℕ) (f a)
      (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i))) k).symm ▸
      Part.mem_bind_iff.2 ⟨Nat.beta u k, mem_precIter_of_beta h0 hstep k (by omega),
        hstep k (by omega)⟩

/-- Membership in a primitive-recursion step holds exactly when some Gödel β-code stores a valid
computation run starting in `f a`, obeying the step relation `g` at every index `y < n`, and
ending at `z`. -/
private theorem mem_prec_iff {f g : ℕ →. ℕ} {a n z : ℕ} :
    z ∈ precIter f g a n ↔
      ∃ u, Nat.beta u 0 ∈ f a ∧
        (∀ y < n, Nat.beta u (y + 1) ∈ g (Nat.pair a (Nat.pair y (Nat.beta u y)))) ∧
        Nat.beta u n = z := by
  constructor
  · intro hz
    obtain ⟨s, hs0, hsstep, hslast⟩ := exists_run_of_mem_precIter hz
    obtain ⟨u, hu⟩ := Nat.exists_beta_eq s
    refine ⟨u, ?_, ?_, ?_⟩
    · simpa [hu ⟨0, by omega⟩] using hs0
    · intro y hy
      simpa [hu ⟨y + 1, by omega⟩, hu ⟨y, by omega⟩] using hsstep y hy
    · simpa [hu ⟨n, by omega⟩] using hslast
  · rintro ⟨u, h0, hstep, rfl⟩
    exact mem_precIter_of_beta h0 hstep n le_rfl

/-- Primitive recursion preserves having a Diophantine graph. -/
private theorem dioph_graph_prec {f g : ℕ →. ℕ}
    (ihf : Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)})
    (ihg : Dioph {v : Vector3 ℕ 2 | v &0 ∈ g (v &1)}) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ Nat.unpaired (precIter f g) (v &1)} := by
  -- Inside `(D∃) 2` the variables are `[u, z, x]`; inside `vec_forall_lt_dioph` they are
  -- `[y, u, z, x]`.
  have h0 : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) 0 ∈ f (v &2).unpair.1} :=
    dioph_comp2 (S := fun z x => z ∈ f x) (beta_dioph (D&0) (D.0)) (unpair_left_dioph (D&2)) ihf
  have hstepBody : Dioph {w : Vector3 ℕ 4 |
      Nat.beta (w &1) (w &0 + 1) ∈
        g (Nat.pair (w &3).unpair.1 (Nat.pair (w &0) (Nat.beta (w &1) (w &0))))} :=
    dioph_comp2 (S := fun z x => z ∈ g x) (beta_dioph (D&1) (D&0 D+ D.1))
      (pair_dioph (unpair_left_dioph (D&3)) (pair_dioph (D&0) (beta_dioph (D&1) (D&0)))) ihg
  have hstep : Dioph {v : Vector3 ℕ 3 | ∀ y < (v &2).unpair.2,
      Nat.beta (v &0) (y + 1) ∈ g (Nat.pair (v &2).unpair.1 (Nat.pair y (Nat.beta (v &0) y)))} :=
    (vec_forall_lt_dioph (unpair_right_dioph (D&2)) hstepBody).ext fun _ => Iff.rfl
  have hlast : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) (v &2).unpair.2 = v &1} :=
    beta_dioph (D&0) (unpair_right_dioph (D&2)) D= D&1
  exact ((D∃) 2 <| h0 D∧ hstep D∧ hlast).ext fun v =>
    (mem_prec_iff (f := f) (g := g)
      (a := (v &1).unpair.1) (n := (v &1).unpair.2) (z := v &0)).symm

/-- Minimization `Nat.rfind` preserves having a Diophantine graph. Every earlier index `m < n`
must be defined with a nonzero output, written as `k + 1` for some witness `k`. -/
private theorem dioph_graph_rfind {f : ℕ →. ℕ}
    (ihf : Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)}) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ Nat.rfind fun n =>
      (fun m => decide (m = 0)) <$> f (Nat.pair (v &1) n)} := by
  -- Inside `vec_forall_lt_dioph` the variables are `[m, n, a]`; inside `(D∃) 3` they are
  -- `[k, m, n, a]`.
  have hzero : Dioph {v : Vector3 ℕ 2 | 0 ∈ f (Nat.pair (v &1) (v &0))} :=
    dioph_comp2 (S := fun z x => z ∈ f x) (D.0) (pair_dioph (D&1) (D&0)) ihf
  have hminBody : Dioph {w : Vector3 ℕ 4 | w &0 + 1 ∈ f (Nat.pair (w &3) (w &1))} :=
    dioph_comp2 (S := fun z x => z ∈ f x) (D&0 D+ D.1) (pair_dioph (D&3) (D&1)) ihf
  have hmin : Dioph {v : Vector3 ℕ 2 | ∀ m < v &0, ∃ k, k + 1 ∈ f (Nat.pair (v &1) m)} :=
    (vec_forall_lt_dioph (D&0) <| (D∃) 3 hminBody).ext fun _ => Iff.rfl
  exact (hzero D∧ hmin).ext fun v =>
    (Nat.mem_rfind_zero_iff (f := fun m => f (Nat.pair (v &1) m)) (n := v &0)).symm

/-- Every `Nat.Partrec` partial function has a Diophantine graph on `Vector3 ℕ 2`. -/
private theorem dioph_graph_vec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)} := by
  induction hf with
  | zero => exact (D&0 D= D.0).ext fun _ => Part.mem_some_iff.symm
  | succ => exact (D&0 D= D&1 D+ D.1).ext fun _ => Part.mem_some_iff.symm
  | left => exact (unpair_left_dioph (D&1) D= D&0).ext fun _ => eq_comm.trans Part.mem_some_iff.symm
  | right =>
    exact (unpair_right_dioph (D&1) D= D&0).ext fun _ => eq_comm.trans Part.mem_some_iff.symm
  | @pair f' g' _ _ ihf ihg =>
    -- Inside the nested quantifiers the variables are `[y, x, z, a]`.
    refine ((D∃) 2 <| (D∃) 3 <|
      dioph_comp2 (S := fun z x => z ∈ f' x) (D&1) (D&3) ihf D∧
        dioph_comp2 (S := fun z x => z ∈ g' x) (D&0) (D&3) ihg D∧
        pair_dioph (D&1) (D&0) D= D&2).ext fun v => ?_
    have key :
        (∃ x y, x ∈ f' (v &1) ∧ y ∈ g' (v &1) ∧ Nat.pair x y = v &0) ↔
        v &0 ∈ (Nat.pair <$> f' (v &1) <*> g' (v &1)) := by
      simp [Seq.seq, Part.mem_bind_iff, Part.mem_map_iff]
    exact key
  | @comp f' g' _ _ ihf ihg =>
    -- Inside `(D∃) 2` the variables are `[y, z, x]`.
    refine ((D∃) 2 <|
      dioph_comp2 (S := fun z x => z ∈ g' x) (D&0) (D&2) ihg D∧
        dioph_comp2 (S := fun z x => z ∈ f' x) (D&1) (D&0) ihf).ext fun v => ?_
    exact (Part.mem_bind_iff (f := g' (v &1)) (g := f') (b := v &0)).symm
  | prec _ _ ihf ihg => exact dioph_graph_prec ihf ihg
  | rfind _ ihf => exact dioph_graph_rfind ihf

/-- If `f : ℕ →. ℕ` is partial recursive and `g, h` are Diophantine functions, then the set
`{v | h v ∈ f (g v)}` is Diophantine. -/
theorem dioph_mem {α : Type} {f : ℕ →. ℕ} {g h : (α → ℕ) → ℕ}
    (hf : Nat.Partrec f) (dg : DiophFn g) (dh : DiophFn h) :
    Dioph {v | h v ∈ f (g v)} :=
  dioph_comp2 (S := fun z x => z ∈ f x) dh dg (dioph_graph_vec hf)

/-- Precomposing a `Nat.Partrec` function with a Diophantine function yields a Diophantine partial
function. -/
theorem diophPFun_comp {α : Type} {f : ℕ →. ℕ} {g : (α → ℕ) → ℕ}
    (hf : Nat.Partrec f) (dg : DiophFn g) :
    DiophPFun fun v => f (g v) :=
  hf.dioph_mem (reindex_diophFn some dg) (proj_dioph Option.none)

/-- Every `Nat.Partrec` function is a Diophantine partial function on 1-tuples. -/
theorem diophPFun {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    DiophPFun fun v : Fin 1 → ℕ => f (v 0) :=
  hf.diophPFun_comp (proj_dioph 0)

/-- The domain of a `Nat.Partrec` function pulled back along a Diophantine function is
Diophantine. -/
theorem dioph_dom_comp {α : Type} {f : ℕ →. ℕ} {g : (α → ℕ) → ℕ}
    (hf : Nat.Partrec f) (dg : DiophFn g) :
    Dioph {v | (f (g v)).Dom} :=
  Dioph.dom_dioph (hf.diophPFun_comp dg)

end Nat.Partrec

namespace Nat.Primrec

open Dioph

/-- Precomposing a `Nat.Primrec` function with a Diophantine function yields a Diophantine
function. -/
theorem diophFn_comp {α : Type} {f : ℕ → ℕ} {g : (α → ℕ) → ℕ}
    (hf : Nat.Primrec f) (dg : DiophFn g) :
    DiophFn fun v => f (g v) := by
  rw [diophFn_iff_pFun]
  exact (Nat.Partrec.of_primrec hf).diophPFun_comp dg

/-- Every `Nat.Primrec` function is a Diophantine function on 1-tuples. -/
theorem diophFn {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    DiophFn fun v : Fin 1 → ℕ => f (v 0) :=
  hf.diophFn_comp (proj_dioph 0)

end Nat.Primrec

namespace TauCeti

open Dioph

/-- The `Primcodable.finArrow` encoding `(Fin n → ℕ) → ℕ` (used by `Partrec` and `REPred` on
finite tuples) is a Diophantine function. -/
theorem encode_finArrow_dioph {n : ℕ} :
    DiophFn fun v : Fin n → ℕ =>
      @Encodable.encode (Fin n → ℕ) Primcodable.finArrow.toEncodable v := by
  induction n with
  | zero =>
    have heq : (fun v : Fin 0 → ℕ =>
        @Encodable.encode (Fin 0 → ℕ) Primcodable.finArrow.toEncodable v) =
        Function.const _ 0 := by
      funext v
      rw [encode_finArrow_eq_encode_ofFn, List.ofFn_zero, Encodable.encode_list_nil]
      rfl
    rw [heq]
    exact const_dioph 0
  | succ n ih =>
    have heq : (fun v : Fin (n + 1) → ℕ =>
        @Encodable.encode (Fin (n + 1) → ℕ) Primcodable.finArrow.toEncodable v) =
        fun v => Nat.pair (v 0)
          (@Encodable.encode (Fin n → ℕ) Primcodable.finArrow.toEncodable (v ∘ Fin.succ)) + 1 := by
      funext v
      rw [encode_finArrow_eq_encode_ofFn, encode_finArrow_eq_encode_ofFn, List.ofFn_succ,
        Encodable.encode_list_cons, Encodable.encode_nat]
      rfl
    rw [heq]
    exact pair_dioph (proj_dioph 0) (reindex_diophFn Fin.succ ih) D+ D.1

end TauCeti

namespace Partrec

open Dioph

/-- For any partial recursive function `f : α →. β` between `Primcodable` types and Diophantine
functions `g, h`, the set of inputs `v` for which `g v` encodes some `a` and `h v` encodes some
`b ∈ f a` is Diophantine. -/
theorem dioph_encoded_mem {α β : Type*} [Primcodable α] [Primcodable β] {γ : Type}
    {f : α →. β} (hf : Partrec f) {g h : (γ → ℕ) → ℕ}
    (dg : DiophFn g) (dh : DiophFn h) :
    Dioph {v | ∃ (a : α) (b : β),
      Encodable.encode a = g v ∧ Encodable.encode b = h v ∧ b ∈ f a} := by
  refine ((Partrec.bind_decode₂_iff.1 hf).dioph_mem dg dh).ext fun v => ?_
  simp only [Set.mem_ofPred_eq, Part.mem_bind_iff, Part.mem_coe, Encodable.mem_decode₂,
    Part.mem_map_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hbe⟩
    exact ⟨a, b, ha, hbe, hb⟩
  · rintro ⟨a, b, ha, hbe, hb⟩
    exact ⟨a, ha, b, hb, hbe⟩

/-- Every partial recursive function `(Fin n → ℕ) →. ℕ` is a Diophantine partial function. -/
theorem diophPFun {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (hf : Partrec f) :
    DiophPFun f :=
  (hf.dioph_encoded_mem (reindex_diophFn some TauCeti.encode_finArrow_dioph)
    (proj_dioph Option.none)).ext fun v => by
    simp [Set.mem_ofPred_eq, Function.comp_def, Encodable.encode_nat, PFun.graph,
      Encodable.encode_inj]

end Partrec

namespace Computable

open Dioph

/-- Every computable function `(Fin n → ℕ) → ℕ` is Diophantine. -/
theorem diophFn {n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : Computable f) :
    DiophFn f := by
  rw [diophFn_iff_pFun]
  exact Partrec.diophPFun hf

end Computable

namespace Primrec

open Dioph

/-- Every primitive recursive function `(Fin n → ℕ) → ℕ` is Diophantine. -/
theorem diophFn {n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : Primrec f) :
    DiophFn f :=
  hf.to_comp.diophFn

end Primrec

namespace REPred

open Dioph

/-- For a recursively enumerable predicate `p : α → Prop` on a `Primcodable` type and a
Diophantine function `g`, the set `{v | ∃ a, encode a = g v ∧ p a}` is Diophantine. -/
theorem dioph_encoded_comp {α : Type*} [Primcodable α] {γ : Type}
    {p : α → Prop} (hp : REPred p) {g : (γ → ℕ) → ℕ} (dg : DiophFn g) :
    Dioph {v | ∃ a : α, Encodable.encode a = g v ∧ p a} :=
  (Partrec.dioph_encoded_mem hp dg (const_dioph (Encodable.encode ()))).ext fun v => by
    simp [Set.mem_ofPred_eq, Part.mem_assert_iff, Unique.exists_iff]

/-- For a recursively enumerable predicate `p : α → Prop` on a `Primcodable` type, the set of
natural-number codes of elements satisfying `p` is Diophantine. -/
theorem dioph_encoded {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    Dioph {v : Fin 1 → ℕ | ∃ a : α, Encodable.encode a = v 0 ∧ p a} :=
  hp.dioph_encoded_comp (proj_dioph 0)

/-- Every recursively enumerable subset of `Fin n → ℕ` is Diophantine. -/
theorem dioph {n : ℕ} {S : Set (Fin n → ℕ)} (h : REPred fun x => x ∈ S) :
    Dioph S :=
  (h.dioph_encoded_comp TauCeti.encode_finArrow_dioph).ext fun v => by
    simp [Encodable.encode_inj]

/-- Pulling back a recursively enumerable predicate on `ℕ` along a Diophantine function yields a
Diophantine set. -/
theorem dioph_comp {γ : Type} {p : ℕ → Prop} (hp : REPred p) {g : (γ → ℕ) → ℕ} (dg : DiophFn g) :
    Dioph {v | p (g v)} := by
  refine (hp.dioph_encoded_comp dg).ext fun v => ?_
  simp [Encodable.encode_nat]

/-- Every recursively enumerable subset of `ℕ` is Diophantine on 1-tuples. -/
theorem dioph_nat {S : Set ℕ} (h : REPred fun x => x ∈ S) :
    Dioph {v : Fin 1 → ℕ | v 0 ∈ S} :=
  h.dioph_comp (proj_dioph 0)

/-- **One-parameter integer Diophantine form.** A recursively enumerable predicate `P` on `ℕ`
is the solvability in integers of a one-parameter integer polynomial family: there is
`q ∈ ℤ[t, x₁, …, xₙ]` with `P a ↔ ∃ x ∈ ℤⁿ, q(a, x) = 0` for every `a : ℕ`. -/
theorem exists_mvPolynomial_int {P : ℕ → Prop} (hP : REPred P) :
    ∃ (n : ℕ) (q : MvPolynomial (Fin (n + 1)) ℤ),
      ∀ a : ℕ, P a ↔ ∃ x : Fin n → ℤ, MvPolynomial.eval (Fin.cons (a : ℤ) x) q = 0 := by
  obtain ⟨n, q, hq⟩ := (dioph_nat (S := Set.ofPred P) hP).exists_fin_mvPolynomial_int
  refine ⟨n, MvPolynomial.rename (Sum.elim (fun _ ↦ 0) Fin.succ) q,
    fun a ↦ (hq ![a]).trans ?_⟩
  have (x : Fin n → ℤ) : (Fin.cons (a : ℤ) x : Fin (n + 1) → ℤ) ∘
      Sum.elim (fun _ ↦ 0) Fin.succ = Sum.elim (Nat.cast ∘ ![a]) x := by
    ext (i | j)
    · simp [Fin.fin_one_eq_zero i]
    · simp
  simp [MvPolynomial.eval_rename, this]

end REPred

namespace TauCeti

open Dioph

/-- The universal graph `{(e, x, y) | y ∈ (Nat.Partrec.Code.ofNatCode e).eval x}` is
Diophantine. -/
theorem eval_graph_dioph :
    Dioph {v : Fin 3 → ℕ | v 2 ∈ (Nat.Partrec.Code.ofNatCode (v 0)).eval (v 1)} := by
  refine (Nat.Partrec.Code.eval_part.dioph_encoded_mem
    (pair_dioph (proj_dioph 0) (proj_dioph 1)) (proj_dioph 2)).ext fun v => ?_
  have hcode (c : Nat.Partrec.Code) :
      Encodable.encode c = v 0 ↔ c = Nat.Partrec.Code.ofNatCode (v 0) := by
    simpa [Denumerable.eqv, Nat.Partrec.Code.ofNatCode_eq] using
      ((Denumerable.eqv Nat.Partrec.Code).eq_symm_apply (x := v 0) (y := c)).symm
  simp [Set.mem_ofPred_eq, Prod.exists, Encodable.encode_prod_val, Encodable.encode_nat,
    Nat.pair_eq_pair, hcode]

/-- The universal evaluator `(e, x) ↦ (Nat.Partrec.Code.ofNatCode e).eval x` is a Diophantine
partial function. -/
theorem eval_diophPFun :
    DiophPFun fun v : Fin 2 → ℕ => (Nat.Partrec.Code.ofNatCode (v 0)).eval (v 1) := by
  refine (reindex_dioph (Option (Fin 2))
    (fun i : Fin 3 => match i with | 0 => some 0 | 1 => some 1 | 2 => Option.none)
    eval_graph_dioph).ext fun v => Iff.rfl

/-- The universal halting set `{(e, x) | ((Nat.Partrec.Code.ofNatCode e).eval x).Dom}` is
Diophantine. -/
theorem eval_dom_dioph :
    Dioph {v : Fin 2 → ℕ | ((Nat.Partrec.Code.ofNatCode (v 0)).eval (v 1)).Dom} :=
  Dioph.dom_dioph eval_diophPFun

/-- **Universal Diophantine computation graph.** There is a single integer polynomial `p` with
finitely many witness variables cutting out the graph `y ∈ c.eval x` for every
`c : Nat.Partrec.Code` and `x, y : ℕ`. -/
theorem exists_universal_code_mvPolynomial :
    ∃ (m : ℕ) (p : MvPolynomial (Fin 3 ⊕ Fin m) ℤ),
      ∀ (c : Nat.Partrec.Code) (x y : ℕ),
        y ∈ c.eval x ↔
          ∃ t : Fin m → ℕ,
            MvPolynomial.eval (Nat.cast ∘ Sum.elim ![Encodable.encode c, x, y] t) p = 0 := by
  obtain ⟨m, p, hp⟩ := eval_graph_dioph.exists_fin_mvPolynomial
  refine ⟨m, p, fun c x y => ?_⟩
  have := hp ![Encodable.encode c, x, y]
  simpa [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode] using this

/-- **Universal Diophantine halting predicate.** There is a single integer polynomial `p` with
finitely many witness variables cutting out `(c.eval x).Dom` for every `c : Nat.Partrec.Code` and
`x : ℕ`. -/
theorem exists_universal_dom_mvPolynomial :
    ∃ (m : ℕ) (p : MvPolynomial (Fin 2 ⊕ Fin m) ℤ),
      ∀ (c : Nat.Partrec.Code) (x : ℕ),
        (c.eval x).Dom ↔
          ∃ t : Fin m → ℕ,
            MvPolynomial.eval (Nat.cast ∘ Sum.elim ![Encodable.encode c, x] t) p = 0 := by
  obtain ⟨m, p, hp⟩ := eval_dom_dioph.exists_fin_mvPolynomial
  refine ⟨m, p, fun c x => ?_⟩
  have := hp ![Encodable.encode c, x]
  simpa [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode] using this

end TauCeti
