/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Sum.Order
public import TauCeti.Computability.Primrec.Int
public import TauCeti.Computability.Primrec.List
public import TauCeti.NumberTheory.Dioph.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.List.Sort
import TauCeti.Computability.Primrec.Basic

/-!
# Effective coding of integer polynomials

Mathlib's `Poly α` is a subtype of functions `(α → ℕ) → ℤ` carrying a propositional polynomiality
certificate, so a bare `Poly` supplies no syntactic tree for computable algorithms. This file
provides a finite, primitive-recursively encoded syntax `TauCeti.PolyExpr α` for integer
polynomials in variables `α`, with signed integer coefficients, constants, variables, addition and
multiplication (and derived negation and subtraction).

For any `Primcodable α`, `PolyExpr α` carries a `Primcodable` instance whose constructors and
structural recursion are primitive recursive. Consequently:

* evaluation `PolyExpr.eval` is primitive recursive and agrees with `MvPolynomial.eval` and
  `Poly` evaluation on natural and integer assignments;
* canonical normalization `PolyExpr.normalize` (and `PolyExpr.normalizeSum` on `α ⊕ β`, keeping
  free and witness variable blocks separated) is primitive recursive, preserves evaluation and the
  decoded `MvPolynomial`, is idempotent, and identifies two expressions exactly when they denote
  the same multivariate integer polynomial.

Every `MvPolynomial α ℤ` and every `Poly α` admits a `PolyExpr α` representative by classical
existence (`PolyExpr.exists_toMvPolynomial_eq`, `PolyExpr.exists_toPoly_eq`); no computable
reification from a bare `Poly` is asserted.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
-/

public section

open Encodable

namespace TauCeti

/-- Finite syntactic expressions for multivariate integer polynomials in variables `α`, with
signed integer coefficients. -/
inductive PolyExpr (α : Type*)
  | const (c : ℤ)
  | var (i : α)
  | add (p q : PolyExpr α)
  | mul (p q : PolyExpr α)
  deriving DecidableEq

namespace PolyExpr

variable {α β γ : Type*}

/-- Syntactic negation of a polynomial expression. -/
def neg (e : PolyExpr α) : PolyExpr α :=
  mul (const (-1)) e

/-- Syntactic subtraction of polynomial expressions. -/
def sub (p q : PolyExpr α) : PolyExpr α :=
  add p (neg q)

/-- Rename variables in a polynomial expression. -/
def map (f : α → β) : PolyExpr α → PolyExpr β
  | const c => const c
  | var i => var (f i)
  | add p q => add (p.map f) (q.map f)
  | mul p q => mul (p.map f) (q.map f)

@[simp] theorem map_const (f : α → β) (c : ℤ) : (const c).map f = const c := (rfl)
@[simp] theorem map_var (f : α → β) (i : α) : (var i).map f = var (f i) := (rfl)
@[simp] theorem map_add (f : α → β) (p q : PolyExpr α) :
    (add p q).map f = add (p.map f) (q.map f) := (rfl)
@[simp] theorem map_mul (f : α → β) (p q : PolyExpr α) :
    (mul p q).map f = mul (p.map f) (q.map f) := (rfl)
@[simp] theorem map_neg (f : α → β) (e : PolyExpr α) : e.neg.map f = (e.map f).neg := (rfl)
@[simp] theorem map_sub (f : α → β) (p q : PolyExpr α) :
    (sub p q).map f = sub (p.map f) (q.map f) := (rfl)

@[simp]
theorem map_id (e : PolyExpr α) : e.map id = e := by
  induction e <;> simp [*]

theorem map_comp (g : β → γ) (f : α → β) (e : PolyExpr α) :
    (e.map f).map g = e.map (g ∘ f) := by
  induction e <;> simp [*]

/-- Computable evaluation of a polynomial expression on an integer assignment. -/
def eval (v : α → ℤ) : PolyExpr α → ℤ
  | const c => c
  | var i => v i
  | add p q => p.eval v + q.eval v
  | mul p q => p.eval v * q.eval v

@[simp] theorem eval_const (v : α → ℤ) (c : ℤ) : (const c).eval v = c := (rfl)
@[simp] theorem eval_var (v : α → ℤ) (i : α) : (var i).eval v = v i := (rfl)
@[simp] theorem eval_add (v : α → ℤ) (p q : PolyExpr α) :
    (add p q).eval v = p.eval v + q.eval v := (rfl)
@[simp] theorem eval_mul (v : α → ℤ) (p q : PolyExpr α) :
    (mul p q).eval v = p.eval v * q.eval v := (rfl)
@[simp] theorem eval_neg (v : α → ℤ) (e : PolyExpr α) : e.neg.eval v = -e.eval v := by
  simp [neg]
@[simp] theorem eval_sub (v : α → ℤ) (p q : PolyExpr α) :
    (sub p q).eval v = p.eval v - q.eval v := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem eval_map (v : β → ℤ) (f : α → β) (e : PolyExpr α) :
    (e.map f).eval v = e.eval (v ∘ f) := by
  induction e <;> simp [*]

/-- Decode a polynomial expression into `MvPolynomial α ℤ`. -/
noncomputable def toMvPolynomial : PolyExpr α → MvPolynomial α ℤ
  | const c => MvPolynomial.C c
  | var i => MvPolynomial.X i
  | add p q => p.toMvPolynomial + q.toMvPolynomial
  | mul p q => p.toMvPolynomial * q.toMvPolynomial

@[simp] theorem toMvPolynomial_const (c : ℤ) :
    (const c : PolyExpr α).toMvPolynomial = MvPolynomial.C c := (rfl)
@[simp] theorem toMvPolynomial_var (i : α) :
    (var i : PolyExpr α).toMvPolynomial = MvPolynomial.X i := (rfl)
@[simp] theorem toMvPolynomial_add (p q : PolyExpr α) :
    (add p q).toMvPolynomial = p.toMvPolynomial + q.toMvPolynomial := (rfl)
@[simp] theorem toMvPolynomial_mul (p q : PolyExpr α) :
    (mul p q).toMvPolynomial = p.toMvPolynomial * q.toMvPolynomial := (rfl)
@[simp] theorem toMvPolynomial_neg (e : PolyExpr α) :
    e.neg.toMvPolynomial = -e.toMvPolynomial := by
  simp [neg]
@[simp] theorem toMvPolynomial_sub (p q : PolyExpr α) :
    (sub p q).toMvPolynomial = p.toMvPolynomial - q.toMvPolynomial := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem toMvPolynomial_map (f : α → β) (e : PolyExpr α) :
    (e.map f).toMvPolynomial = MvPolynomial.rename f e.toMvPolynomial := by
  induction e <;> simp [*]

/-- Computable evaluation agrees with `MvPolynomial.eval` on the decoded polynomial. -/
theorem eval_eq_mvPolynomial_eval (v : α → ℤ) (e : PolyExpr α) :
    e.eval v = MvPolynomial.eval v e.toMvPolynomial := by
  induction e <;> simp [*]

/-- Decode a polynomial expression into Mathlib's native `Poly α`. -/
def toPoly : PolyExpr α → Poly α
  | const c => Poly.const c
  | var i => Poly.proj i
  | add p q => p.toPoly + q.toPoly
  | mul p q => p.toPoly * q.toPoly

@[simp] theorem toPoly_const (c : ℤ) : (const c : PolyExpr α).toPoly = Poly.const c := (rfl)
@[simp] theorem toPoly_var (i : α) : (var i : PolyExpr α).toPoly = Poly.proj i := (rfl)
@[simp] theorem toPoly_add (p q : PolyExpr α) : (add p q).toPoly = p.toPoly + q.toPoly := (rfl)
@[simp] theorem toPoly_mul (p q : PolyExpr α) : (mul p q).toPoly = p.toPoly * q.toPoly := (rfl)
@[simp] theorem toPoly_neg (e : PolyExpr α) : e.neg.toPoly = -e.toPoly := by
  ext x; simp [neg]
@[simp] theorem toPoly_sub (p q : PolyExpr α) : (sub p q).toPoly = p.toPoly - q.toPoly := by
  ext x; simp [sub, sub_eq_add_neg]

/-- `toPoly` agrees with `MvPolynomial.toPoly` composed with `toMvPolynomial`. -/
theorem toPoly_eq (e : PolyExpr α) : e.toPoly = MvPolynomial.toPoly e.toMvPolynomial := by
  induction e with
  | const c => exact (MvPolynomial.toPoly_C c).symm
  | var i => exact (MvPolynomial.toPoly_X i).symm
  | add p q hp hq => simp [hp, hq]
  | mul p q hp hq => simp [hp, hq]

/-- Evaluation of `e.toPoly` at a natural assignment equals `e.eval` at its integer casts. -/
@[simp]
theorem toPoly_apply (e : PolyExpr α) (x : α → ℕ) :
    e.toPoly x = e.eval (Nat.cast ∘ x) := by
  rw [toPoly_eq, MvPolynomial.toPoly_apply, eval_eq_mvPolynomial_eval]

/-- Every multivariate integer polynomial is represented by some syntactic expression. This is an
existence statement, not a computable reification algorithm. -/
theorem exists_toMvPolynomial_eq (p : MvPolynomial α ℤ) :
    ∃ e : PolyExpr α, e.toMvPolynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨const c, rfl⟩
  | add p q hp hq =>
    obtain ⟨ep, rfl⟩ := hp
    obtain ⟨eq, rfl⟩ := hq
    exact ⟨add ep eq, rfl⟩
  | mul_X p i hp =>
    obtain ⟨ep, rfl⟩ := hp
    exact ⟨mul ep (var i), rfl⟩

/-- Every native `Poly α` is represented by some syntactic expression. This is a classical
existence statement: a bare `Poly` carries only a propositional polynomiality proof and supplies
no computable extraction procedure. -/
theorem exists_toPoly_eq (f : Poly α) : ∃ e : PolyExpr α, e.toPoly = f := by
  obtain ⟨e, he⟩ := exists_toMvPolynomial_eq ((MvPolynomial.polyEquiv α).symm f)
  exact ⟨e, by rw [toPoly_eq, he, MvPolynomial.toPoly_polyEquiv_symm]⟩

section Primcodable

/-- Encode a polynomial expression as a natural number using tag mod 4 and `Nat.pair`. -/
def encodeExpr [Primcodable α] : PolyExpr α → ℕ
  | const c => 4 * encode c
  | var i => 4 * encode i + 1
  | add p q => 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 2
  | mul p q => 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 3

/-- Decode a natural number into a `PolyExpr α`, returning `none` for invalid codes. -/
def decodeExpr [Primcodable α] (n : ℕ) : Option (PolyExpr α) :=
  if h0 : n % 4 = 0 then (decode₂ ℤ (n / 4)).map const
  else if h1 : n % 4 = 1 then (decode₂ α (n / 4)).map var
  else
    have _hl1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    have _hl2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
    if n % 4 = 2 then
      (decodeExpr (n / 4).unpair.1).bind fun p => (decodeExpr (n / 4).unpair.2).map (add p)
    else
      (decodeExpr (n / 4).unpair.1).bind fun p => (decodeExpr (n / 4).unpair.2).map (mul p)
termination_by n

private theorem decodeExpr_encodeExpr [Primcodable α] (e : PolyExpr α) :
    decodeExpr (encodeExpr e) = some e := by
  induction e with
  | const c =>
    rw [decodeExpr]
    have h0 : encodeExpr (const c : PolyExpr α) % 4 = 0 := by simp [encodeExpr]
    have hd : encodeExpr (const c : PolyExpr α) / 4 = encode c := by simp [encodeExpr]
    simp only [h0, ↓reduceDIte, hd, decode₂_encode, Option.map_some]
  | var i =>
    rw [decodeExpr]
    have h1 : encodeExpr (var i) % 4 = 1 := by simp [encodeExpr]
    have hd : encodeExpr (var i) / 4 = encode i := by simp [encodeExpr]; omega
    simp only [h1, one_ne_zero, ↓reduceDIte, hd, decode₂_encode, Option.map_some]
  | add p q hp hq =>
    rw [decodeExpr]
    have h2 : encodeExpr (add p q) % 4 = 2 := by simp [encodeExpr]
    have hd : encodeExpr (add p q) / 4 = Nat.pair (encodeExpr p) (encodeExpr q) := by
      simp [encodeExpr]; omega
    simp [h2, hd, hp, hq]
  | mul p q hp hq =>
    rw [decodeExpr]
    have h3 : encodeExpr (mul p q) % 4 = 3 := by simp [encodeExpr]
    have hd : encodeExpr (mul p q) / 4 = Nat.pair (encodeExpr p) (encodeExpr q) := by
      simp [encodeExpr]; omega
    simp [h3, hd, hp, hq]

private theorem encodeExpr_of_decodeExpr [Primcodable α] (n : ℕ) :
    ∀ {e : PolyExpr α}, decodeExpr n = some e → encodeExpr e = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e h
    rw [decodeExpr] at h
    split_ifs at h with h0 h1 h2
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have := decode₂_eq_some.1 hc
      simp only [encodeExpr]; omega
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := decode₂_eq_some.1 hi
      simp only [encodeExpr]; omega
    · have hlt1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hlt2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, hq⟩ := h
      rw [Option.map_eq_some_iff] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      have he1 := ih _ hlt1 hp
      have he2 := ih _ hlt2 hq
      simp only [encodeExpr, he1, he2, Nat.pair_unpair]; omega
    · have hlt1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hlt2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, hq⟩ := h
      rw [Option.map_eq_some_iff] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      have he1 := ih _ hlt1 hp
      have he2 := ih _ hlt2 hq
      simp only [encodeExpr, he1, he2, Nat.pair_unpair]; omega

private def decodeExprIsSomeStep [Primcodable α] (_ : Unit) (ih : List Bool) : Option Bool :=
  let n := ih.length
  let m := n / 4
  let pairOk := (ih[m.unpair.1]?.getD false) && (ih[m.unpair.2]?.getD false)
  some <|
    if n % 4 = 0 then (decode₂ ℤ m).isSome
    else if n % 4 = 1 then (decode₂ α m).isSome
    else pairOk

private theorem primrec_decodeExpr_isSome_step [Primcodable α] :
    Primrec₂ (decodeExprIsSomeStep (α := α)) := by
  have hm : Primrec fun p : Unit × List Bool => p.2.length / 4 :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have hmod : Primrec fun p : Unit × List Bool => p.2.length % 4 :=
    Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have hpair : Primrec fun p : Unit × List Bool =>
      (p.2[(p.2.length / 4).unpair.1]?.getD false) &&
        (p.2[(p.2.length / 4).unpair.2]?.getD false) :=
    Primrec.and.comp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hm)))
        (Primrec.const false))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hm)))
        (Primrec.const false))
  exact (Primrec.option_some.comp <|
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0))
      (Primrec.option_isSome.comp (Primrec.decode₂.comp hm))
      (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1))
        (Primrec.option_isSome.comp (Primrec.decode₂.comp hm))
        hpair)).to₂

private theorem primrec_decodeExpr_isSome [Primcodable α] :
    Primrec fun n : ℕ => (decodeExpr (α := α) n).isSome := by
  have hmain := Primrec.nat_strong_rec (fun (_ : Unit) n => (decodeExpr (α := α) n).isSome)
    (primrec_decodeExpr_isSome_step (α := α)) fun _ n => by
      dsimp only [decodeExprIsSomeStep]
      rw [List.length_map, List.length_range, decodeExpr]
      have hlen (j : ℕ) (hj : j < n) :
          ((List.range n).map (fun k => (decodeExpr (α := α) k).isSome))[j]?.getD false =
            (decodeExpr (α := α) j).isSome := by simp [hj]
      by_cases h0 : n % 4 = 0
      · simp [h0, Option.isSome_map]
      · by_cases h1 : n % 4 = 1
        · simp [h1, Option.isSome_map]
        · have hl1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hl2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          split_ifs <;>
          · simp only [hlen _ hl1, hlen _ hl2, Option.isSome_bind]
            cases decodeExpr (α := α) (n / 4).unpair.1 <;>
              cases decodeExpr (α := α) (n / 4).unpair.2 <;> simp
  exact hmain.comp (Primrec.const ()) .id

/-- `PolyExpr α` inherits a primitive-recursive encoding from any `Primcodable α`. -/
instance instPrimcodable [Primcodable α] : Primcodable (PolyExpr α) where
  encode := encodeExpr
  decode := decodeExpr
  encodek := by exact decodeExpr_encodeExpr
  prim := Primrec.nat_iff.1 <| by
    have h := Primrec.cond (primrec_decodeExpr_isSome (α := α))
      (Primrec.succ.comp .id) (Primrec.const 0)
    refine h.of_eq fun n => ?_
    cases hd : decodeExpr (α := α) n with
    | none => simp
    | some e =>
      simp only [Option.isSome_some, Bool.cond_true, encode_some, Nat.succ_eq_add_one]
      exact congrArg (· + 1) (encodeExpr_of_decodeExpr n hd).symm

/-- The `Encodable.encode` function of `PolyExpr α` is `encodeExpr`. -/
theorem encode_eq_encodeExpr [Primcodable α] : (encode : PolyExpr α → ℕ) = encodeExpr := (rfl)

/-- The `Encodable.decode` function of `PolyExpr α` is `decodeExpr`. -/
theorem decode_eq_decodeExpr [Primcodable α] : (decode : ℕ → Option (PolyExpr α)) = decodeExpr :=
  (rfl)

/-- `PolyExpr.const` is primitive recursive. -/
theorem primrec_const [Primcodable α] : Primrec (const (α := α)) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode).of_eq fun _ => rfl

/-- `PolyExpr.var` is primitive recursive. -/
theorem primrec_var [Primcodable α] : Primrec (var (α := α)) :=
  Primrec.encode_iff.1 <|
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)).of_eq fun _ => rfl

/-- `PolyExpr.add` is primitive recursive. -/
theorem primrec_add [Primcodable α] : Primrec₂ (add (α := α)) :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 2)).to₂.of_eq fun _ _ => rfl

/-- `PolyExpr.mul` is primitive recursive. -/
theorem primrec_mul [Primcodable α] : Primrec₂ (mul (α := α)) :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3)).to₂.of_eq fun _ _ => rfl

/-- `PolyExpr.neg` is primitive recursive. -/
theorem primrec_neg [Primcodable α] : Primrec (neg (α := α)) :=
  primrec_mul.comp (Primrec.const (const (-1))) .id

/-- `PolyExpr.sub` is primitive recursive. -/
theorem primrec_sub [Primcodable α] : Primrec₂ (sub (α := α)) :=
  (primrec_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)).to₂

private theorem primrec_rec_step {σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fvar : β → α → σ}
    {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar)
    (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    Primrec₂ fun (b : β) (ih : List (Option σ)) =>
      let n := ih.length
      let m := n / 4
      some <|
        if n % 4 = 0 then (decode₂ ℤ m).map (fconst b)
        else if n % 4 = 1 then (decode₂ α m).map (fvar b)
        else if n % 4 = 2 then
          (ih[m.unpair.1]?.bind id).bind fun x =>
            (ih[m.unpair.2]?.bind id).map fun y => fadd b (x, y)
        else
          (ih[m.unpair.1]?.bind id).bind fun x =>
            (ih[m.unpair.2]?.bind id).map fun y => fmul b (x, y) := by
  have hcomb (op : β → σ × σ → σ) (hop : Primrec₂ op) :
      Primrec fun p : β × List (Option σ) =>
        (p.2[(p.2.length / 4).unpair.1]?.bind id).bind fun x =>
          (p.2[(p.2.length / 4).unpair.2]?.bind id).map fun y => op p.1 (x, y) := by
    have hm4 : Primrec fun p : β × List (Option σ) => p.2.length / 4 :=
      Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
    have h1 := Primrec.list_getElem?_bind_id.comp Primrec.snd
      (Primrec.fst.comp (Primrec.unpair.comp hm4))
    have h2 := Primrec.list_getElem?_bind_id.comp Primrec.snd
      (Primrec.snd.comp (Primrec.unpair.comp hm4))
    exact Primrec.option_bind h1
      (Primrec.option_map (h2.comp Primrec.fst)
        (hop.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂
  have hm4 : Primrec fun p : β × List (Option σ) => p.2.length / 4 :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have hmod : Primrec fun p : β × List (Option σ) => p.2.length % 4 :=
    Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have h0 := Primrec.option_map (Primrec.decode₂.comp hm4)
    (hc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have h1 := Primrec.option_map (Primrec.decode₂.comp hm4)
    (hv.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.option_some.comp <|
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1)) h1
        (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 2))
          (hcomb fadd ha) (hcomb fmul hm)))).to₂

/-- Structural recursion on `PolyExpr α`, with a parameter `b : β`, is primitive recursive
whenever all constructor cases are primitive recursive. -/
theorem primrec_rec {σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fvar : β → α → σ}
    {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar)
    (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    let F (b : β) : PolyExpr α → σ :=
      PolyExpr.rec (fconst b) (fvar b) (fun _ _ hp hq => fadd b (hp, hq))
        (fun _ _ hp hq => fmul b (hp, hq))
    Primrec₂ F := by
  intro F
  have hmain := Primrec.nat_strong_rec (fun b n => (decodeExpr (α := α) n).map (F b))
    (primrec_rec_step hc hv ha hm) fun b n => by
      rw [List.length_map, List.length_range, decodeExpr]
      have hget (j : ℕ) (hj : j < n) :
          ((List.range n).map (fun k => (decodeExpr (α := α) k).map (F b)))[j]?.bind id =
            (decodeExpr (α := α) j).map (F b) := by simp [hj]
      by_cases h0 : n % 4 = 0
      · simp [h0, Option.map_map, Function.comp_def, F]
      · by_cases h1 : n % 4 = 1
        · simp [h1, Option.map_map, Function.comp_def, F]
        · have hl1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hl2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          split_ifs with h2
          · dsimp only
            simp only [h2, ↓reduceIte, hget _ hl1, hget _ hl2]
            cases decodeExpr (α := α) (n / 4).unpair.1 <;>
              cases decodeExpr (α := α) (n / 4).unpair.2 <;> simp [F]
          · dsimp only
            simp only [h2, ↓reduceIte, hget _ hl1, hget _ hl2]
            cases decodeExpr (α := α) (n / 4).unpair.1 <;>
              cases decodeExpr (α := α) (n / 4).unpair.2 <;> simp [h0, h1, F]
  exact Primrec₂.option_some_iff.1 <|
    (hmain.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).to₂.of_eq fun b e => by
      change (decodeExpr (encodeExpr e)).map (F b) = some (F b e)
      simp [decodeExpr_encodeExpr]

/-- Mapping variables along a primitive-recursive function is primitive recursive on `PolyExpr`. -/
theorem primrec_map [Primcodable α] [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (map f) := by
  have h := primrec_rec (α := α) (β := Unit) (σ := PolyExpr β)
    (primrec_const.comp Primrec.snd).to₂
    (primrec_var.comp (hf.comp Primrec.snd)).to₂
    (primrec_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (primrec_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (h.comp (Primrec.const ()) .id).of_eq fun e => by
    induction e with
    | const c => rfl
    | var i => rfl
    | add p q hp hq => exact congrArg₂ add hp hq
    | mul p q hp hq => exact congrArg₂ mul hp hq

/-- Evaluation of polynomial expressions is primitive recursive in the assignment (when evaluating
variables is primitive recursive) and the expression. -/
theorem primrec_eval [Primcodable α] [Primcodable β] {v : β → α → ℤ} (hv : Primrec₂ v) :
    Primrec₂ fun (b : β) (e : PolyExpr α) => e.eval (v b) := by
  have h := primrec_rec (α := α) (β := β) (σ := ℤ)
    Primrec.snd.to₂
    hv
    (Primrec.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun b e => by
    induction e with
    | const c => rfl
    | var i => rfl
    | add p q hp hq => exact congrArg₂ (· + ·) hp hq
    | mul p q hp hq => exact congrArg₂ (· * ·) hp hq

/-- Evaluating a `PolyExpr (Fin n)` at an integer tuple is primitive recursive. -/
theorem primrec_eval_fin (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℤ) (e : PolyExpr (Fin n)) => e.eval x :=
  primrec_eval Primrec.fin_app

/-- Evaluating a `PolyExpr (Fin n)` at a natural tuple (cast to `ℤ`) is primitive recursive. -/
theorem primrec_eval_fin_nat (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℕ) (e : PolyExpr (Fin n)) => e.eval (Nat.cast ∘ x) :=
  primrec_eval (Primrec.int_natCast.comp Primrec.fin_app)

/-- Evaluating a `PolyExpr (Fin n ⊕ ℕ)` at a tuple of `n` free integer variables and a list of
integer witnesses (defaulting to `0` past the end of the list) is primitive recursive. -/
theorem primrec_eval_sum_fin_list (n : ℕ) :
    Primrec₂ fun (p : (Fin n → ℤ) × List ℤ) (e : PolyExpr (Fin n ⊕ ℕ)) =>
      e.eval (Sum.elim p.1 fun j => p.2.getD j 0) :=
  primrec_eval <|
    Primrec₂.sumElim
      (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).to₂

end Primcodable

section Normalize

variable [LinearOrder α]

/-- Insert a variable into a sorted monomial list, preserving non-decreasing order. -/
private def insertVar (a : α) : List α → List α
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertVar a l

private theorem insertVar_perm (a : α) (l : List α) : (insertVar a l).Perm (a :: l) := by
  induction l with
  | nil => simp [insertVar]
  | cons b l ih =>
    unfold insertVar
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b l)

private theorem insertVar_pairwise (a : α) {l : List α} (hl : l.Pairwise (· ≤ ·)) :
    (insertVar a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertVar]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 hl
    unfold insertVar
    split_ifs with h
    · exact List.pairwise_cons.2 ⟨fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h
        · exact h.trans (hb c hc), List.pairwise_cons.2 ⟨hb, hl⟩⟩
    · refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih hl⟩
      rcases List.mem_cons.1 ((insertVar_perm a l).subset hc) with rfl | hc
      · exact le_of_not_ge h
      · exact hb c hc

/-- Merge two sorted monomial lists into one sorted monomial list. -/
private def mergeMono (m₁ m₂ : List α) : List α :=
  m₁.foldr insertVar m₂

private theorem mergeMono_perm (m₁ m₂ : List α) : (mergeMono m₁ m₂).Perm (m₁ ++ m₂) := by
  induction m₁ with
  | nil => simp [mergeMono]
  | cons a m₁ ih =>
    exact (insertVar_perm a (mergeMono m₁ m₂)).trans (ih.cons a)

private theorem mergeMono_pairwise (m₁ : List α) {m₂ : List α} (h₂ : m₂.Pairwise (· ≤ ·)) :
    (mergeMono m₁ m₂).Pairwise (· ≤ ·) := by
  induction m₁ with
  | nil => exact h₂
  | cons a m₁ ih => exact insertVar_pairwise a ih

/-- Convert a list of variables into its exponent `Finsupp`. -/
private noncomputable def monoToFinsupp (m : List α) : α →₀ ℕ :=
  (m.map (Finsupp.single · 1)).sum

omit [LinearOrder α] in
private theorem monoToFinsupp_nil : monoToFinsupp ([] : List α) = 0 := rfl

omit [LinearOrder α] in
private theorem monoToFinsupp_cons (a : α) (m : List α) :
    monoToFinsupp (a :: m) = Finsupp.single a 1 + monoToFinsupp m := rfl

omit [LinearOrder α] in
private theorem monoToFinsupp_append (m₁ m₂ : List α) :
    monoToFinsupp (m₁ ++ m₂) = monoToFinsupp m₁ + monoToFinsupp m₂ := by
  induction m₁ with
  | nil => simp [monoToFinsupp_nil]
  | cons a m₁ ih => simp [monoToFinsupp_cons, ih, add_assoc]

private theorem monoToFinsupp_apply (m : List α) (a : α) :
    monoToFinsupp m a = m.count a := by
  induction m with
  | nil => simp [monoToFinsupp_nil]
  | cons b m ih =>
    rw [monoToFinsupp_cons, add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : b = a
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

private theorem monoToFinsupp_of_perm {m₁ m₂ : List α} (h : m₁.Perm m₂) :
    monoToFinsupp m₁ = monoToFinsupp m₂ := by
  ext a
  simp [monoToFinsupp_apply, h.count_eq]

private theorem monoToFinsupp_inj_of_pairwise {m₁ m₂ : List α}
    (h₁ : m₁.Pairwise (· ≤ ·)) (h₂ : m₂.Pairwise (· ≤ ·))
    (he : monoToFinsupp m₁ = monoToFinsupp m₂) : m₁ = m₂ :=
  (List.perm_iff_count.2 fun a => by
    simpa [monoToFinsupp_apply] using congrArg (fun f : α →₀ ℕ => f a) he).eq_of_pairwise' h₁ h₂

private theorem monoToFinsupp_mergeMono (m₁ m₂ : List α) :
    monoToFinsupp (mergeMono m₁ m₂) = monoToFinsupp m₁ + monoToFinsupp m₂ := by
  rw [monoToFinsupp_of_perm (mergeMono_perm m₁ m₂), monoToFinsupp_append]

/-- Insert a term `(c, m)` into a canonical list of terms, combining equal monomials and dropping
zero coefficients. -/
private def insertTerm (t : ℤ × List α) : List (ℤ × List α) → List (ℤ × List α)
  | [] => if t.1 = 0 then [] else [t]
  | s :: l =>
    if t.1 = 0 then s :: l
    else if t.2 < s.2 then t :: s :: l
    else if t.2 = s.2 then
      if t.1 + s.1 = 0 then l else (t.1 + s.1, s.2) :: l
    else s :: insertTerm t l

private def IsCanonical (l : List (ℤ × List α)) : Prop :=
  l.Pairwise (fun t₁ t₂ => t₁.2 < t₂.2) ∧ ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (· ≤ ·)

private noncomputable def evalTerms (l : List (ℤ × List α)) : MvPolynomial α ℤ :=
  (l.map fun t => MvPolynomial.monomial (monoToFinsupp t.2) t.1).sum

private theorem evalTerms_insertTerm (t : ℤ × List α) (l : List (ℤ × List α)) :
    evalTerms (insertTerm t l) =
      MvPolynomial.monomial (monoToFinsupp t.2) t.1 + evalTerms l := by
  induction l with
  | nil =>
    unfold insertTerm
    split_ifs with h <;> simp [evalTerms, h]
  | cons s l ih =>
    unfold insertTerm
    split_ifs with h0 hlt heq hsum
    · simp [h0]
    · simp [evalTerms]
    · simp only [evalTerms, List.map_cons, List.sum_cons, ← add_assoc, heq]
      rw [← _root_.map_add, hsum, map_zero, zero_add]
    · simp only [evalTerms, List.map_cons, List.sum_cons, ← add_assoc, heq]
      rw [← _root_.map_add]
    · simp only [evalTerms, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; abel

private theorem snd_mem_insertTerm_subset {t : ℤ × List α} {l : List (ℤ × List α)}
    {v : ℤ × List α} (hv : v ∈ insertTerm t l) : v.2 = t.2 ∨ v ∈ l := by
  induction l with
  | nil =>
    unfold insertTerm at hv
    split_ifs at hv <;> simp_all
  | cons r l ih =>
    unfold insertTerm at hv
    split_ifs at hv with h0 hlt heq hsum
    · exact Or.inr hv
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr hv
    · exact Or.inr (List.mem_cons_of_mem _ hv)
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl heq.symm
      · exact Or.inr (List.mem_cons_of_mem _ hv)
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr (List.mem_cons_self ..)
      · exact (ih hv).imp_right (List.mem_cons_of_mem _)

private theorem isCanonical_insertTerm {t : ℤ × List α} (ht : t.2.Pairwise (· ≤ ·))
    {l : List (ℤ × List α)} (hl : IsCanonical l) : IsCanonical (insertTerm t l) := by
  induction l with
  | nil =>
    unfold insertTerm
    split_ifs with h
    · exact ⟨.nil, by simp⟩
    · exact ⟨List.pairwise_singleton _ _, by simpa [h] using ht⟩
  | cons s l ih =>
    obtain ⟨hpair, hmem⟩ := hl
    obtain ⟨hslt, hpair'⟩ := List.pairwise_cons.1 hpair
    have hs := hmem s (List.mem_cons_self ..)
    have hmem' : ∀ u ∈ l, u.1 ≠ 0 ∧ u.2.Pairwise (· ≤ ·) :=
      fun u hu => hmem u (List.mem_cons_of_mem _ hu)
    unfold insertTerm
    split_ifs with h0 hlt heq hsum
    · exact ⟨hpair, hmem⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun u hu => ?_, hpair⟩, ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hlt
        · exact hlt.trans (hslt u hu)
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨h0, ht⟩
        · exact hmem u hu
    · exact ⟨hpair', hmem'⟩
    · refine ⟨List.pairwise_cons.2 ⟨hslt, hpair'⟩, ?_⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨hsum, hs.2⟩
      · exact hmem' u hu
    · have hih := ih ⟨hpair', hmem'⟩
      have hsgt : s.2 < t.2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      refine ⟨List.pairwise_cons.2 ⟨fun u hu => ?_, hih.1⟩, ?_⟩
      · rcases snd_mem_insertTerm_subset hu with heq' | hu
        · rw [heq']; exact hsgt
        · exact hslt u hu
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hs
        · exact hih.2 u hu

private def addTerms (l₁ l₂ : List (ℤ × List α)) : List (ℤ × List α) :=
  l₁.foldr insertTerm l₂

private theorem evalTerms_addTerms (l₁ l₂ : List (ℤ × List α)) :
    evalTerms (addTerms l₁ l₂) = evalTerms l₁ + evalTerms l₂ := by
  induction l₁ with
  | nil => simp [addTerms, evalTerms]
  | cons t l₁ ih =>
    simp only [addTerms, List.foldr_cons, evalTerms_insertTerm]
    rw [show l₁.foldr insertTerm l₂ = addTerms l₁ l₂ from rfl, ih]
    simp only [evalTerms, List.map_cons, List.sum_cons, add_assoc]

private theorem isCanonical_addTerms {l₁ l₂ : List (ℤ × List α)}
    (h₁ : ∀ t ∈ l₁, t.2.Pairwise (· ≤ ·)) (h₂ : IsCanonical l₂) :
    IsCanonical (addTerms l₁ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons t l₁ ih =>
    exact isCanonical_insertTerm (h₁ t (List.mem_cons_self ..))
      (ih fun u hu => h₁ u (List.mem_cons_of_mem _ hu))

private def mulTerms (l₁ l₂ : List (ℤ × List α)) : List (ℤ × List α) :=
  l₁.foldr (fun t₁ acc =>
    l₂.foldr (fun t₂ acc' => insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc') acc) []

private theorem evalTerms_mulTerms (l₁ l₂ : List (ℤ × List α)) :
    evalTerms (mulTerms l₁ l₂) = evalTerms l₁ * evalTerms l₂ := by
  have inner (t₁ : ℤ × List α) (l : List (ℤ × List α)) (acc : List (ℤ × List α)) :
      evalTerms (l.foldr (fun t₂ acc' =>
        insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc') acc) =
      MvPolynomial.monomial (monoToFinsupp t₁.2) t₁.1 * evalTerms l + evalTerms acc := by
    induction l with
    | nil => simp [evalTerms]
    | cons t₂ l ih =>
      simp only [List.foldr_cons, evalTerms_insertTerm, ih]
      simp only [evalTerms, List.map_cons, List.sum_cons, monoToFinsupp_mergeMono,
        mul_add, MvPolynomial.monomial_mul_monomial]
      abel_nf
  induction l₁ with
  | nil => simp [mulTerms, evalTerms]
  | cons t₁ l₁ ih =>
    have hmul : l₁.foldr (fun t₁ acc => l₂.foldr
        (fun t₂ acc' => insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc') acc) [] =
        mulTerms l₁ l₂ := rfl
    rw [mulTerms, List.foldr_cons, inner, hmul, ih]
    simp only [evalTerms, List.map_cons, List.sum_cons, add_mul]

private theorem isCanonical_mulTerms {l₁ l₂ : List (ℤ × List α)}
    (h₁ : IsCanonical l₁) (h₂ : IsCanonical l₂) : IsCanonical (mulTerms l₁ l₂) := by
  have inner (t₁ : ℤ × List α) (ht₁ : t₁.2.Pairwise (· ≤ ·))
      (l : List (ℤ × List α)) (hl : ∀ t ∈ l, t.2.Pairwise (· ≤ ·))
      (acc : List (ℤ × List α)) (hacc : IsCanonical acc) :
      IsCanonical (l.foldr (fun t₂ acc' =>
        insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc') acc) := by
    induction l with
    | nil => exact hacc
    | cons t₂ l ih =>
      exact isCanonical_insertTerm (mergeMono_pairwise t₁.2 (hl t₂ (List.mem_cons_self ..)))
        (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
  have aux (l : List (ℤ × List α)) (hl : ∀ t₁ ∈ l, t₁.2.Pairwise (· ≤ ·)) :
      IsCanonical (mulTerms l l₂) := by
    induction l with
    | nil => exact ⟨.nil, by simp [mulTerms]⟩
    | cons t₁ l ih =>
      exact inner t₁ (hl t₁ (List.mem_cons_self ..)) l₂ (fun u hu => (h₂.2 u hu).2) _
        (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
  exact aux l₁ fun t₁ ht₁ => (h₁.2 t₁ ht₁).2

private def toTerms : PolyExpr α → List (ℤ × List α)
  | const c => if c = 0 then [] else [(c, [])]
  | var i => [(1, [i])]
  | add p q => addTerms (toTerms p) (toTerms q)
  | mul p q => mulTerms (toTerms p) (toTerms q)

private theorem evalTerms_toTerms (e : PolyExpr α) :
    evalTerms (toTerms e) = e.toMvPolynomial := by
  induction e with
  | const c =>
    unfold toTerms
    split_ifs with h <;> simp [evalTerms, monoToFinsupp_nil, h]
  | var i => simp [toTerms, evalTerms, monoToFinsupp_cons, monoToFinsupp_nil, MvPolynomial.X]
  | add p q hp hq => simp [toTerms, evalTerms_addTerms, hp, hq]
  | mul p q hp hq => simp [toTerms, evalTerms_mulTerms, hp, hq]

private theorem isCanonical_toTerms (e : PolyExpr α) : IsCanonical (toTerms e) := by
  induction e with
  | const c =>
    unfold toTerms
    split_ifs with h
    · exact ⟨.nil, by simp⟩
    · exact ⟨List.pairwise_singleton _ _, by simp [h]⟩
  | var i => exact ⟨List.pairwise_singleton _ _, by simp [toTerms]⟩
  | add p q hp hq => exact isCanonical_addTerms (fun t ht => (hp.2 t ht).2) hq
  | mul p q hp hq => exact isCanonical_mulTerms hp hq

private theorem coeff_evalTerms_of_canonical {l : List (ℤ × List α)} (hl : IsCanonical l)
    (d : α →₀ ℕ) :
    (evalTerms l).coeff d =
      match l.find? (fun t => decide (monoToFinsupp t.2 = d)) with
      | some t => t.1
      | none => 0 := by
  classical
  induction l with
  | nil => simp [evalTerms]
  | cons s l ih =>
    obtain ⟨hpair, hmem⟩ := hl
    obtain ⟨hslt, hpair'⟩ := List.pairwise_cons.1 hpair
    have hs := hmem s (List.mem_cons_self ..)
    have hmem' : ∀ u ∈ l, u.1 ≠ 0 ∧ u.2.Pairwise (· ≤ ·) :=
      fun u hu => hmem u (List.mem_cons_of_mem _ hu)
    rw [evalTerms, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_monomial, List.find?_cons]
    by_cases hd : monoToFinsupp s.2 = d
    · have hnone : l.find? (fun t => decide (monoToFinsupp t.2 = d)) = none := by
        rw [List.find?_eq_none]
        intro u hu
        simp only [decide_eq_true_eq]
        intro heq
        have := monoToFinsupp_inj_of_pairwise hs.2 (hmem' u hu).2 (hd.trans heq.symm)
        exact ne_of_lt (hslt u hu) this
      have hih := ih ⟨hpair', hmem'⟩
      rw [hnone] at hih
      rw [show (List.map (fun t => MvPolynomial.monomial (monoToFinsupp t.2) t.1) l).sum.coeff d =
        (evalTerms l).coeff d from rfl, hih, add_zero]
      simp [hd]
    · have hih := ih ⟨hpair', hmem'⟩
      rw [show (List.map (fun t => MvPolynomial.monomial (monoToFinsupp t.2) t.1) l).sum.coeff d =
        (evalTerms l).coeff d from rfl, hih]
      simp [hd, Ne.symm hd]

private theorem eq_of_pairwise_lt_snd_mem_iff {a b : List (ℤ × List α)}
    (ha : a.Pairwise (fun x y => x.2 < y.2)) (hb : b.Pairwise (fun x y => x.2 < y.2))
    (hsub : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons y b => exact nomatch (hsub y).2 (List.mem_cons_self ..)
  | cons x a ih =>
    cases b with
    | nil => exact nomatch (hsub x).1 (List.mem_cons_self ..)
    | cons y b =>
      obtain ⟨hx, ha'⟩ := List.pairwise_cons.1 ha
      obtain ⟨hy, hb'⟩ := List.pairwise_cons.1 hb
      have hxy : x = y := by
        rcases List.mem_cons.1 ((hsub x).1 (List.mem_cons_self ..)) with rfl | hxb
        · rfl
        · rcases List.mem_cons.1 ((hsub y).2 (List.mem_cons_self ..)) with rfl | hya
          · rfl
          · exact (lt_asymm (hx y hya) (hy x hxb)).elim
      subst hxy
      congr 1
      refine ih ha' hb' fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · rcases List.mem_cons.1 ((hsub z).1 (List.mem_cons_of_mem _ hz)) with rfl | hzb
        · exact (lt_irrefl _ (hx z hz)).elim
        · exact hzb
      · rcases List.mem_cons.1 ((hsub z).2 (List.mem_cons_of_mem _ hz)) with rfl | hza
        · exact (lt_irrefl _ (hy z hz)).elim
        · exact hza

private theorem mem_of_isCanonical_of_evalTerms_eq {l l' : List (ℤ × List α)}
    (hl : IsCanonical l) (hl' : IsCanonical l') (h : evalTerms l = evalTerms l')
    {t : ℤ × List α} (ht : t ∈ l) : t ∈ l' := by
  classical
  have hc1 : (evalTerms l).coeff (monoToFinsupp t.2) = t.1 := by
    rw [coeff_evalTerms_of_canonical hl]
    cases hf : l.find? (fun u => decide (monoToFinsupp u.2 = monoToFinsupp t.2)) with
    | none =>
      have := (List.find?_eq_none.1 hf) t ht
      simp at this
    | some u =>
      have hu := List.mem_of_find?_eq_some hf
      have heq := of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1
      have hm := monoToFinsupp_inj_of_pairwise (hl.2 u hu).2 (hl.2 t ht).2 heq
      have : u = t := by
        by_contra hne
        rcases List.mem_iff_getElem.1 hu with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.1 ht with ⟨j, hj, rfl⟩
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact ne_of_lt (List.pairwise_iff_getElem.1 hl.1 i j hi hj hij) hm
        · exact hne rfl
        · exact ne_of_gt (List.pairwise_iff_getElem.1 hl.1 j i hj hi hij) hm
      simp [this]
  rw [h, coeff_evalTerms_of_canonical hl'] at hc1
  cases hf : l'.find? (fun u => decide (monoToFinsupp u.2 = monoToFinsupp t.2)) with
  | none =>
    rw [hf] at hc1
    exact ((hl.2 t ht).1 hc1.symm).elim
  | some u =>
    rw [hf] at hc1
    have hu := List.mem_of_find?_eq_some hf
    have heq := of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1
    have hm := monoToFinsupp_inj_of_pairwise (hl'.2 u hu).2 (hl.2 t ht).2 heq
    exact Prod.ext hc1 hm ▸ hu

private theorem eq_of_isCanonical_of_evalTerms_eq {l₁ l₂ : List (ℤ × List α)}
    (h₁ : IsCanonical l₁) (h₂ : IsCanonical l₂) (he : evalTerms l₁ = evalTerms l₂) : l₁ = l₂ :=
  eq_of_pairwise_lt_snd_mem_iff h₁.1 h₂.1 fun _ =>
    ⟨mem_of_isCanonical_of_evalTerms_eq h₁ h₂ he, mem_of_isCanonical_of_evalTerms_eq h₂ h₁ he.symm⟩

private def ofMono (m : List α) : PolyExpr α :=
  m.foldr (fun a acc => mul (var a) acc) (const 1)

omit [LinearOrder α] in
private theorem toMvPolynomial_ofMono (m : List α) :
    (ofMono m).toMvPolynomial = MvPolynomial.monomial (monoToFinsupp m) 1 := by
  induction m with
  | nil => simp [ofMono, monoToFinsupp_nil]
  | cons a m ih =>
    simp only [ofMono, List.foldr_cons, toMvPolynomial_mul, toMvPolynomial_var]
    rw [show m.foldr (fun a acc => mul (var a) acc) (const 1) = ofMono m from rfl, ih,
      monoToFinsupp_cons, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

omit [LinearOrder α] in
private theorem ofMono_injective : Function.Injective (ofMono (α := α)) := by
  intro m₁ m₂ h
  induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons b m₂ => simp [ofMono] at h
  | cons a m₁ ih =>
    cases m₂ with
    | nil => simp [ofMono] at h
    | cons b m₂ =>
      simp only [ofMono, List.foldr_cons, mul.injEq, var.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

private def ofTerms (l : List (ℤ × List α)) : PolyExpr α :=
  l.foldr (fun t acc => add (mul (const t.1) (ofMono t.2)) acc) (const 0)

omit [LinearOrder α] in
private theorem toMvPolynomial_ofTerms (l : List (ℤ × List α)) :
    (ofTerms l).toMvPolynomial = evalTerms l := by
  induction l with
  | nil => simp [ofTerms, evalTerms]
  | cons t l ih =>
    simp only [ofTerms, List.foldr_cons, toMvPolynomial_add, toMvPolynomial_mul,
      toMvPolynomial_const]
    rw [show l.foldr (fun t acc => add (mul (const t.1) (ofMono t.2)) acc) (const 0) =
      ofTerms l from rfl, ih, toMvPolynomial_ofMono, MvPolynomial.C_mul_monomial, mul_one]
    simp only [evalTerms, List.map_cons, List.sum_cons]

omit [LinearOrder α] in
private theorem ofTerms_injective : Function.Injective (ofTerms (α := α)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons s l₂ => simp [ofTerms] at h
  | cons t l₁ ih =>
    cases l₂ with
    | nil => simp [ofTerms] at h
    | cons s l₂ =>
      simp only [ofTerms, List.foldr_cons, add.injEq, mul.injEq, const.injEq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 (ofMono_injective h.1.2)) (ih h.2)

/-- Recursively normalize a polynomial expression into a canonical sorted sum of monomials,
combining like terms and dropping zero terms. -/
def normalize (e : PolyExpr α) : PolyExpr α :=
  ofTerms (toTerms e)

/-- Normalization preserves the decoded multivariate integer polynomial. -/
@[simp]
theorem toMvPolynomial_normalize (e : PolyExpr α) :
    e.normalize.toMvPolynomial = e.toMvPolynomial := by
  rw [normalize, toMvPolynomial_ofTerms, evalTerms_toTerms]

/-- Normalization preserves integer evaluation. -/
@[simp]
theorem eval_normalize (v : α → ℤ) (e : PolyExpr α) : e.normalize.eval v = e.eval v := by
  rw [eval_eq_mvPolynomial_eval, eval_eq_mvPolynomial_eval, toMvPolynomial_normalize]

/-- Normalization preserves the decoded `Poly α`. -/
@[simp]
theorem toPoly_normalize (e : PolyExpr α) : e.normalize.toPoly = e.toPoly := by
  rw [toPoly_eq, toPoly_eq, toMvPolynomial_normalize]

/-- Two expressions have the same normal form if and only if they denote the same multivariate
integer polynomial. -/
theorem normalize_eq_iff (e₁ e₂ : PolyExpr α) :
    e₁.normalize = e₂.normalize ↔ e₁.toMvPolynomial = e₂.toMvPolynomial := by
  constructor
  · intro h
    rw [← toMvPolynomial_normalize e₁, ← toMvPolynomial_normalize e₂, h]
  · intro h
    have he : evalTerms (toTerms e₁) = evalTerms (toTerms e₂) := by
      rwa [evalTerms_toTerms, evalTerms_toTerms]
    exact congrArg ofTerms (eq_of_isCanonical_of_evalTerms_eq
      (isCanonical_toTerms e₁) (isCanonical_toTerms e₂) he)

/-- Normalization is idempotent. -/
@[simp]
theorem normalize_normalize (e : PolyExpr α) : e.normalize.normalize = e.normalize :=
  (normalize_eq_iff _ _).2 (toMvPolynomial_normalize e)

private theorem primrec₂_insertVar [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec₂ (insertVar (α := α)) := by
  have hle : PrimrecRel ((· ≤ ·) : α → α → Prop) :=
    (PrimrecPred.of_eq (hlt.or Primrec.eq) fun p => le_iff_lt_or_eq.symm).primrecRel
  refine (Primrec.list_rec Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
    (Primrec.ite (hle.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂).to₂.of_eq ?_
  intro a l
  induction l with
  | nil => rfl
  | cons b l ih => simp [insertVar, ih]

private theorem primrec₂_insertTerm [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec₂ (insertTerm (α := α)) := by
  have hmlt : PrimrecRel ((· < ·) : List α → List α → Prop) := PrimrecRel.list_lt hlt
  have ht : Primrec fun p : ((ℤ × List α) × List (ℤ × List α)) ×
      (ℤ × List α) × List (ℤ × List α) × List (ℤ × List α) => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hs : Primrec fun p : ((ℤ × List α) × List (ℤ × List α)) ×
      (ℤ × List α) × List (ℤ × List α) × List (ℤ × List α) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hl : Primrec fun p : ((ℤ × List α) × List (ℤ × List α)) ×
      (ℤ × List α) × List (ℤ × List α) × List (ℤ × List α) => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hih : Primrec fun p : ((ℤ × List α) × List (ℤ × List α)) ×
      (ℤ × List α) × List (ℤ × List α) × List (ℤ × List α) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsum := Primrec.int_add.comp (Primrec.fst.comp ht) (Primrec.fst.comp hs)
  have hstep :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp ht) (Primrec.const 0))
      (Primrec.list_cons.comp hs hl)
      (Primrec.ite (hmlt.comp (Primrec.snd.comp ht) (Primrec.snd.comp hs))
        (Primrec.list_cons.comp ht (Primrec.list_cons.comp hs hl))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp ht) (Primrec.snd.comp hs))
          (Primrec.ite (Primrec.eq.comp hsum (Primrec.const 0)) hl
            (Primrec.list_cons.comp (Primrec.pair hsum (Primrec.snd.comp hs)) hl))
          (Primrec.list_cons.comp hs hih)))
  have hnil : Primrec fun t : ℤ × List α => if t.1 = 0 then [] else [t] :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp .id (Primrec.const []))
  refine (Primrec.list_rec Primrec.snd (hnil.comp Primrec.fst) hstep.to₂).to₂.of_eq ?_
  intro t l
  induction l with
  | nil => rfl
  | cons s l ih => simp [insertTerm, ih]

private theorem primrec₂_mulTerms [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec₂ (mulTerms (α := α)) := by
  have hinsV := primrec₂_insertVar hlt
  have hmerge : Primrec₂ (mergeMono (α := α)) :=
    (Primrec.list_foldr Primrec.fst Primrec.snd
      (hinsV.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have hinsT := primrec₂_insertTerm hlt
  have hinner : Primrec₂ fun (p : (ℤ × List α) × List (ℤ × List α)) (acc : List (ℤ × List α)) =>
      p.2.foldr (fun t₂ acc' => insertTerm (p.1.1 * t₂.1, mergeMono p.1.2 t₂.2) acc') acc :=
    (Primrec.list_foldr (Primrec.snd.comp Primrec.fst) Primrec.snd
      (hinsT.comp
        (Primrec.pair
          (Primrec.int_mul.comp
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (hmerge.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact (Primrec.list_foldr Primrec.fst (Primrec.const [])
    (hinner.comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private theorem primrec_toTerms [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec (toTerms (α := α)) := by
  have hinsT := primrec₂_insertTerm hlt
  have haddT : Primrec₂ (addTerms (α := α)) :=
    (Primrec.list_foldr Primrec.fst Primrec.snd
      (hinsT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have hmulT := primrec₂_mulTerms hlt
  have h := primrec_rec (α := α) (β := Unit) (σ := List (ℤ × List α))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const []))
        (Primrec.const []))).to₂
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
      (Primrec.const [])).to₂
    (haddT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (hmulT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (h.comp (Primrec.const ()) .id).of_eq fun e => by
    induction e with
    | const c => rfl
    | var i => rfl
    | add p q hp hq => exact congrArg₂ addTerms hp hq
    | mul p q hp hq => exact congrArg₂ mulTerms hp hq

/-- Recursive canonical normalization is primitive recursive when `<` on `α` is. -/
theorem primrec_normalize [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec (normalize (α := α)) := by
  have hofM : Primrec (ofMono (α := α)) :=
    Primrec.list_foldr .id (Primrec.const (const 1))
      (primrec_mul.comp (primrec_var.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hofT : Primrec (ofTerms (α := α)) :=
    Primrec.list_foldr .id (Primrec.const (const 0))
      (primrec_add.comp
        (primrec_mul.comp (primrec_const.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (hofM.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)).to₂
  exact hofT.comp (primrec_toTerms hlt)

end Normalize

section NormalizeSum

variable [LinearOrder α] [LinearOrder β]

/-- Canonical normalization on a sum variable type `α ⊕ β`, using the lexicographic sum order so
that the free (`Sum.inl`) and witness (`Sum.inr`) variable blocks remain separated and ordered. -/
def normalizeSum (e : PolyExpr (α ⊕ β)) : PolyExpr (α ⊕ β) :=
  (e.map toLex).normalize.map ofLex

@[simp]
theorem toMvPolynomial_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.toMvPolynomial = e.toMvPolynomial := by
  simp only [normalizeSum, toMvPolynomial_map, toMvPolynomial_normalize,
    MvPolynomial.rename_rename, Function.comp_def, ofLex_toLex]
  exact congrArg (· e.toMvPolynomial) MvPolynomial.rename_id

@[simp]
theorem eval_normalizeSum (v : α ⊕ β → ℤ) (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.eval v = e.eval v := by
  rw [eval_eq_mvPolynomial_eval, eval_eq_mvPolynomial_eval, toMvPolynomial_normalizeSum]

@[simp]
theorem toPoly_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.toPoly = e.toPoly := by
  rw [toPoly_eq, toPoly_eq, toMvPolynomial_normalizeSum]

theorem normalizeSum_eq_iff (e₁ e₂ : PolyExpr (α ⊕ β)) :
    e₁.normalizeSum = e₂.normalizeSum ↔ e₁.toMvPolynomial = e₂.toMvPolynomial := by
  constructor
  · intro h
    rw [← toMvPolynomial_normalizeSum e₁, ← toMvPolynomial_normalizeSum e₂, h]
  · intro h
    have hlex : (e₁.map toLex).toMvPolynomial = (e₂.map toLex).toMvPolynomial := by
      simp [h]
    exact congrArg (map ofLex) ((normalize_eq_iff _ _).2 hlex)

@[simp]
theorem normalizeSum_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.normalizeSum = e.normalizeSum :=
  (normalizeSum_eq_iff _ _).2 (toMvPolynomial_normalizeSum e)

/-- `normalizeSum` is primitive recursive when the orders on `α` and `β` are. -/
theorem primrec_normalizeSum [Primcodable α] [Primcodable β]
    (hα : PrimrecRel ((· < ·) : α → α → Prop))
    (hβ : PrimrecRel ((· < ·) : β → β → Prop)) :
    Primrec (normalizeSum (α := α) (β := β)) := by
  let eLex : (α ⊕ₗ β) ≃ (α ⊕ β) := ⟨ofLex, toLex, fun _ => rfl, fun _ => rfl⟩
  let : Primcodable (α ⊕ₗ β) := Primcodable.ofEquiv (α ⊕ β) eLex
  have htoLex : Primrec (toLex : α ⊕ β → α ⊕ₗ β) := Primrec.of_equiv_symm (e := eLex)
  have hofLex : Primrec (ofLex : α ⊕ₗ β → α ⊕ β) := Primrec.of_equiv (e := eLex)
  have hsumLt : PrimrecRel ((· < ·) : α ⊕ₗ β → α ⊕ₗ β → Prop) := by
    have h1 : Primrec fun p : α × (α ⊕ β) =>
        Sum.elim (fun a' => decide (p.1 < a')) (fun _ => true) p.2 :=
      Primrec.sumCasesOn Primrec.snd
        (hα.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (Primrec.const true).to₂
    have h2 : Primrec fun p : β × (α ⊕ β) =>
        Sum.elim (fun _ => false) (fun b' => decide (p.1 < b')) p.2 :=
      Primrec.sumCasesOn Primrec.snd
        (Primrec.const false).to₂
        (hβ.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    have hbool : Primrec fun p : (α ⊕ β) × (α ⊕ β) =>
        Sum.elim
          (fun a => Sum.elim (fun a' => decide (a < a')) (fun _ => true) p.2)
          (fun b => Sum.elim (fun _ => false) (fun b' => decide (b < b')) p.2) p.1 :=
      Primrec.sumCasesOn Primrec.fst
        (h1.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
        (h2.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
    refine (Primrec.eq.comp (hbool.comp (Primrec.pair (hofLex.comp Primrec.fst)
      (hofLex.comp Primrec.snd))) (Primrec.const true)).primrecRel.of_eq fun x y => ?_
    -- `α ⊕ₗ β` orders elements by `Sum.Lex (· < ·) (· < ·)` on `ofLex`.
    rw [show (x < y) ↔ Sum.Lex (· < ·) (· < ·) (ofLex x) (ofLex y) from Iff.rfl]
    rcases ofLex x with a | b <;> rcases ofLex y with a' | b' <;> simp
  exact (primrec_map hofLex).comp ((primrec_normalize hsumLt).comp (primrec_map htoLex))

end NormalizeSum

end PolyExpr

end TauCeti
