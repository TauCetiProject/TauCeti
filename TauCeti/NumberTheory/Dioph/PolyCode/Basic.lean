/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.List
public import TauCeti.Computability.Primrec.Basic
public import TauCeti.NumberTheory.Dioph.MvPolynomial
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.List

/-!
# Effective syntax for integer multivariate polynomials

A bare `Poly α` from Mathlib carries only a propositional polynomiality certificate (`IsPoly`),
so neither its classical `MvPolynomial` representative nor `Poly.induction` into `Prop` supplies
an executable syntax tree. This file introduces an inductive syntax `TauCeti.PolyCode α` for
integer-coefficient polynomials with constructors for integer constants, variables, addition, and
multiplication, together with:

* decoding to `MvPolynomial α ℤ` (`PolyCode.toMvPolynomial`) and `Poly α` (`PolyCode.toPoly`), and
  an executable evaluator `PolyCode.eval` (plus `PolyCode.evalNat` on natural assignments) that
  agrees identically with `MvPolynomial.eval` while retaining signed integer coefficients;
* classical existence theorems `PolyCode.exists_toMvPolynomial_eq` and
  `PolyCode.exists_toPoly_eq` (explicitly `Prop`-valued, not a computable reification from `Poly`);
* `Encodable` and `Primcodable` instances for `PolyCode α`, a general primitive-recursive fold
  principle `PolyCode.primrec_fold`, and primitive recursiveness of mapping, substitution, and
  evaluation (typed on `Fin n` / `Fin n ⊕ Fin m` and list-based on `ℕ ⊕ ℕ`).

Recursive normalization preserving decoded polynomials, evaluation, and variable order lives in
`TauCeti.NumberTheory.Dioph.PolyCode.Normalize`.

## Main definitions

* `TauCeti.PolyCode`: inductive syntax tree for multivariate integer polynomials.
* `TauCeti.PolyCode.toMvPolynomial`, `TauCeti.PolyCode.toPoly`: semantic decoding.
* `TauCeti.PolyCode.eval`, `TauCeti.PolyCode.evalNat`: executable evaluators.
* `TauCeti.PolyCode.evalList`, `TauCeti.PolyCode.evalNatList`: uniform evaluators on
  `PolyCode (ℕ ⊕ ℕ)` taking lists of free and witness values.

## Main results

* `TauCeti.PolyCode.eval_eq_mvPolynomial_eval`, `TauCeti.PolyCode.toPoly_apply`: agreement
  between executable evaluation and decoded polynomial semantics.
* `TauCeti.PolyCode.primrec_fold`: structural recursion on `PolyCode α` is primitive recursive.
* `TauCeti.PolyCode.primrec_evalList`, `TauCeti.PolyCode.primrec_evalNatList`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8,
  pp. 260–264.
-/

public section

open Encodable

namespace TauCeti

/-- Inductive syntax tree for integer-coefficient multivariate polynomials in variables `α`. -/
inductive PolyCode (α : Type*) where
  /-- An integer constant. -/
  | const : ℤ → PolyCode α
  /-- A variable. -/
  | var : α → PolyCode α
  /-- Sum of two polynomial codes. -/
  | add : PolyCode α → PolyCode α → PolyCode α
  /-- Product of two polynomial codes. -/
  | mul : PolyCode α → PolyCode α → PolyCode α
  deriving DecidableEq

namespace PolyCode

section Syntax

variable {α β σ : Type*}

/-- Negation of a polynomial code. -/
def neg (c : PolyCode α) : PolyCode α := .mul (.const (-1)) c

/-- Difference of two polynomial codes. -/
def sub (c₁ c₂ : PolyCode α) : PolyCode α := .add c₁ (.neg c₂)

/-- Structural recursion on `PolyCode α`. -/
def fold (fconst : ℤ → σ) (fvar : α → σ) (fadd : σ → σ → σ) (fmul : σ → σ → σ) :
    PolyCode α → σ
  | .const z => fconst z
  | .var a => fvar a
  | .add p q => fadd (fold fconst fvar fadd fmul p) (fold fconst fvar fadd fmul q)
  | .mul p q => fmul (fold fconst fvar fadd fmul p) (fold fconst fvar fadd fmul q)

@[simp]
theorem fold_const (fconst : ℤ → σ) (fvar : α → σ) (fadd fmul : σ → σ → σ) (z : ℤ) :
    (const z).fold fconst fvar fadd fmul = fconst z := (rfl)

@[simp]
theorem fold_var (fconst : ℤ → σ) (fvar : α → σ) (fadd fmul : σ → σ → σ) (a : α) :
    (var a).fold fconst fvar fadd fmul = fvar a := (rfl)

@[simp]
theorem fold_add (fconst : ℤ → σ) (fvar : α → σ) (fadd fmul : σ → σ → σ) (p q : PolyCode α) :
    (add p q).fold fconst fvar fadd fmul =
      fadd (p.fold fconst fvar fadd fmul) (q.fold fconst fvar fadd fmul) := (rfl)

@[simp]
theorem fold_mul (fconst : ℤ → σ) (fvar : α → σ) (fadd fmul : σ → σ → σ) (p q : PolyCode α) :
    (mul p q).fold fconst fvar fadd fmul =
      fmul (p.fold fconst fvar fadd fmul) (q.fold fconst fvar fadd fmul) := (rfl)

/-- Rename variables in a polynomial code. -/
def map (f : α → β) : PolyCode α → PolyCode β :=
  fold const (var ∘ f) add mul

@[simp]
theorem map_const (f : α → β) (z : ℤ) : (const z).map f = const z := (rfl)

@[simp]
theorem map_var (f : α → β) (a : α) : (var a).map f = var (f a) := (rfl)

@[simp]
theorem map_add (f : α → β) (p q : PolyCode α) : (add p q).map f = add (p.map f) (q.map f) := (rfl)

@[simp]
theorem map_mul (f : α → β) (p q : PolyCode α) : (mul p q).map f = mul (p.map f) (q.map f) := (rfl)

@[simp]
theorem map_neg (f : α → β) (c : PolyCode α) : c.neg.map f = (c.map f).neg := (rfl)

@[simp]
theorem map_sub (f : α → β) (p q : PolyCode α) : (p.sub q).map f = (p.map f).sub (q.map f) := (rfl)

/-- Substitute polynomial codes for variables. -/
def subst (f : α → PolyCode β) : PolyCode α → PolyCode β :=
  fold const f add mul

@[simp]
theorem subst_const (f : α → PolyCode β) (z : ℤ) : (const z).subst f = const z := (rfl)

@[simp]
theorem subst_var (f : α → PolyCode β) (a : α) : (var a).subst f = f a := (rfl)

@[simp]
theorem subst_add (f : α → PolyCode β) (p q : PolyCode α) :
    (add p q).subst f = add (p.subst f) (q.subst f) := (rfl)

@[simp]
theorem subst_mul (f : α → PolyCode β) (p q : PolyCode α) :
    (mul p q).subst f = mul (p.subst f) (q.subst f) := (rfl)

/-- The list of variable occurrences in a polynomial code. -/
def vars : PolyCode α → List α
  | .const _ => []
  | .var a => [a]
  | .add p q => p.vars ++ q.vars
  | .mul p q => p.vars ++ q.vars

@[simp]
theorem vars_const (z : ℤ) : (const z : PolyCode α).vars = [] := (rfl)

@[simp]
theorem vars_var (a : α) : (var a).vars = [a] := (rfl)

@[simp]
theorem vars_add (p q : PolyCode α) : (add p q).vars = p.vars ++ q.vars := (rfl)

@[simp]
theorem vars_mul (p q : PolyCode α) : (mul p q).vars = p.vars ++ q.vars := (rfl)

end Syntax

section Semantics

variable {α β : Type*}

/-- Decode a polynomial code into an integer multivariate polynomial. -/
noncomputable def toMvPolynomial : PolyCode α → MvPolynomial α ℤ
  | .const z => MvPolynomial.C z
  | .var a => MvPolynomial.X a
  | .add p q => p.toMvPolynomial + q.toMvPolynomial
  | .mul p q => p.toMvPolynomial * q.toMvPolynomial

@[simp]
theorem toMvPolynomial_const (z : ℤ) :
    (const z : PolyCode α).toMvPolynomial = MvPolynomial.C z := (rfl)

@[simp]
theorem toMvPolynomial_var (a : α) : (var a).toMvPolynomial = MvPolynomial.X a := (rfl)

@[simp]
theorem toMvPolynomial_add (p q : PolyCode α) :
    (add p q).toMvPolynomial = p.toMvPolynomial + q.toMvPolynomial := (rfl)

@[simp]
theorem toMvPolynomial_mul (p q : PolyCode α) :
    (mul p q).toMvPolynomial = p.toMvPolynomial * q.toMvPolynomial := (rfl)

@[simp]
theorem toMvPolynomial_neg (c : PolyCode α) : c.neg.toMvPolynomial = -c.toMvPolynomial := by
  simp [neg]

@[simp]
theorem toMvPolynomial_sub (p q : PolyCode α) :
    (p.sub q).toMvPolynomial = p.toMvPolynomial - q.toMvPolynomial := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem toMvPolynomial_map (f : α → β) (c : PolyCode α) :
    (c.map f).toMvPolynomial = MvPolynomial.rename f c.toMvPolynomial := by
  induction c <;> simp [*]

@[simp]
theorem toMvPolynomial_subst (f : α → PolyCode β) (c : PolyCode α) :
    (c.subst f).toMvPolynomial =
      MvPolynomial.aeval (fun a => (f a).toMvPolynomial) c.toMvPolynomial := by
  induction c <;> simp [*]

/-- Executable evaluator for a polynomial code on an integer assignment. -/
def eval (v : α → ℤ) : PolyCode α → ℤ
  | .const z => z
  | .var a => v a
  | .add p q => p.eval v + q.eval v
  | .mul p q => p.eval v * q.eval v

@[simp]
theorem eval_const (v : α → ℤ) (z : ℤ) : (const z).eval v = z := (rfl)

@[simp]
theorem eval_var (v : α → ℤ) (a : α) : (var a).eval v = v a := (rfl)

@[simp]
theorem eval_add (v : α → ℤ) (p q : PolyCode α) : (add p q).eval v = p.eval v + q.eval v := (rfl)

@[simp]
theorem eval_mul (v : α → ℤ) (p q : PolyCode α) : (mul p q).eval v = p.eval v * q.eval v := (rfl)

@[simp]
theorem eval_neg (v : α → ℤ) (c : PolyCode α) : c.neg.eval v = -c.eval v := by
  simp [neg]

@[simp]
theorem eval_sub (v : α → ℤ) (p q : PolyCode α) : (p.sub q).eval v = p.eval v - q.eval v := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem eval_map (f : α → β) (v : β → ℤ) (c : PolyCode α) :
    (c.map f).eval v = c.eval (v ∘ f) := by
  induction c <;> simp [*]

@[simp]
theorem eval_subst (f : α → PolyCode β) (v : β → ℤ) (c : PolyCode α) :
    (c.subst f).eval v = c.eval (fun a => (f a).eval v) := by
  induction c <;> simp [*]

theorem eval_fold (v : α → ℤ) (c : PolyCode α) :
    c.eval v = c.fold id v (· + ·) (· * ·) := by
  induction c <;> simp [*]

/-- Executable evaluator for a polynomial code on a natural-number assignment, casting inputs to
`ℤ` without truncating subtraction. -/
def evalNat (v : α → ℕ) (c : PolyCode α) : ℤ := c.eval (Nat.cast ∘ v)

@[simp]
theorem evalNat_eq_eval (v : α → ℕ) (c : PolyCode α) :
    c.evalNat v = c.eval (Nat.cast ∘ v) := (rfl)

/-- Executable evaluation agrees identically with `MvPolynomial.eval` on the decoded
polynomial. -/
theorem eval_eq_mvPolynomial_eval (c : PolyCode α) (v : α → ℤ) :
    c.eval v = MvPolynomial.eval v c.toMvPolynomial := by
  induction c <;> simp [*]

/-- Evaluation on natural assignments agrees with `MvPolynomial.eval` on the decoded
polynomial. -/
theorem evalNat_eq_mvPolynomial_eval (c : PolyCode α) (v : α → ℕ) :
    c.evalNat v = MvPolynomial.eval (Nat.cast ∘ v) c.toMvPolynomial :=
  c.eval_eq_mvPolynomial_eval (Nat.cast ∘ v)

/-- Decode a polynomial code into a native `Poly α` function on natural assignments. -/
noncomputable def toPoly (c : PolyCode α) : Poly α :=
  MvPolynomial.toPoly c.toMvPolynomial

/-- `toPoly` evaluates to the same integer as `evalNat` on every natural assignment. -/
@[simp]
theorem toPoly_apply (c : PolyCode α) (v : α → ℕ) : c.toPoly v = c.evalNat v := by
  simp [toPoly, eval_eq_mvPolynomial_eval]

/-- Every integer multivariate polynomial admits a `PolyCode` representative. This is a
classical existence theorem, not a computable extraction procedure. -/
theorem exists_toMvPolynomial_eq (p : MvPolynomial α ℤ) :
    ∃ c : PolyCode α, c.toMvPolynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨const z, rfl⟩
  | add p q hp hq =>
    obtain ⟨cp, rfl⟩ := hp
    obtain ⟨cq, rfl⟩ := hq
    exact ⟨add cp cq, rfl⟩
  | mul_X p a hp =>
    obtain ⟨cp, rfl⟩ := hp
    exact ⟨mul cp (var a), rfl⟩

/-- Every native `Poly α` admits a `PolyCode` representative. Because `Poly α` carries only a
propositional `IsPoly` certificate, this is an existence statement and not a computable map. -/
theorem exists_toPoly_eq (f : Poly α) : ∃ c : PolyCode α, c.toPoly = f := by
  obtain ⟨c, hc⟩ := exists_toMvPolynomial_eq ((MvPolynomial.polyEquiv α).symm f)
  exact ⟨c, by simp [toPoly, hc]⟩

/-- Embed a typed two-block polynomial code `PolyCode (Fin n ⊕ Fin m)` into the uniform syntax
`PolyCode (ℕ ⊕ ℕ)`, preserving the free/witness block distinction. -/
def toNatCode {n m : ℕ} (c : PolyCode (Fin n ⊕ Fin m)) : PolyCode (ℕ ⊕ ℕ) :=
  c.map (Sum.map Fin.val Fin.val)

/-- Evaluate a uniform two-block polynomial code against lists of free and witness integers,
defaulting out-of-range indices to `0`. -/
def evalList (c : PolyCode (ℕ ⊕ ℕ)) (x y : List ℤ) : ℤ :=
  c.eval (Sum.elim (fun i => x.getD i 0) (fun j => y.getD j 0))

/-- Evaluate a uniform two-block polynomial code against lists of free and witness naturals,
defaulting out-of-range indices to `0` and casting entries to `ℤ`. -/
def evalNatList (c : PolyCode (ℕ ⊕ ℕ)) (x y : List ℕ) : ℤ :=
  c.evalList (x.map Nat.cast) (y.map Nat.cast)

theorem evalList_toNatCode_ofFn {n m : ℕ} (c : PolyCode (Fin n ⊕ Fin m))
    (x : Fin n → ℤ) (y : Fin m → ℤ) :
    c.toNatCode.evalList (List.ofFn x) (List.ofFn y) = c.eval (Sum.elim x y) := by
  simp only [toNatCode, evalList, eval_map]
  congr 1
  ext (i | j) <;> simp

theorem evalNatList_toNatCode_ofFn {n m : ℕ} (c : PolyCode (Fin n ⊕ Fin m))
    (x : Fin n → ℕ) (y : Fin m → ℕ) :
    c.toNatCode.evalNatList (List.ofFn x) (List.ofFn y) = c.evalNat (Sum.elim x y) := by
  simp only [evalNatList, List.map_ofFn, evalList_toNatCode_ofFn, evalNat]
  congr 1
  ext (i | j) <;> rfl

end Semantics

section Coding

variable {α : Type*}

/-- Gödel encoding of a `PolyCode α` as a natural number. -/
def encodeCode [Encodable α] : PolyCode α → ℕ
  | .const z => 4 * encode z
  | .var a => 4 * encode a + 1
  | .add p q => 4 * Nat.pair (encodeCode p) (encodeCode q) + 2
  | .mul p q => 4 * Nat.pair (encodeCode p) (encodeCode q) + 3

/-- Decoder inverse to `encodeCode`. -/
def decodeCode [Encodable α] (n : ℕ) : Option (PolyCode α) :=
  let m := n / 4
  if h0 : n % 4 = 0 then (decode (α := ℤ) m).map const
  else if h1 : n % 4 = 1 then (decode (α := α) m).map var
  else
    have hm : m < n := by omega
    have _ : m.unpair.1 < n := (Nat.unpair_left_le m).trans_lt hm
    have _ : m.unpair.2 < n := (Nat.unpair_right_le m).trans_lt hm
    if n % 4 = 2 then
      (decodeCode m.unpair.1).bind fun p => (decodeCode m.unpair.2).map fun q => add p q
    else
      (decodeCode m.unpair.1).bind fun p => (decodeCode m.unpair.2).map fun q => mul p q
termination_by n

/-- Decoding the Gödel code of a `PolyCode` recovers the code itself. -/
theorem decodeCode_encodeCode [Encodable α] :
    ∀ c : PolyCode α, decodeCode (encodeCode c) = some c
  | .const z => by
    rw [encodeCode, decodeCode]
    have hmod : (4 * encode z) % 4 = 0 := by omega
    have hm : (4 * encode z) / 4 = encode z := by omega
    simp only [hmod, ↓reduceDIte, hm, encodek, Option.map_some]
  | .var a => by
    rw [encodeCode, decodeCode]
    have hmod : (4 * encode a + 1) % 4 = 1 := by omega
    have hm : (4 * encode a + 1) / 4 = encode a := by omega
    simp only [hmod, one_ne_zero, ↓reduceDIte, hm, encodek, Option.map_some]
  | .add p q => by
    rw [encodeCode, decodeCode]
    have hmod : (4 * Nat.pair (encodeCode p) (encodeCode q) + 2) % 4 = 2 := by omega
    have hm : (4 * Nat.pair (encodeCode p) (encodeCode q) + 2) / 4 =
        Nat.pair (encodeCode p) (encodeCode q) := by omega
    simp [hmod, hm, decodeCode_encodeCode p, decodeCode_encodeCode q]
  | .mul p q => by
    rw [encodeCode, decodeCode]
    have hmod : (4 * Nat.pair (encodeCode p) (encodeCode q) + 3) % 4 = 3 := by omega
    have hm : (4 * Nat.pair (encodeCode p) (encodeCode q) + 3) / 4 =
        Nat.pair (encodeCode p) (encodeCode q) := by omega
    simp [hmod, hm, decodeCode_encodeCode p, decodeCode_encodeCode q]

instance [Encodable α] : Encodable (PolyCode α) where
  encode := encodeCode
  decode := decodeCode
  encodek := decodeCode_encodeCode

private theorem encode_eq_encodeCode [Encodable α] (c : PolyCode α) :
    encode c = encodeCode c := (rfl)

private theorem decode_eq_decodeCode [Encodable α] (n : ℕ) :
    decode (α := PolyCode α) n = decodeCode n := (rfl)

private theorem primrec_decodeCode_bin {β σ : Type*}
    [Primcodable β] [Primcodable σ] {fop : β → σ × σ → σ} (hop : Primrec₂ fop) :
    Primrec fun q : β × List (Option σ) =>
      (q.2[(q.2.length / 4).unpair.1]?.bind id).bind fun p =>
        (q.2[(q.2.length / 4).unpair.2]?.bind id).map fun r => fop q.1 (p, r) :=
  have hm' : Primrec fun q : β × List (Option σ) => q.2.length / 4 :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have hl1 : Primrec fun q : β × List (Option σ) => q.2[(q.2.length / 4).unpair.1]?.bind id :=
    Primrec.list_getElem?_bind_id.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hm'))
  have hl2 : Primrec fun q : β × List (Option σ) => q.2[(q.2.length / 4).unpair.2]?.bind id :=
    Primrec.list_getElem?_bind_id.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hm'))
  Primrec.option_bind hl1 <|
    (Primrec.option_map (hl2.comp Primrec.fst) <|
      (hop.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂

private theorem primrec_decodeCode_fold_step {β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fvar : β → α → σ} {fadd fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar) (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    Primrec₂ fun (b : β) (L : List (Option σ)) =>
      some (let n := L.length
        let m := n / 4
        let k := n % 4
        if k = 0 then (decode (α := ℤ) m).map (fconst b)
        else if k = 1 then (decode (α := α) m).map (fvar b)
        else if k = 2 then
          (L[m.unpair.1]?.bind id).bind fun p =>
            (L[m.unpair.2]?.bind id).map fun q => fadd b (p, q)
        else
          (L[m.unpair.1]?.bind id).bind fun p =>
            (L[m.unpair.2]?.bind id).map fun q => fmul b (p, q)) := by
  have hm' : Primrec fun q : β × List (Option σ) => q.2.length / 4 :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have hk' : Primrec fun q : β × List (Option σ) => q.2.length % 4 :=
    Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)
  have h0 := Primrec.option_map (Primrec.decode.comp hm')
    (hc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have h1 := Primrec.option_map (Primrec.decode.comp hm')
    (hv.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.option_some.comp <|
    Primrec.ite (Primrec.eq.comp hk' (Primrec.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp hk' (Primrec.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp hk' (Primrec.const 2))
      (primrec_decodeCode_bin ha) (primrec_decodeCode_bin hm)).to₂

private theorem primrec_decodeCode_fold {β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fvar : β → α → σ} {fadd fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar) (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    Primrec₂ fun (b : β) (n : ℕ) => (decodeCode (α := α) n).map fun c =>
      c.fold (fconst b) (fvar b) (fun x y => fadd b (x, y)) (fun x y => fmul b (x, y)) :=
  Primrec.nat_strong_rec _ (primrec_decodeCode_fold_step hc hv ha hm) fun b n => by
    simp only [Option.some.injEq, List.length_map, List.length_range]
    set m := n / 4
    have hk : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hk with h | h | h | h
    · rw [decodeCode]; simp [h, m]
    · rw [decodeCode]
      simp only [h, m, ↓reduceDIte]
      cases decode (α := α) (n / 4) <;> simp
    · have hmn : m < n := by omega
      have h1 : m.unpair.1 < n := (Nat.unpair_left_le m).trans_lt hmn
      have h2 : m.unpair.2 < n := (Nat.unpair_right_le m).trans_lt hmn
      rw [decodeCode]
      simp only [h, m, ↓reduceIte, ↓reduceDIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        List.getElem?_map, List.getElem?_range h1, List.getElem?_range h2,
        Option.map_some, Option.bind_some, Option.map_bind]
      cases decodeCode (α := α) m.unpair.1 <;> cases decodeCode (α := α) m.unpair.2 <;> simp
    · have hmn : m < n := by omega
      have h1 : m.unpair.1 < n := (Nat.unpair_left_le m).trans_lt hmn
      have h2 : m.unpair.2 < n := (Nat.unpair_right_le m).trans_lt hmn
      rw [decodeCode]
      simp only [h, m, ↓reduceIte, ↓reduceDIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        List.getElem?_map, List.getElem?_range h1, List.getElem?_range h2,
        Option.map_some, Option.bind_some]
      cases decodeCode (α := α) m.unpair.1 <;> cases decodeCode (α := α) m.unpair.2 <;> simp

instance [Primcodable α] : Primcodable (PolyCode α) where
  prim := by
    have h := primrec_decodeCode_fold (α := α) (β := Unit)
      (fconst := fun _ z => 4 * encode z)
      (fvar := fun _ a => 4 * encode a + 1)
      (fadd := fun _ p => 4 * Nat.pair p.1 p.2 + 2)
      (fmul := fun _ p => 4 * Nat.pair p.1 p.2 + 3)
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.encode.comp Primrec.snd)).to₂
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.encode.comp Primrec.snd))).to₂
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 2)).to₂
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 3)).to₂
    refine Primrec.nat_iff.1 <|
      (Primrec.encode_iff.2 (h.comp (Primrec.const ()) Primrec.id)).of_eq fun n => ?_
    simp only [decode_eq_decodeCode, id_eq]
    cases decodeCode (α := α) n with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Encodable.encode_some, Encodable.encode_nat,
        encode_eq_encodeCode]
      congr 1
      induction c with
      | const z => simp only [fold_const, encodeCode]
      | var a => simp only [fold_var, encodeCode]
      | add p q hp hq => simp only [fold_add, encodeCode, hp, hq]
      | mul p q hp hq => simp only [fold_mul, encodeCode, hp, hq]

/-- **Primitive-recursive structural recursion on `PolyCode α`.** Any fold with
primitive-recursive constructor cases is primitive recursive, uniformly in a parameter `b`. -/
theorem primrec_fold {β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fvar : β → α → σ} {fadd fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar) (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    Primrec₂ fun (b : β) (c : PolyCode α) =>
      c.fold (fconst b) (fvar b) (fun x y => fadd b (x, y)) (fun x y => fmul b (x, y)) :=
  Primrec.option_some_iff.1 <|
    ((primrec_decodeCode_fold hc hv ha hm).comp Primrec.fst
      (Primrec.encode.comp Primrec.snd)).of_eq fun p => by
      simp only [encode_eq_encodeCode, decodeCode_encodeCode, Option.map_some]

/-- Constructing a constant polynomial code is primitive recursive. -/
theorem primrec_const [Primcodable α] : Primrec (const : ℤ → PolyCode α) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode).of_eq fun _ => by
      rw [encode_eq_encodeCode, encodeCode]

/-- Constructing a variable polynomial code is primitive recursive. -/
theorem primrec_var [Primcodable α] : Primrec (var : α → PolyCode α) :=
  Primrec.encode_iff.1 <|
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)).of_eq fun _ => by
      rw [encode_eq_encodeCode, encodeCode]

/-- Adding two polynomial codes is primitive recursive. -/
theorem primrec₂_add [Primcodable α] : Primrec₂ (add : PolyCode α → PolyCode α → PolyCode α) :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 2)).to₂.of_eq fun _ _ => by
      simp only [encode_eq_encodeCode, encodeCode]

/-- Multiplying two polynomial codes is primitive recursive. -/
theorem primrec₂_mul [Primcodable α] : Primrec₂ (mul : PolyCode α → PolyCode α → PolyCode α) :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3)).to₂.of_eq fun _ _ => by
      simp only [encode_eq_encodeCode, encodeCode]

/-- Negating a polynomial code is primitive recursive. -/
theorem primrec_neg [Primcodable α] : Primrec (neg : PolyCode α → PolyCode α) :=
  primrec₂_mul.comp (Primrec.const (const (-1))) Primrec.id

/-- Subtracting two polynomial codes is primitive recursive. -/
theorem primrec₂_sub [Primcodable α] : Primrec₂ (sub : PolyCode α → PolyCode α → PolyCode α) :=
  (primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)).to₂

/-- Renaming variables along a primitive-recursive map is primitive recursive on `PolyCode`. -/
theorem primrec_map {β : Type*} [Primcodable α] [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (map f) :=
  ((primrec_fold (β := Unit)
    (primrec_const.comp Primrec.snd).to₂
    (primrec_var.comp (hf.comp Primrec.snd)).to₂
    (primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).comp
    (Primrec.const ()) Primrec.id).of_eq fun c => by
    induction c with
    | const z => simp
    | var a => simp
    | add p q hp hq =>
      simp only [fold_add, map_add, id_eq] at hp hq ⊢
      exact congrArg₂ add hp hq
    | mul p q hp hq =>
      simp only [fold_mul, map_mul, id_eq] at hp hq ⊢
      exact congrArg₂ mul hp hq

/-- Substituting along a primitive-recursive map `α → PolyCode β` is primitive recursive. -/
theorem primrec_subst {β : Type*} [Primcodable α] [Primcodable β]
    {f : α → PolyCode β} (hf : Primrec f) : Primrec (subst f) :=
  ((primrec_fold (β := Unit)
    (primrec_const.comp Primrec.snd).to₂
    (hf.comp Primrec.snd).to₂
    (primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).comp
    (Primrec.const ()) Primrec.id).of_eq fun c => by
    induction c with
    | const z => simp
    | var a => simp
    | add p q hp hq =>
      simp only [fold_add, subst_add, id_eq] at hp hq ⊢
      exact congrArg₂ add hp hq
    | mul p q hp hq =>
      simp only [fold_mul, subst_mul, id_eq] at hp hq ⊢
      exact congrArg₂ mul hp hq

/-- Evaluating a `PolyCode (Fin n)` on an integer tuple is primitive recursive. -/
theorem primrec_eval_fin {n : ℕ} :
    Primrec₂ fun (v : Fin n → ℤ) (c : PolyCode (Fin n)) => c.eval v :=
  (primrec_fold (β := Fin n → ℤ) Primrec.snd.to₂ Primrec.fin_app
    (Primrec₂.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (Primrec₂.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun v c => (c.eval_fold v).symm

/-- Evaluating a `PolyCode (Fin n ⊕ Fin m)` on a pair of integer tuples is primitive recursive. -/
theorem primrec_eval_sum_fin {n m : ℕ} :
    Primrec fun p : PolyCode (Fin n ⊕ Fin m) × (Fin n → ℤ) × (Fin m → ℤ) =>
      p.1.eval (Sum.elim p.2.1 p.2.2) :=
  have hvar : Primrec₂ fun (v : (Fin n → ℤ) × (Fin m → ℤ)) (a : Fin n ⊕ Fin m) =>
      Sum.elim v.1 v.2 a :=
    Primrec₂.sumElim (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  ((primrec_fold (β := (Fin n → ℤ) × (Fin m → ℤ)) Primrec.snd.to₂ hvar
    (Primrec₂.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (Primrec₂.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).comp
    Primrec.snd Primrec.fst).of_eq fun ⟨c, x, y⟩ => (c.eval_fold (Sum.elim x y)).symm

/-- Evaluating a uniform two-block polynomial code on lists of integers is primitive recursive. -/
theorem primrec_evalList :
    Primrec fun p : PolyCode (ℕ ⊕ ℕ) × List ℤ × List ℤ => p.1.evalList p.2.1 p.2.2 :=
  have hget : Primrec₂ fun (l : List ℤ) (i : ℕ) => l.getD i 0 :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const (0 : ℤ))).to₂.of_eq fun _ _ =>
      List.getD_eq_getElem?_getD.symm
  have hvar : Primrec₂ fun (v : List ℤ × List ℤ) (a : ℕ ⊕ ℕ) =>
      Sum.elim (fun i => v.1.getD i 0) (fun j => v.2.getD j 0) a :=
    Primrec₂.sumElim (hget.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hget.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  ((primrec_fold (β := List ℤ × List ℤ) Primrec.snd.to₂ hvar
    (Primrec₂.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (Primrec₂.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).comp
    Primrec.snd Primrec.fst).of_eq fun ⟨c, _, _⟩ => (c.eval_fold _).symm

/-- Evaluating a uniform two-block polynomial code on lists of natural numbers is primitive
recursive. -/
theorem primrec_evalNatList :
    Primrec fun p : PolyCode (ℕ ⊕ ℕ) × List ℕ × List ℕ => p.1.evalNatList p.2.1 p.2.2 :=
  have hmap : Primrec fun l : List ℕ => l.map (Nat.cast : ℕ → ℤ) :=
    Primrec.list_map Primrec.id (Primrec.int_natCast.comp Primrec.snd).to₂
  primrec_evalList.comp <|
    Primrec.pair Primrec.fst (Primrec.pair (hmap.comp (Primrec.fst.comp Primrec.snd))
      (hmap.comp (Primrec.snd.comp Primrec.snd)))

end Coding

end PolyCode

end TauCeti
