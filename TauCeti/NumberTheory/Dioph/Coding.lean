/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import TauCeti.Computability.Primrec.Int
public import TauCeti.Computability.Primrec.List
public import TauCeti.NumberTheory.Dioph.MvPolynomial
import TauCeti.Computability.Primrec.Basic

/-!
# Effective coding of integer polynomials

Mathlib's `Poly α` is a subtype of functions `(α → ℕ) → ℤ` carrying a propositional polynomiality
certificate, so a bare `Poly` supplies no syntactic tree for computable algorithms. This file
provides a finite, primitive-recursively encoded syntax `TauCeti.PolyExpr α` for integer
polynomials in variables `α`, with signed integer coefficients, constants, variables, addition and
multiplication (and derived negation and subtraction).

For any `Encodable α`, `PolyExpr α` carries an `Encodable` instance with explicit constructor
equations and round-trip/decoding characterizations. For any `Primcodable α`, `PolyExpr α` carries
a `Primcodable` instance whose constructors and structural recursion (`Primrec₂.polyExpr_rec`)
are primitive recursive. Consequently:

* evaluation `PolyExpr.eval` agrees with `MvPolynomial.eval` on integer assignments `α → ℤ` and
  with `Poly` evaluation on natural assignments `α → ℕ` (cast to `ℤ`), and is primitive recursive
  whenever variable evaluation is (`Primrec₂.polyExpr_eval`);
* canonical normalization `PolyExpr.normalize` (and `PolyExpr.normalizeSum` on `α ⊕ β`, keeping
  free and witness variable blocks separated) preserves evaluation and the decoded `MvPolynomial`,
  is idempotent, identifies two expressions exactly when they denote the same multivariate integer
  polynomial, and is primitive recursive when `α` (and `β`) carry a `LinearOrder` whose strict
  order `<` is primitive recursive (`Primrec.polyExpr_normalize`,
  `Primrec.polyExpr_normalizeSum`).

Every `MvPolynomial α ℤ` and every `Poly α` admits a `PolyExpr α` representative by classical
existence (`MvPolynomial.exists_polyExpr`, `Poly.exists_polyExpr`); no computable reification from
a bare `Poly` is asserted.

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

@[simp]
theorem toPoly_map (f : α → β) (e : PolyExpr α) : (e.map f).toPoly = e.toPoly.map f := by
  rw [toPoly_eq, toPoly_eq, toMvPolynomial_map, MvPolynomial.toPoly_rename]

/-- Evaluation of `e.toPoly` at a natural assignment equals `e.eval` at its integer casts. -/
@[simp]
theorem toPoly_apply (e : PolyExpr α) (x : α → ℕ) :
    e.toPoly x = e.eval (Nat.cast ∘ x) := by
  rw [toPoly_eq, MvPolynomial.toPoly_apply, eval_eq_mvPolynomial_eval]

/-- Every multivariate integer polynomial is represented by some syntactic expression. This is an
existence statement, not a computable reification algorithm. -/
theorem _root_.MvPolynomial.exists_polyExpr (p : MvPolynomial α ℤ) :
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
theorem _root_.Poly.exists_polyExpr (f : Poly α) : ∃ e : PolyExpr α, e.toPoly = f := by
  obtain ⟨e, he⟩ := ((MvPolynomial.polyEquiv α).symm f).exists_polyExpr
  exact ⟨e, by rw [toPoly_eq, he, MvPolynomial.toPoly_polyEquiv_symm]⟩

section Encodable

/-- Encode a polynomial expression as a natural number using tag mod 4 and `Nat.pair`. -/
def encodeExpr [Encodable α] : PolyExpr α → ℕ
  | const c => 4 * encode c
  | var i => 4 * encode i + 1
  | add p q => 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 2
  | mul p q => 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 3

@[simp] theorem encodeExpr_const [Encodable α] (c : ℤ) :
    encodeExpr (const c : PolyExpr α) = 4 * encode c := (rfl)
@[simp] theorem encodeExpr_var [Encodable α] (i : α) :
    encodeExpr (var i) = 4 * encode i + 1 := (rfl)
@[simp] theorem encodeExpr_add [Encodable α] (p q : PolyExpr α) :
    encodeExpr (add p q) = 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 2 := (rfl)
@[simp] theorem encodeExpr_mul [Encodable α] (p q : PolyExpr α) :
    encodeExpr (mul p q) = 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 3 := (rfl)

/-- Decode a natural number into a `PolyExpr α`, returning `none` for invalid codes. -/
def decodeExpr [Encodable α] (n : ℕ) : Option (PolyExpr α) :=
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

/-- Decoding an encoded polynomial expression recovers the expression. -/
@[simp]
theorem decodeExpr_encodeExpr [Encodable α] (e : PolyExpr α) :
    decodeExpr (encodeExpr e) = some e := by
  induction e with
  | const c =>
    rw [decodeExpr]
    have h0 : encodeExpr (const c : PolyExpr α) % 4 = 0 := by simp
    have hd : encodeExpr (const c : PolyExpr α) / 4 = encode c := by simp
    simp only [h0, ↓reduceDIte, hd, decode₂_encode, Option.map_some]
  | var i =>
    rw [decodeExpr]
    have h1 : encodeExpr (var i) % 4 = 1 := by simp
    have hd : encodeExpr (var i) / 4 = encode i := by simp; omega
    simp only [h1, one_ne_zero, ↓reduceDIte, hd, decode₂_encode, Option.map_some]
  | add p q hp hq =>
    rw [decodeExpr]
    have h2 : encodeExpr (add p q) % 4 = 2 := by simp
    have hd : encodeExpr (add p q) / 4 = Nat.pair (encodeExpr p) (encodeExpr q) := by
      simp; omega
    simp only [h2, hd, ↓reduceDIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Nat.unpair_pair, hp, hq, Option.bind_some, Option.map_some]
  | mul p q hp hq =>
    rw [decodeExpr]
    have h3 : encodeExpr (mul p q) % 4 = 3 := by simp
    have hd : encodeExpr (mul p q) / 4 = Nat.pair (encodeExpr p) (encodeExpr q) := by
      simp; omega
    simp only [h3, hd, ↓reduceDIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      (by decide : (3 : ℕ) ≠ 2), ↓reduceIte, Nat.unpair_pair, hp, hq, Option.bind_some,
      Option.map_some]

private theorem encodeExpr_of_decodeExpr [Encodable α] (n : ℕ) :
    ∀ {e : PolyExpr α}, decodeExpr n = some e → encodeExpr e = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e h
    rw [decodeExpr] at h
    by_cases h0 : n % 4 = 0
    · simp only [h0, ↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have := decode₂_eq_some.1 hc
      simp only [encodeExpr_const]; omega
    · by_cases h1 : n % 4 = 1
      · simp only [h1, one_ne_zero, ↓reduceDIte, Option.map_eq_some_iff] at h
        obtain ⟨i, hi, rfl⟩ := h
        have := decode₂_eq_some.1 hi
        simp only [encodeExpr_var]; omega
      · have hlt1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have hlt2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        simp only [h0, h1, ↓reduceDIte] at h
        split_ifs at h with h2 <;>
        · rw [Option.bind_eq_some_iff] at h
          obtain ⟨p, hp, hq⟩ := h
          rw [Option.map_eq_some_iff] at hq
          obtain ⟨q, hq, rfl⟩ := hq
          have he1 := ih _ hlt1 hp
          have he2 := ih _ hlt2 hq
          simp only [encodeExpr_add, encodeExpr_mul, he1, he2, Nat.pair_unpair]; omega

/-- A code decodes to `some e` if and only if it equals `encodeExpr e`. -/
theorem decodeExpr_eq_some_iff [Encodable α] {n : ℕ} {e : PolyExpr α} :
    decodeExpr n = some e ↔ encodeExpr e = n :=
  ⟨encodeExpr_of_decodeExpr n, fun h => h ▸ decodeExpr_encodeExpr e⟩

/-- `PolyExpr α` inherits an encoding from any `Encodable α`. -/
instance instEncodable [Encodable α] : Encodable (PolyExpr α) where
  encode := encodeExpr
  decode := decodeExpr
  encodek := decodeExpr_encodeExpr

/-- The `Encodable.encode` function of `PolyExpr α` is `encodeExpr`. -/
theorem encode_eq_encodeExpr [Encodable α] : (encode : PolyExpr α → ℕ) = encodeExpr := (rfl)

/-- The `Encodable.decode` function of `PolyExpr α` is `decodeExpr`. -/
theorem decode_eq_decodeExpr [Encodable α] : (decode : ℕ → Option (PolyExpr α)) = decodeExpr :=
  (rfl)

end Encodable

section Primcodable

private theorem primrec₂_rec_step {σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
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

private theorem primrec₂_decodeExpr_map_rec {σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fvar : β → α → σ}
    {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar)
    (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    let F (b : β) : PolyExpr α → σ :=
      PolyExpr.rec (fconst b) (fvar b) (fun _ _ hp hq => fadd b (hp, hq))
        (fun _ _ hp hq => fmul b (hp, hq))
    Primrec₂ fun (b : β) (n : ℕ) => (decodeExpr (α := α) n).map (F b) := by
  intro F
  exact Primrec.nat_strong_rec (fun b n => (decodeExpr (α := α) n).map (F b))
    (primrec₂_rec_step hc hv ha hm) fun b n => by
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

private theorem primrec_decodeExpr_isSome [Primcodable α] :
    Primrec fun n : ℕ => (decodeExpr (α := α) n).isSome := by
  have hunit := primrec₂_decodeExpr_map_rec (α := α) (β := Unit) (σ := Unit)
    (Primrec.const ()).to₂ (Primrec.const ()).to₂ (Primrec.const ()).to₂ (Primrec.const ()).to₂
  exact (Primrec.option_isSome.comp (hunit.comp (Primrec.const ()) .id)).of_eq fun n => by
    simp [Option.isSome_map]

/-- `PolyExpr α` inherits a primitive-recursive encoding from any `Primcodable α`. -/
instance instPrimcodable [Primcodable α] : Primcodable (PolyExpr α) :=
  { toEncodable := instEncodable
    prim := Primrec.nat_iff.1 <| by
      have h := Primrec.cond (primrec_decodeExpr_isSome (α := α))
        (Primrec.succ.comp .id) (Primrec.const 0)
      refine h.of_eq fun n => ?_
      rw [decode_eq_decodeExpr]
      cases hd : decodeExpr (α := α) n with
      | none => simp
      | some e =>
        simp only [Option.isSome_some, Bool.cond_true, encode_some, Nat.succ_eq_add_one]
        exact congrArg (· + 1) (encodeExpr_of_decodeExpr n hd).symm }

/-- `PolyExpr.const` is primitive recursive. -/
theorem primrec_const [Primcodable α] : Primrec (const (α := α)) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode).of_eq fun _ => rfl

/-- `PolyExpr.var` is primitive recursive. -/
theorem primrec_var [Primcodable α] : Primrec (var (α := α)) :=
  Primrec.encode_iff.1 <|
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)).of_eq fun _ => rfl

/-- `PolyExpr.add` is primitive recursive. -/
theorem primrec₂_add [Primcodable α] : Primrec₂ (add (α := α)) :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 2)).to₂.of_eq fun _ _ => rfl

/-- `PolyExpr.mul` is primitive recursive. -/
theorem primrec₂_mul [Primcodable α] : Primrec₂ (mul (α := α)) :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3)).to₂.of_eq fun _ _ => rfl

/-- `PolyExpr.neg` is primitive recursive. -/
theorem primrec_neg [Primcodable α] : Primrec (neg (α := α)) :=
  primrec₂_mul.comp (Primrec.const (const (-1))) .id

/-- `PolyExpr.sub` is primitive recursive. -/
theorem primrec₂_sub [Primcodable α] : Primrec₂ (sub (α := α)) :=
  (primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)).to₂

/-- Structural recursion on `PolyExpr α`, with a parameter `b : β`, is primitive recursive
whenever `f` satisfies primitive-recursive equations on all four constructors. -/
theorem _root_.Primrec₂.polyExpr_rec {σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : β → PolyExpr α → σ}
    {fconst : β → ℤ → σ} {fvar : β → α → σ}
    {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar)
    (ha : Primrec₂ fadd) (hm : Primrec₂ fmul)
    (hconst : ∀ b c, f b (const c) = fconst b c)
    (hvar : ∀ b i, f b (var i) = fvar b i)
    (hadd : ∀ b p q, f b (add p q) = fadd b (f b p, f b q))
    (hmul : ∀ b p q, f b (mul p q) = fmul b (f b p, f b q)) :
    Primrec₂ f :=
  Primrec.map_decode_iff.1 <|
    (primrec₂_decodeExpr_map_rec hc hv ha hm).of_eq fun b n => by
      rw [PolyExpr.decode_eq_decodeExpr]
      congr 1
      funext e
      induction e with
      | const c => exact (hconst b c).symm
      | var i => exact (hvar b i).symm
      | add p q hp hq => rw [hadd, ← hp, ← hq]
      | mul p q hp hq => rw [hmul, ← hp, ← hq]

/-- Mapping variables along a primitive-recursive function is primitive recursive on `PolyExpr`. -/
theorem _root_.Primrec.polyExpr_map [Primcodable α] [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (map f) :=
  (Primrec₂.polyExpr_rec (α := α) (β := Unit) (σ := PolyExpr β)
    (f := fun _ => map f)
    (primrec_const.comp Primrec.snd).to₂
    (primrec_var.comp (hf.comp Primrec.snd)).to₂
    (primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).comp
    (Primrec.const ()) .id

/-- Evaluation of polynomial expressions is primitive recursive in the assignment (when evaluating
variables is primitive recursive) and the expression. -/
theorem _root_.Primrec₂.polyExpr_eval [Primcodable α] [Primcodable β] {v : β → α → ℤ}
    (hv : Primrec₂ v) :
    Primrec₂ fun (b : β) (e : PolyExpr α) => e.eval (v b) :=
  Primrec₂.polyExpr_rec (α := α) (β := β) (σ := ℤ)
    Primrec.snd.to₂
    hv
    (Primrec.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Evaluating a `PolyExpr (Fin n)` at an integer tuple is primitive recursive. -/
theorem primrec₂_eval_fin (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℤ) (e : PolyExpr (Fin n)) => e.eval x :=
  Primrec.fin_app.polyExpr_eval

/-- Evaluating a `PolyExpr (Fin n)` at a natural tuple (cast to `ℤ`) is primitive recursive. -/
theorem primrec₂_eval_fin_nat (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℕ) (e : PolyExpr (Fin n)) => e.eval (Nat.cast ∘ x) :=
  Primrec₂.polyExpr_eval (Primrec.int_natCast.comp Primrec.fin_app)

/-- Evaluating a `PolyExpr (Fin n ⊕ ℕ)` at a tuple of `n` free integer variables and a list of
integer witnesses (defaulting to `0` past the end of the list) is primitive recursive. -/
theorem primrec₂_eval_sum_fin_list (n : ℕ) :
    Primrec₂ fun (p : (Fin n → ℤ) × List ℤ) (e : PolyExpr (Fin n ⊕ ℕ)) =>
      e.eval (Sum.elim p.1 fun j => p.2.getD j 0) :=
  (Primrec₂.sumElim
    (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).polyExpr_eval

end Primcodable

section Normalize

variable [LinearOrder α]

/-- Merge two sorted monomial lists into one sorted monomial list. -/
private def mergeMono (m₁ m₂ : List α) : List α :=
  m₁.foldr (List.orderedInsert (· ≤ ·)) m₂

private theorem mergeMono_perm (m₁ m₂ : List α) : (mergeMono m₁ m₂).Perm (m₁ ++ m₂) := by
  induction m₁ with
  | nil => simp [mergeMono]
  | cons a m₁ ih =>
    exact (List.perm_orderedInsert (· ≤ ·) a (mergeMono m₁ m₂)).trans (ih.cons a)

private theorem mergeMono_pairwise (m₁ : List α) {m₂ : List α} (h₂ : m₂.Pairwise (· ≤ ·)) :
    (mergeMono m₁ m₂).Pairwise (· ≤ ·) := by
  induction m₁ with
  | nil => exact h₂
  | cons a m₁ ih => exact ih.orderedInsert a _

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
  (l.map fun t => MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1).sum

private theorem evalTerms_nil : evalTerms ([] : List (ℤ × List α)) = 0 := by
  simp [evalTerms]

private theorem evalTerms_cons (t : ℤ × List α) (l : List (ℤ × List α)) :
    evalTerms (t :: l) =
      MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1 + evalTerms l := by
  simp [evalTerms]

private theorem evalTerms_insertTerm (t : ℤ × List α) (l : List (ℤ × List α)) :
    evalTerms (insertTerm t l) =
      MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1 + evalTerms l := by
  induction l with
  | nil =>
    unfold insertTerm
    split_ifs with h <;> simp [evalTerms_nil, evalTerms_cons, h]
  | cons s l ih =>
    unfold insertTerm
    split_ifs with h0 hlt heq hsum
    · simp [h0]
    · simp [evalTerms_cons]
    · simp only [evalTerms_cons, ← add_assoc, heq]
      rw [← _root_.map_add, hsum, map_zero, zero_add]
    · simp only [evalTerms_cons, ← add_assoc, heq]
      rw [← _root_.map_add]
    · simp only [evalTerms_cons, ih]
      abel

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

private theorem addTerms_nil (l₂ : List (ℤ × List α)) : addTerms [] l₂ = l₂ := rfl

private theorem addTerms_cons (t : ℤ × List α) (l₁ l₂ : List (ℤ × List α)) :
    addTerms (t :: l₁) l₂ = insertTerm t (addTerms l₁ l₂) := rfl

private theorem evalTerms_addTerms (l₁ l₂ : List (ℤ × List α)) :
    evalTerms (addTerms l₁ l₂) = evalTerms l₁ + evalTerms l₂ := by
  induction l₁ with
  | nil => simp [addTerms_nil, evalTerms_nil]
  | cons t l₁ ih =>
    rw [addTerms_cons, evalTerms_insertTerm, ih, evalTerms_cons, add_assoc]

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

private theorem mulTerms_nil (l₂ : List (ℤ × List α)) : mulTerms [] l₂ = [] := rfl

private theorem mulTerms_cons (t₁ : ℤ × List α) (l₁ l₂ : List (ℤ × List α)) :
    mulTerms (t₁ :: l₁) l₂ =
      l₂.foldr (fun t₂ acc' => insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc')
        (mulTerms l₁ l₂) := rfl

private theorem evalTerms_mulTerms (l₁ l₂ : List (ℤ × List α)) :
    evalTerms (mulTerms l₁ l₂) = evalTerms l₁ * evalTerms l₂ := by
  have inner (t₁ : ℤ × List α) (l : List (ℤ × List α)) (acc : List (ℤ × List α)) :
      evalTerms (l.foldr (fun t₂ acc' =>
        insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc') acc) =
      MvPolynomial.monomial (Multiset.toFinsupp (t₁.2 : Multiset α)) t₁.1 * evalTerms l +
        evalTerms acc := by
    induction l with
    | nil => simp [evalTerms_nil]
    | cons t₂ l ih =>
      have hmerge : Multiset.toFinsupp (mergeMono t₁.2 t₂.2 : Multiset α) =
          Multiset.toFinsupp (t₁.2 : Multiset α) + Multiset.toFinsupp (t₂.2 : Multiset α) := by
        rw [Multiset.coe_eq_coe.2 (mergeMono_perm t₁.2 t₂.2), ← Multiset.coe_add,
          Multiset.toFinsupp_add]
      rw [List.foldr_cons, evalTerms_insertTerm, ih, evalTerms_cons, hmerge,
        mul_add, MvPolynomial.monomial_mul_monomial]
      abel_nf
  induction l₁ with
  | nil => simp [mulTerms_nil, evalTerms_nil]
  | cons t₁ l₁ ih =>
    rw [mulTerms_cons, inner, ih, evalTerms_cons, add_mul]

private theorem isCanonical_mulTerms (l₁ : List (ℤ × List α)) {l₂ : List (ℤ × List α)}
    (h₂ : ∀ t ∈ l₂, t.2.Pairwise (· ≤ ·)) : IsCanonical (mulTerms l₁ l₂) := by
  have inner (t₁ : ℤ × List α) (l : List (ℤ × List α)) (hl : ∀ t ∈ l, t.2.Pairwise (· ≤ ·))
      (acc : List (ℤ × List α)) (hacc : IsCanonical acc) :
      IsCanonical (l.foldr (fun t₂ acc' =>
        insertTerm (t₁.1 * t₂.1, mergeMono t₁.2 t₂.2) acc') acc) := by
    induction l with
    | nil => exact hacc
    | cons t₂ l ih =>
      exact isCanonical_insertTerm (mergeMono_pairwise t₁.2 (hl t₂ (List.mem_cons_self ..)))
        (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
  induction l₁ with
  | nil => exact ⟨.nil, by simp [mulTerms_nil]⟩
  | cons t₁ l₁ ih => exact inner t₁ l₂ h₂ _ ih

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
    split_ifs with h <;> simp [evalTerms_nil, evalTerms_cons, h]
  | var i =>
    simp [toTerms, evalTerms_nil, evalTerms_cons, MvPolynomial.X]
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
  | mul p q _ hq => exact isCanonical_mulTerms _ fun t ht => (hq.2 t ht).2

private theorem eq_of_toFinsupp_eq {m₁ m₂ : List α}
    (h₁ : m₁.Pairwise (· ≤ ·)) (h₂ : m₂.Pairwise (· ≤ ·))
    (h : Multiset.toFinsupp (m₁ : Multiset α) = Multiset.toFinsupp (m₂ : Multiset α)) :
    m₁ = m₂ :=
  (Multiset.coe_eq_coe.1 (Multiset.toFinsupp.injective h)).eq_of_pairwise' h₁ h₂

private theorem coeff_evalTerms_of_canonical {l : List (ℤ × List α)} (hl : IsCanonical l)
    (d : α →₀ ℕ) :
    (evalTerms l).coeff d =
      match l.find? (fun t => decide (Multiset.toFinsupp (t.2 : Multiset α) = d)) with
      | some t => t.1
      | none => 0 := by
  classical
  induction l with
  | nil => simp [evalTerms_nil]
  | cons s l ih =>
    obtain ⟨hpair, hmem⟩ := hl
    obtain ⟨hslt, hpair'⟩ := List.pairwise_cons.1 hpair
    have hs := hmem s (List.mem_cons_self ..)
    have hmem' : ∀ u ∈ l, u.1 ≠ 0 ∧ u.2.Pairwise (· ≤ ·) :=
      fun u hu => hmem u (List.mem_cons_of_mem _ hu)
    rw [evalTerms_cons, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_monomial, List.find?_cons]
    by_cases hd : Multiset.toFinsupp (s.2 : Multiset α) = d
    · have hnone :
          l.find? (fun t => decide (Multiset.toFinsupp (t.2 : Multiset α) = d)) = none := by
        rw [List.find?_eq_none]
        intro u hu
        simp only [decide_eq_true_eq]
        intro heq
        have := eq_of_toFinsupp_eq hs.2 (hmem' u hu).2 (hd.trans heq.symm)
        exact ne_of_lt (hslt u hu) this
      have hih := ih ⟨hpair', hmem'⟩
      rw [hnone] at hih
      rw [hih, add_zero]
      simp [hd]
    · have hih := ih ⟨hpair', hmem'⟩
      rw [hih]
      simp [hd, Ne.symm hd]

private theorem mem_of_isCanonical_of_evalTerms_eq {l l' : List (ℤ × List α)}
    (hl : IsCanonical l) (hl' : IsCanonical l') (h : evalTerms l = evalTerms l')
    {t : ℤ × List α} (ht : t ∈ l) : t ∈ l' := by
  classical
  have hc1 : (evalTerms l).coeff (Multiset.toFinsupp (t.2 : Multiset α)) = t.1 := by
    rw [coeff_evalTerms_of_canonical hl]
    cases hf : l.find? (fun u =>
        decide (Multiset.toFinsupp (u.2 : Multiset α) = Multiset.toFinsupp (t.2 : Multiset α))) with
    | none =>
      have := (List.find?_eq_none.1 hf) t ht
      simp at this
    | some u =>
      have hu := List.mem_of_find?_eq_some hf
      have heq := of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1
      have hm := eq_of_toFinsupp_eq (hl.2 u hu).2 (hl.2 t ht).2 heq
      have : u = t :=
        List.inj_on_of_nodup_map (hl.1.map Prod.snd fun _ _ h => h).nodup hu ht hm
      simp [this]
  rw [h, coeff_evalTerms_of_canonical hl'] at hc1
  cases hf : l'.find? (fun u =>
      decide (Multiset.toFinsupp (u.2 : Multiset α) = Multiset.toFinsupp (t.2 : Multiset α))) with
  | none =>
    rw [hf] at hc1
    exact ((hl.2 t ht).1 hc1.symm).elim
  | some u =>
    rw [hf] at hc1
    have hu := List.mem_of_find?_eq_some hf
    have heq := of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1
    have hm := eq_of_toFinsupp_eq (hl'.2 u hu).2 (hl.2 t ht).2 heq
    exact Prod.ext hc1 hm ▸ hu

private theorem eq_of_isCanonical_of_evalTerms_eq {l₁ l₂ : List (ℤ × List α)}
    (h₁ : IsCanonical l₁) (h₂ : IsCanonical l₂) (he : evalTerms l₁ = evalTerms l₂) : l₁ = l₂ := by
  let r : (ℤ × List α) → (ℤ × List α) → Prop := fun x y => x.2 < y.2
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm r := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) h₁.1 h₂.1 fun _ =>
    ⟨mem_of_isCanonical_of_evalTerms_eq h₁ h₂ he, mem_of_isCanonical_of_evalTerms_eq h₂ h₁ he.symm⟩

private def ofMono (m : List α) : PolyExpr α :=
  m.foldr (fun a acc => mul (var a) acc) (const 1)

omit [LinearOrder α] in
private theorem ofMono_nil : ofMono ([] : List α) = const 1 := rfl

omit [LinearOrder α] in
private theorem ofMono_cons (a : α) (m : List α) :
    ofMono (a :: m) = mul (var a) (ofMono m) := rfl

private theorem toMvPolynomial_ofMono (m : List α) :
    (ofMono m).toMvPolynomial = MvPolynomial.monomial (Multiset.toFinsupp (m : Multiset α)) 1 := by
  induction m with
  | nil => simp [ofMono_nil]
  | cons a m ih =>
    rw [ofMono_cons, toMvPolynomial_mul, toMvPolynomial_var, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

omit [LinearOrder α] in
private theorem ofMono_injective : Function.Injective (ofMono (α := α)) := by
  intro m₁ m₂ h
  induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons b m₂ => simp [ofMono_nil, ofMono_cons] at h
  | cons a m₁ ih =>
    cases m₂ with
    | nil => simp [ofMono_nil, ofMono_cons] at h
    | cons b m₂ =>
      simp only [ofMono_cons, mul.injEq, var.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

private def ofTerms (l : List (ℤ × List α)) : PolyExpr α :=
  l.foldr (fun t acc => add (mul (const t.1) (ofMono t.2)) acc) (const 0)

omit [LinearOrder α] in
private theorem ofTerms_nil : ofTerms ([] : List (ℤ × List α)) = const 0 := rfl

omit [LinearOrder α] in
private theorem ofTerms_cons (t : ℤ × List α) (l : List (ℤ × List α)) :
    ofTerms (t :: l) = add (mul (const t.1) (ofMono t.2)) (ofTerms l) := rfl

private theorem toMvPolynomial_ofTerms (l : List (ℤ × List α)) :
    (ofTerms l).toMvPolynomial = evalTerms l := by
  induction l with
  | nil => simp [ofTerms_nil, evalTerms_nil]
  | cons t l ih =>
    rw [ofTerms_cons, toMvPolynomial_add, toMvPolynomial_mul, toMvPolynomial_const, ih,
      toMvPolynomial_ofMono, MvPolynomial.C_mul_monomial, mul_one, evalTerms_cons]

omit [LinearOrder α] in
private theorem ofTerms_injective : Function.Injective (ofTerms (α := α)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons s l₂ => simp [ofTerms_nil, ofTerms_cons] at h
  | cons t l₁ ih =>
    cases l₂ with
    | nil => simp [ofTerms_nil, ofTerms_cons] at h
    | cons s l₂ =>
      simp only [ofTerms_cons, add.injEq, mul.injEq, const.injEq] at h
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

private theorem primrec₂_insertTerm [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec₂ (insertTerm (α := α)) := by
  have hmlt : PrimrecRel ((· < ·) : List α → List α → Prop) := hlt.list_lex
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
  have hle : PrimrecRel ((· ≤ ·) : α → α → Prop) :=
    (PrimrecPred.of_eq (hlt.or Primrec.eq) fun p => le_iff_lt_or_eq.symm).primrecRel
  have hinsV := Primrec.list_orderedInsert (· ≤ ·) hle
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
  exact (Primrec₂.polyExpr_rec (α := α) (β := Unit) (σ := List (ℤ × List α))
    (f := fun _ => toTerms)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const []))
        (Primrec.const []))).to₂
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
      (Primrec.const [])).to₂
    (haddT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (hmulT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).comp
    (Primrec.const ()) .id

/-- Recursive canonical normalization is primitive recursive when `<` on `α` is. -/
theorem _root_.Primrec.polyExpr_normalize [Primcodable α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec (normalize (α := α)) := by
  have hofM : Primrec (ofMono (α := α)) :=
    Primrec.list_foldr .id (Primrec.const (const 1))
      (primrec₂_mul.comp (primrec_var.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hofT : Primrec (ofTerms (α := α)) :=
    Primrec.list_foldr .id (Primrec.const (const 0))
      (primrec₂_add.comp
        (primrec₂_mul.comp (primrec_const.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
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

/-- `normalizeSum` preserves the decoded multivariate integer polynomial. -/
@[simp]
theorem toMvPolynomial_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.toMvPolynomial = e.toMvPolynomial := by
  simp only [normalizeSum, toMvPolynomial_map, toMvPolynomial_normalize,
    MvPolynomial.rename_rename, Function.comp_def, ofLex_toLex]
  exact congrArg (· e.toMvPolynomial) MvPolynomial.rename_id

/-- `normalizeSum` preserves integer evaluation. -/
@[simp]
theorem eval_normalizeSum (v : α ⊕ β → ℤ) (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.eval v = e.eval v := by
  rw [eval_eq_mvPolynomial_eval, eval_eq_mvPolynomial_eval, toMvPolynomial_normalizeSum]

/-- `normalizeSum` preserves the decoded `Poly (α ⊕ β)`. -/
@[simp]
theorem toPoly_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.toPoly = e.toPoly := by
  rw [toPoly_eq, toPoly_eq, toMvPolynomial_normalizeSum]

/-- Two expressions on `α ⊕ β` have the same `normalizeSum` normal form if and only if they denote
the same multivariate integer polynomial. -/
theorem normalizeSum_eq_iff (e₁ e₂ : PolyExpr (α ⊕ β)) :
    e₁.normalizeSum = e₂.normalizeSum ↔ e₁.toMvPolynomial = e₂.toMvPolynomial := by
  constructor
  · intro h
    rw [← toMvPolynomial_normalizeSum e₁, ← toMvPolynomial_normalizeSum e₂, h]
  · intro h
    have hlex : (e₁.map toLex).toMvPolynomial = (e₂.map toLex).toMvPolynomial := by
      simp [h]
    exact congrArg (map ofLex) ((normalize_eq_iff _ _).2 hlex)

/-- `normalizeSum` is idempotent. -/
@[simp]
theorem normalizeSum_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.normalizeSum = e.normalizeSum :=
  (normalizeSum_eq_iff _ _).2 (toMvPolynomial_normalizeSum e)

/-- `normalizeSum` is primitive recursive when the orders on `α` and `β` are. -/
theorem _root_.Primrec.polyExpr_normalizeSum [Primcodable α] [Primcodable β]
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
    rw [Sum.Lex.lt_def]
    rcases ofLex x with a | b <;> rcases ofLex y with a' | b' <;> simp
  exact hofLex.polyExpr_map.comp ((Primrec.polyExpr_normalize hsumLt).comp htoLex.polyExpr_map)

end NormalizeSum

end PolyExpr

end TauCeti
