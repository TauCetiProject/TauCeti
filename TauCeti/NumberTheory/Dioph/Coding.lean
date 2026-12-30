/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Option.NAry
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.List

/-!
# Effective coding of integer polynomials

Mathlib's `Poly α` is a subtype of functions `(α → ℕ) → ℤ` carrying only a propositional
polynomiality proof, so a bare `Poly` provides no computable syntax tree. For effective
arguments in the theorem of Matiyasevich, Robinson, Davis and Putnam, one works with an explicit
finite syntax.

This file defines `TauCeti.PolyCode`, an inductive syntax for integer-coefficient multivariate
polynomials with separate blocks of natural-indexed free variables and witness variables. It
provides:

* an evaluation map `PolyCode.evalInt` on integer lists (and `PolyCode.evalNat` on natural
  lists), together with decoding `PolyCode.toMvPolynomial` into `MvPolynomial (Fin n ⊕ Fin m) ℤ`
  and proofs that the two agree;
* a `Denumerable` (hence `Primcodable`) instance on `PolyCode`, primitive-recursiveness of its
  constructors, primitive-recursive structural recursion principles `PolyCode.primrec₂_rec` and
  `PolyCode.primrec₂_of_rec`, and
  primitive-recursiveness of evaluation;
* recursive normalization `PolyCode.normalize` (expanding into a sum of monomial products,
  satisfying `PolyCode.IsNormalForm`) and substitution of an integer constant for the first free
  variable `PolyCode.substFree0`, both primitive recursive and preserving semantics.

Uniform witness search and `Dioph.rePred` live in `TauCeti.NumberTheory.Dioph.RE`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
* `Mathlib.Computability.PartrecCode` (M. M. Carneiro): `PolyCode.encodeCode`,
  `PolyCode.ofNatCode`, and `PolyCode.primrec₂_rec` are modeled on `Nat.Partrec.Code.encodeCode`,
  `Nat.Partrec.Code.ofNatCode`, and `Nat.Partrec.Code.primrec_recOn'`.
-/

public section

open MvPolynomial

namespace TauCeti

/-- Explicit finite syntax for multivariate integer polynomials in separate blocks of free
variables (`free i`) and witness variables (`witness j`). -/
inductive PolyCode : Type
  | const (c : ℤ)
  | free (i : ℕ)
  | witness (j : ℕ)
  | add (p q : PolyCode)
  | mul (p q : PolyCode)
  deriving DecidableEq

namespace PolyCode

/-- Negation of a coded polynomial, encoded as `(-1) * p`. -/
def neg (p : PolyCode) : PolyCode :=
  .mul (.const (-1)) p

/-- `PolyCode.neg` is defined as multiplication on the left by `const (-1)`. -/
theorem neg_def (p : PolyCode) : p.neg = mul (const (-1)) p := (rfl)

/-- Subtraction of coded polynomials, encoded as `p + (-1) * q`. -/
def sub (p q : PolyCode) : PolyCode :=
  .add p (.neg q)

/-- `PolyCode.sub` is defined as addition with `PolyCode.neg`. -/
theorem sub_def (p q : PolyCode) : p.sub q = add p q.neg := (rfl)

/-- Evaluates a coded polynomial on lists of integer assignments for the free and witness
variables, defaulting out-of-range variables to `0`. -/
def evalInt (e : PolyCode) (x y : List ℤ) : ℤ :=
  match e with
  | .const c => c
  | .free i => x.getD i 0
  | .witness j => y.getD j 0
  | .add p q => p.evalInt x y + q.evalInt x y
  | .mul p q => p.evalInt x y * q.evalInt x y

@[simp]
theorem evalInt_const (c : ℤ) (x y : List ℤ) : (const c).evalInt x y = c := (rfl)

@[simp]
theorem evalInt_free (i : ℕ) (x y : List ℤ) : (free i).evalInt x y = x.getD i 0 := (rfl)

@[simp]
theorem evalInt_witness (j : ℕ) (x y : List ℤ) : (witness j).evalInt x y = y.getD j 0 := (rfl)

@[simp]
theorem evalInt_add (p q : PolyCode) (x y : List ℤ) :
    (add p q).evalInt x y = p.evalInt x y + q.evalInt x y := (rfl)

@[simp]
theorem evalInt_mul (p q : PolyCode) (x y : List ℤ) :
    (mul p q).evalInt x y = p.evalInt x y * q.evalInt x y := (rfl)

@[simp]
theorem evalInt_neg (p : PolyCode) (x y : List ℤ) : p.neg.evalInt x y = -p.evalInt x y := by
  simp [neg]

@[simp]
theorem evalInt_sub (p q : PolyCode) (x y : List ℤ) :
    (p.sub q).evalInt x y = p.evalInt x y - q.evalInt x y := by
  simp [sub, sub_eq_add_neg]

/-- Evaluates a coded polynomial on lists of natural assignments cast to integers. -/
def evalNat (e : PolyCode) (x y : List ℕ) : ℤ :=
  e.evalInt (x.map Nat.cast) (y.map Nat.cast)

/-- `PolyCode.evalNat` evaluates the coded polynomial via `PolyCode.evalInt` on integer-cast
lists. -/
theorem evalNat_def (e : PolyCode) (x y : List ℕ) :
    e.evalNat x y = e.evalInt (x.map Nat.cast) (y.map Nat.cast) := (rfl)

@[simp]
theorem evalNat_const (c : ℤ) (x y : List ℕ) : (const c).evalNat x y = c := (rfl)

@[simp]
theorem evalNat_free (i : ℕ) (x y : List ℕ) :
    (free i).evalNat x y = (x.getD i 0 : ℤ) := by
  simpa [evalNat] using List.getD_map 0 (n := i) (Nat.cast : ℕ → ℤ) (l := x)

@[simp]
theorem evalNat_witness (j : ℕ) (x y : List ℕ) :
    (witness j).evalNat x y = (y.getD j 0 : ℤ) := by
  simpa [evalNat] using List.getD_map 0 (n := j) (Nat.cast : ℕ → ℤ) (l := y)

@[simp]
theorem evalNat_add (p q : PolyCode) (x y : List ℕ) :
    (add p q).evalNat x y = p.evalNat x y + q.evalNat x y := (rfl)

@[simp]
theorem evalNat_mul (p q : PolyCode) (x y : List ℕ) :
    (mul p q).evalNat x y = p.evalNat x y * q.evalNat x y := (rfl)

@[simp]
theorem evalNat_neg (p : PolyCode) (x y : List ℕ) : p.neg.evalNat x y = -p.evalNat x y := by
  simp [evalNat]

@[simp]
theorem evalNat_sub (p q : PolyCode) (x y : List ℕ) :
    (p.sub q).evalNat x y = p.evalNat x y - q.evalNat x y := by
  simp [evalNat]

/-- Decodes a coded polynomial into `MvPolynomial (Fin n ⊕ Fin m) ℤ`, sending out-of-range
variables to `0`. -/
noncomputable def toMvPolynomial (n m : ℕ) : PolyCode → MvPolynomial (Fin n ⊕ Fin m) ℤ
  | .const c => C c
  | .free i => if h : i < n then X (.inl ⟨i, h⟩) else 0
  | .witness j => if h : j < m then X (.inr ⟨j, h⟩) else 0
  | .add p q => p.toMvPolynomial n m + q.toMvPolynomial n m
  | .mul p q => p.toMvPolynomial n m * q.toMvPolynomial n m

@[simp]
theorem toMvPolynomial_const (n m : ℕ) (c : ℤ) : (const c).toMvPolynomial n m = C c := (rfl)

@[simp]
theorem toMvPolynomial_free (n m i : ℕ) :
    (free i).toMvPolynomial n m = if h : i < n then X (.inl ⟨i, h⟩) else 0 := (rfl)

@[simp]
theorem toMvPolynomial_witness (n m j : ℕ) :
    (witness j).toMvPolynomial n m = if h : j < m then X (.inr ⟨j, h⟩) else 0 := (rfl)

@[simp]
theorem toMvPolynomial_add (n m : ℕ) (p q : PolyCode) :
    (add p q).toMvPolynomial n m = p.toMvPolynomial n m + q.toMvPolynomial n m := (rfl)

@[simp]
theorem toMvPolynomial_mul (n m : ℕ) (p q : PolyCode) :
    (mul p q).toMvPolynomial n m = p.toMvPolynomial n m * q.toMvPolynomial n m := (rfl)

@[simp]
theorem toMvPolynomial_neg (n m : ℕ) (p : PolyCode) :
    p.neg.toMvPolynomial n m = -p.toMvPolynomial n m := by
  simp [neg]

@[simp]
theorem toMvPolynomial_sub (n m : ℕ) (p q : PolyCode) :
    (p.sub q).toMvPolynomial n m = p.toMvPolynomial n m - q.toMvPolynomial n m := by
  simp [sub, sub_eq_add_neg]

/-- Evaluation of the decoded multivariate polynomial agrees with `PolyCode.evalInt`. -/
theorem eval_toMvPolynomial {n m : ℕ} (e : PolyCode) (x : Fin n → ℤ) (y : Fin m → ℤ) :
    eval (Sum.elim x y) (e.toMvPolynomial n m) = e.evalInt (List.ofFn x) (List.ofFn y) := by
  induction e with
  | const c => simp
  | free i =>
    by_cases h : i < n <;> simp [h, List.getD_eq_getElem?_getD]
  | witness j =>
    by_cases h : j < m <;> simp [h, List.getD_eq_getElem?_getD]
  | add p q hp hq => simp [hp, hq]
  | mul p q hp hq => simp [hp, hq]

/-- Evaluation of the decoded multivariate polynomial on natural tuples agrees with
`PolyCode.evalNat`. -/
theorem eval_toMvPolynomial_nat {n m : ℕ} (e : PolyCode) (x : Fin n → ℕ) (y : Fin m → ℕ) :
    eval (Nat.cast ∘ Sum.elim x y) (e.toMvPolynomial n m) =
      e.evalNat (List.ofFn x) (List.ofFn y) := by
  rw [Sum.comp_elim, eval_toMvPolynomial]
  simp [evalNat, List.map_ofFn]

end PolyCode

end TauCeti

namespace MvPolynomial

/-- Every multivariate integer polynomial in `Fin n ⊕ Fin m` is represented by some
`TauCeti.PolyCode`. -/
theorem exists_polyCode {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ e : TauCeti.PolyCode, e.toMvPolynomial n m = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨.const c, rfl⟩
  | add p q hp hq =>
    obtain ⟨ep, rfl⟩ := hp
    obtain ⟨eq, rfl⟩ := hq
    exact ⟨.add ep eq, rfl⟩
  | mul_X p v hp =>
    obtain ⟨ep, rfl⟩ := hp
    rcases v with i | j
    · exact ⟨.mul ep (.free i.val), by simp [i.isLt]⟩
    · exact ⟨.mul ep (.witness j.val), by simp [j.isLt]⟩

end MvPolynomial

namespace TauCeti.PolyCode

/-! ### Encoding and primitive-recursive recursion -/

private theorem unpair_div_five_left_lt {n : ℕ} (hn : 0 < n) : (n / 5).unpair.1 < n :=
  (Nat.unpair_left_le _).trans_lt (Nat.div_lt_self hn (by decide))

private theorem unpair_div_five_right_lt {n : ℕ} (hn : 0 < n) : (n / 5).unpair.2 < n :=
  (Nat.unpair_right_le _).trans_lt (Nat.div_lt_self hn (by decide))

/-- Encodes a `PolyCode` as a natural number using tag modulo 5. -/
def encodeCode : PolyCode → ℕ
  | .const c => 5 * Encodable.encode c
  | .free i => 5 * i + 1
  | .witness j => 5 * j + 2
  | .add p q => 5 * Nat.pair (encodeCode p) (encodeCode q) + 3
  | .mul p q => 5 * Nat.pair (encodeCode p) (encodeCode q) + 4

/-- Decodes a natural number to a `PolyCode`, inverse to `PolyCode.encodeCode`. -/
def ofNatCode (n : ℕ) : PolyCode :=
  if h0 : n % 5 = 0 then .const (Denumerable.ofNat ℤ (n / 5))
  else if h1 : n % 5 = 1 then .free (n / 5)
  else if h2 : n % 5 = 2 then .witness (n / 5)
  else if h3 : n % 5 = 3 then
    have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h3)
    have h₁ : (n / 5).unpair.1 < n := unpair_div_five_left_lt hpos
    have h₂ : (n / 5).unpair.2 < n := unpair_div_five_right_lt hpos
    .add (ofNatCode (n / 5).unpair.1) (ofNatCode (n / 5).unpair.2)
  else
    have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    have h₁ : (n / 5).unpair.1 < n := unpair_div_five_left_lt hpos
    have h₂ : (n / 5).unpair.2 < n := unpair_div_five_right_lt hpos
    .mul (ofNatCode (n / 5).unpair.1) (ofNatCode (n / 5).unpair.2)
termination_by n

/-- Round-trip identity `encodeCode (ofNatCode n) = n`. -/
@[simp]
theorem encodeCode_ofNatCode : ∀ n : ℕ, encodeCode (ofNatCode n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ofNatCode]
    have := Nat.div_add_mod n 5
    have : n % 5 < 5 := Nat.mod_lt n (by decide : 0 < 5)
    interval_cases h : n % 5
    · simp only [↓reduceDIte, encodeCode, Denumerable.encode_ofNat]; omega
    · simp [encodeCode]; omega
    · simp [encodeCode]; omega
    · have hpos : 0 < n := by omega
      simp [encodeCode, ih _ (unpair_div_five_left_lt hpos),
        ih _ (unpair_div_five_right_lt hpos)]
      omega
    · have hpos : 0 < n := by omega
      simp [encodeCode, ih _ (unpair_div_five_left_lt hpos),
        ih _ (unpair_div_five_right_lt hpos)]
      omega

/-- Round-trip identity `ofNatCode (encodeCode e) = e`. -/
@[simp]
theorem ofNatCode_encodeCode (e : PolyCode) : ofNatCode (encodeCode e) = e := by
  induction e with
  | const c =>
    rw [ofNatCode, encodeCode]
    simp only [Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_cancel_left _ (by decide : 0 < 5),
      Denumerable.ofNat_encode]
  | free i =>
    rw [ofNatCode, encodeCode]
    simp [Nat.mul_add_div (by decide : 0 < 5)]
  | witness j =>
    rw [ofNatCode, encodeCode]
    simp [Nat.mul_add_div (by decide : 0 < 5)]
  | add p q hp hq =>
    rw [ofNatCode, encodeCode]
    simp [Nat.mul_add_div (by decide : 0 < 5), Nat.unpair_pair, hp, hq]
  | mul p q hp hq =>
    rw [ofNatCode, encodeCode]
    simp [Nat.mul_add_div (by decide : 0 < 5), Nat.unpair_pair, hp, hq]

instance instDenumerable : Denumerable PolyCode :=
  Denumerable.mk'
    { toFun := encodeCode
      invFun := ofNatCode
      left_inv := ofNatCode_encodeCode
      right_inv := encodeCode_ofNatCode }

/-- `Encodable.encode` on `PolyCode` coincides with `PolyCode.encodeCode`. -/
theorem encode_eq_encodeCode (e : PolyCode) : Encodable.encode e = e.encodeCode := (rfl)

/-- `Denumerable.ofNat PolyCode` coincides with `PolyCode.ofNatCode`. -/
theorem ofNat_eq_ofNatCode (n : ℕ) : Denumerable.ofNat PolyCode n = ofNatCode n := (rfl)

/-- Encoding equation for `PolyCode.const`. -/
@[simp]
theorem encode_const (c : ℤ) :
    Encodable.encode (const c) = 5 * Encodable.encode c := (rfl)

/-- Encoding equation for `PolyCode.free`. -/
@[simp]
theorem encode_free (i : ℕ) : Encodable.encode (free i) = 5 * i + 1 := (rfl)

/-- Encoding equation for `PolyCode.witness`. -/
@[simp]
theorem encode_witness (j : ℕ) : Encodable.encode (witness j) = 5 * j + 2 := (rfl)

/-- Encoding equation for `PolyCode.add`. -/
@[simp]
theorem encode_add (p q : PolyCode) :
    Encodable.encode (add p q) = 5 * Nat.pair (Encodable.encode p) (Encodable.encode q) + 3 := (rfl)

/-- Encoding equation for `PolyCode.mul`. -/
@[simp]
theorem encode_mul (p q : PolyCode) :
    Encodable.encode (mul p q) = 5 * Nat.pair (Encodable.encode p) (Encodable.encode q) + 4 := (rfl)

/-- The constructor `PolyCode.const` is primitive recursive. -/
theorem primrec_const : Primrec const :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode).of_eq fun c => (encode_const c).symm

/-- The constructor `PolyCode.free` is primitive recursive. -/
theorem primrec_free : Primrec free :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) .id) (Primrec.const 1)).of_eq
      fun i => (encode_free i).symm

/-- The constructor `PolyCode.witness` is primitive recursive. -/
theorem primrec_witness : Primrec witness :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) .id) (Primrec.const 2)).of_eq
      fun j => (encode_witness j).symm

/-- The constructor `PolyCode.add` is primitive recursive. -/
theorem primrec₂_add : Primrec₂ add :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.encode (α := PolyCode × PolyCode)))
      (Primrec.const 3)).to₂.of_eq fun p q => by
        rw [encode_add, Encodable.encode_prod_val]

/-- The constructor `PolyCode.mul` is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ mul :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.encode (α := PolyCode × PolyCode)))
      (Primrec.const 4)).to₂.of_eq fun p q => by
        rw [encode_mul, Encodable.encode_prod_val]

/-- Negation `PolyCode.neg` is primitive recursive. -/
theorem primrec_neg : Primrec neg :=
  primrec₂_mul.comp (Primrec.const (const (-1))) .id

/-- Subtraction `PolyCode.sub` is primitive recursive. -/
theorem primrec₂_sub : Primrec₂ sub :=
  primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)

/-- One strong-recursion step for `PolyCode.primrec₂_rec`, decoding the tag modulo `5`. -/
private def recStep {α σ : Type*} (fc : α → ℤ → σ) (ff fw : α → ℕ → σ)
    (fa fm : α → σ → σ → σ) (a : α) (L : List σ) : Option σ :=
  let q := L.length / 5
  match L.length % 5 with
  | 0 => some (fc a (Denumerable.ofNat ℤ q))
  | 1 => some (ff a q)
  | 2 => some (fw a q)
  | 3 => Option.map₂ (fa a) L[q.unpair.1]? L[q.unpair.2]?
  | _ => Option.map₂ (fm a) L[q.unpair.1]? L[q.unpair.2]?

/-- The step function `recStep` is primitive recursive. -/
private theorem primrec₂_recStep {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fc : α → ℤ → σ} {ff fw : α → ℕ → σ} {fa fm : α → σ → σ → σ}
    (hc : Primrec₂ fc) (hf : Primrec₂ ff) (hw : Primrec₂ fw)
    (ha : Primrec fun p : α × σ × σ => fa p.1 p.2.1 p.2.2)
    (hm : Primrec fun p : α × σ × σ => fm p.1 p.2.1 p.2.2) :
    Primrec₂ (recStep fc ff fw fa fm) := by
  have hcomb {op : α → σ → σ → σ}
      (hop : Primrec fun p : α × σ × σ => op p.1 p.2.1 p.2.2) :
      Primrec fun p : (α × List σ) × ℕ =>
        Option.map₂ (op p.1.1) p.1.2[p.2.unpair.1]? p.1.2[p.2.unpair.2]? := by
    unfold Option.map₂
    exact Primrec.option_bind
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.option_map
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
        (hop.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂
  have hq : Primrec fun p : α × List σ => p.2.length / 5 :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 5)
  have hr : Primrec fun p : α × List σ => p.2.length % 5 :=
    Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 5)
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
    (Primrec.option_some.comp (hc.comp Primrec.fst ((Primrec.ofNat ℤ).comp hq)))
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
      (Primrec.option_some.comp (hf.comp Primrec.fst hq))
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
        (Primrec.option_some.comp (hw.comp Primrec.fst hq))
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3))
          ((hcomb ha).comp (.id |>.pair hq))
          ((hcomb hm).comp (.id |>.pair hq)))))).to₂.of_eq fun a L => by
    dsimp only [recStep]
    have : L.length % 5 < 5 := Nat.mod_lt L.length (by decide : 0 < 5)
    interval_cases L.length % 5 <;> simp

/-- Primitive-recursive structural recursion on `PolyCode`, with a parameter `a : α`. -/
theorem primrec₂_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fc : α → ℤ → σ} {ff fw : α → ℕ → σ} {fa fm : α → σ → σ → σ}
    (hc : Primrec₂ fc) (hf : Primrec₂ ff) (hw : Primrec₂ fw)
    (ha : Primrec fun p : α × σ × σ => fa p.1 p.2.1 p.2.2)
    (hm : Primrec fun p : α × σ × σ => fm p.1 p.2.1 p.2.2) :
    Primrec₂ fun (a : α) (e : PolyCode) =>
      PolyCode.rec (motive := fun _ => σ) (fc a) (ff a) (fw a)
        (fun _ _ r₁ r₂ => fa a r₁ r₂) (fun _ _ r₁ r₂ => fm a r₁ r₂) e := by
  let recOf (a : α) (n : ℕ) : σ :=
    PolyCode.rec (motive := fun _ => σ) (fc a) (ff a) (fw a)
      (fun _ _ r₁ r₂ => fa a r₁ r₂) (fun _ _ r₁ r₂ => fm a r₁ r₂)
      (Denumerable.ofNat PolyCode n)
  have hrec : Primrec₂ recOf :=
    Primrec.nat_strong_rec recOf (primrec₂_recStep hc hf hw ha hm) fun a n => by
      have hlen : ((List.range n).map (recOf a)).length = n := by simp
      dsimp only [recStep, recOf]
      rw [hlen, ofNat_eq_ofNatCode, ofNatCode]
      have : n % 5 < 5 := Nat.mod_lt n (by decide : 0 < 5)
      interval_cases h : n % 5
      · simp
      · simp
      · simp
      · have hpos : 0 < n := by omega
        simp [List.getElem?_range (unpair_div_five_left_lt hpos),
          List.getElem?_range (unpair_div_five_right_lt hpos), ofNat_eq_ofNatCode]
      · have hpos : 0 < n := by omega
        simp [List.getElem?_range (unpair_div_five_left_lt hpos),
          List.getElem?_range (unpair_div_five_right_lt hpos), ofNat_eq_ofNatCode]
  exact (hrec.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).to₂.of_eq fun a e => by
    simp [recOf]

/-- Primitive-recursive structural recursion for a function `g : α → PolyCode → σ` specified by
its constructor equations. -/
theorem primrec₂_of_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (g : α → PolyCode → σ)
    {fc : α → ℤ → σ} {ff fw : α → ℕ → σ} {fa fm : α → σ → σ → σ}
    (hc : Primrec₂ fc) (hf : Primrec₂ ff) (hw : Primrec₂ fw)
    (ha : Primrec fun p : α × σ × σ => fa p.1 p.2.1 p.2.2)
    (hm : Primrec fun p : α × σ × σ => fm p.1 p.2.1 p.2.2)
    (hconst : ∀ a c, g a (.const c) = fc a c)
    (hfree : ∀ a i, g a (.free i) = ff a i)
    (hwitness : ∀ a j, g a (.witness j) = fw a j)
    (hadd : ∀ a p q, g a (.add p q) = fa a (g a p) (g a q))
    (hmul : ∀ a p q, g a (.mul p q) = fm a (g a p) (g a q)) :
    Primrec₂ g :=
  (primrec₂_rec hc hf hw ha hm).of_eq fun a e => by
    induction e with
    | const c => exact (hconst a c).symm
    | free i => exact (hfree a i).symm
    | witness j => exact (hwitness a j).symm
    | add p q hp hq => rw [hadd, ← hp, ← hq]
    | mul p q hp hq => rw [hmul, ← hp, ← hq]

/-- Integer evaluation of coded polynomials is primitive recursive. -/
theorem primrec_evalInt :
    Primrec fun p : PolyCode × List ℤ × List ℤ => p.1.evalInt p.2.1 p.2.2 :=
  (primrec₂_of_rec (fun (env : List ℤ × List ℤ) (e : PolyCode) => e.evalInt env.1 env.2)
    (fc := fun _ c => c)
    (ff := fun env i => env.1.getD i 0)
    (fw := fun env j => env.2.getD j 0)
    (fa := fun _ r₁ r₂ => r₁ + r₂)
    (fm := fun _ r₁ r₂ => r₁ * r₂)
    Primrec.snd
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    (Primrec.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).comp Primrec.snd Primrec.fst

/-- Natural-number evaluation of coded polynomials is primitive recursive. -/
theorem primrec_evalNat :
    Primrec fun p : PolyCode × List ℕ × List ℕ => p.1.evalNat p.2.1 p.2.2 :=
  primrec_evalInt.comp <| Primrec.fst.pair <|
    (Primrec.list_map (Primrec.fst.comp Primrec.snd)
      (Primrec.int_natCast.comp Primrec.snd).to₂).pair
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.int_natCast.comp Primrec.snd).to₂)

/-! ### Recursive normalization and constant substitution -/

/-- A right-associated product of variables built with `f : ℕ → PolyCode` and terminated by
`const 1`. -/
inductive IsVarProd (f : ℕ → PolyCode) : PolyCode → Prop
  | one : IsVarProd f (.const 1)
  | mul (i : ℕ) {p : PolyCode} : IsVarProd f p → IsVarProd f (.mul (f i) p)

/-- A nonzero monomial term `const c * (fs * ws)` (`c ≠ 0`) with free-variable block `fs` and
witness-variable block `ws`. -/
inductive IsMonomial : PolyCode → Prop
  | mk {c : ℤ} (hc : c ≠ 0) {fs ws : PolyCode} :
      IsVarProd free fs → IsVarProd witness ws → IsMonomial (.mul (.const c) (.mul fs ws))

/-- A right-associated sum of nonzero monomial terms terminated by `const 0`. -/
inductive IsNormalForm : PolyCode → Prop
  | zero : IsNormalForm (.const 0)
  | add {m p : PolyCode} : IsMonomial m → IsNormalForm p → IsNormalForm (.add m p)

/-- A right-associated fold of `fun i acc => mul (f i) acc` starting from `const 1` satisfies
`PolyCode.IsVarProd f`. -/
theorem isVarProd_foldr (f : ℕ → PolyCode) (l : List ℕ) :
    IsVarProd f (l.foldr (fun i acc => mul (f i) acc) (const 1)) := by
  induction l with
  | nil => exact .one
  | cons i _ ih => exact .mul i ih

/-- A coded polynomial satisfies `PolyCode.IsVarProd f` if and only if it is a
right-associated product of variables `f i` terminated by `const 1`. -/
theorem isVarProd_iff_exists_foldr {f : ℕ → PolyCode} {p : PolyCode} :
    IsVarProd f p ↔ ∃ l : List ℕ, p = l.foldr (fun i acc => mul (f i) acc) (const 1) := by
  refine ⟨fun hp => ?_, fun ⟨l, hl⟩ => hl ▸ isVarProd_foldr f l⟩
  induction hp with
  | one => exact ⟨[], rfl⟩
  | mul i _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨i :: l, rfl⟩

private abbrev Monom := ℤ × List ℕ × List ℕ

private def mulMonom (m₁ m₂ : Monom) : Monom :=
  (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2)

private def mulMonomList (l₁ l₂ : List Monom) : List Monom :=
  (l₁ ×ˢ l₂).map fun p => mulMonom p.1 p.2

private def toMonomialList : PolyCode → List Monom
  | .const c => if c = 0 then [] else [(c, [], [])]
  | .free i => [(1, [i], [])]
  | .witness j => [(1, [], [j])]
  | .add p q => p.toMonomialList ++ q.toMonomialList
  | .mul p q => mulMonomList p.toMonomialList q.toMonomialList

private def monomToCode (m : Monom) : PolyCode :=
  let fs := m.2.1.foldr (fun i acc => .mul (.free i) acc) (.const 1)
  let ws := m.2.2.foldr (fun j acc => .mul (.witness j) acc) (.const 1)
  .mul (.const m.1) (.mul fs ws)

private def ofMonomialList (l : List Monom) : PolyCode :=
  l.foldr (fun m acc => .add (monomToCode m) acc) (.const 0)

/-- Normalizes a coded polynomial by distributively expanding it into a sum of monomial products,
preserving evaluation and the relative factor order within each variable block (placing free
factors before witness factors in each monomial), not across blocks. -/
def normalize (e : PolyCode) : PolyCode :=
  ofMonomialList e.toMonomialList

private theorem coeff_ne_zero_of_mem_toMonomialList {e : PolyCode} {t : Monom}
    (ht : t ∈ e.toMonomialList) : t.1 ≠ 0 := by
  induction e generalizing t with
  | const c =>
    by_cases hc : c = 0 <;> simp [toMonomialList, hc] at ht
    simpa [ht] using hc
  | free i => simp [toMonomialList] at ht; simp [ht]
  | witness j => simp [toMonomialList] at ht; simp [ht]
  | add p q hp hq =>
    simp only [toMonomialList, List.mem_append] at ht
    exact ht.elim (hp ·) (hq ·)
  | mul p q hp hq =>
    simp only [toMonomialList, mulMonomList, List.mem_map] at ht
    obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := ht
    obtain ⟨h₁, h₂⟩ := List.mem_product.mp hm
    exact mul_ne_zero (hp h₁) (hq h₂)

private theorem isMonomial_monomToCode {m : Monom} (hm : m.1 ≠ 0) :
    (monomToCode m).IsMonomial :=
  .mk hm (isVarProd_foldr free m.2.1) (isVarProd_foldr witness m.2.2)

private theorem isNormalForm_ofMonomialList {l : List Monom} (hl : ∀ t ∈ l, t.1 ≠ 0) :
    (ofMonomialList l).IsNormalForm := by
  induction l with
  | nil => exact .zero
  | cons m _ ih =>
    exact .add (isMonomial_monomToCode (hl m (List.mem_cons_self ..)))
      (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))

/-- Every normalized polynomial satisfies `PolyCode.IsNormalForm`. -/
@[simp]
theorem isNormalForm_normalize (e : PolyCode) : e.normalize.IsNormalForm :=
  isNormalForm_ofMonomialList fun _ => coeff_ne_zero_of_mem_toMonomialList

private theorem ofMonomialList_cons (t : Monom) (l : List Monom) :
    ofMonomialList (t :: l) = add (monomToCode t) (ofMonomialList l) :=
  (rfl)

private theorem toMonomialList_foldr_mul (f : ℕ → PolyCode) (g : ℕ → List ℕ × List ℕ)
    (hfg : ∀ i, (f i).toMonomialList = [(1, g i)]) (l : List ℕ) :
    (l.foldr (fun (i : ℕ) (acc : PolyCode) => .mul (f i) acc) (.const 1)).toMonomialList =
      [(1, l.flatMap fun i => (g i).1, l.flatMap fun i => (g i).2)] := by
  induction l with
  | nil => simp [toMonomialList]
  | cons i l ih =>
    simp [toMonomialList, mulMonomList, mulMonom, hfg, ih]

private theorem toMonomialList_monomToCode {t : Monom} (ht : t.1 ≠ 0) :
    (monomToCode t).toMonomialList = [t] := by
  have hfs := toMonomialList_foldr_mul free (fun i => ([i], [])) (fun _ => rfl) t.2.1
  have hws := toMonomialList_foldr_mul witness (fun j => ([], [j])) (fun _ => rfl) t.2.2
  simp only [monomToCode, toMonomialList, mulMonomList, mulMonom, ht, ↓reduceIte, hfs, hws,
    List.flatMap_singleton', List.product_cons, List.nil_product, List.map_cons, List.map_nil,
    List.append_nil, List.nil_append, mul_one]
  cases t with | mk c p => cases p; simp

private theorem toMonomialList_ofMonomialList {l : List Monom} (hl : ∀ t ∈ l, t.1 ≠ 0) :
    (ofMonomialList l).toMonomialList = l := by
  induction l with
  | nil => simp [ofMonomialList, toMonomialList]
  | cons t l ih =>
    have ht : t.1 ≠ 0 := hl t (List.mem_cons_self ..)
    have hl' : ∀ s ∈ l, s.1 ≠ 0 := fun s hs => hl s (List.mem_cons_of_mem _ hs)
    rw [ofMonomialList_cons, toMonomialList, toMonomialList_monomToCode ht, ih hl',
      List.singleton_append]

private theorem toMonomialList_eq_nil_of_normalize {p : PolyCode} (hp : p.normalize = const 0) :
    p.toMonomialList = [] := by
  cases h : p.toMonomialList with
  | nil => rfl
  | cons _ _ => simp [normalize, ofMonomialList, h] at hp

private theorem toMonomialList_eq_cons_of_normalize {p m p' : PolyCode}
    (hp : p.normalize = add m p') :
    ∃ t l, p.toMonomialList = t :: l ∧ m = monomToCode t ∧ p' = ofMonomialList l ∧
      t.1 ≠ 0 ∧ p'.toMonomialList = l := by
  cases h : p.toMonomialList with
  | nil => simp [normalize, ofMonomialList, h] at hp
  | cons t l =>
    have hEq : add (monomToCode t) (ofMonomialList l) = add m p' := by
      simpa [normalize, ofMonomialList_cons, h] using hp
    obtain ⟨hm, hp'⟩ := add.inj hEq
    refine ⟨t, l, rfl, hm.symm, hp'.symm,
      coeff_ne_zero_of_mem_toMonomialList (h ▸ List.mem_cons_self ..), ?_⟩
    rw [← hp']
    exact toMonomialList_ofMonomialList fun s hs =>
      coeff_ne_zero_of_mem_toMonomialList (h ▸ List.mem_cons_of_mem t hs)

/-- Normalizing `const 0` yields `const 0`. -/
@[simp]
theorem normalize_const_zero : (const 0).normalize = const 0 := (rfl)

/-- Normalizing a nonzero constant produces a single monomial with empty variable blocks. -/
theorem normalize_const_of_ne_zero {c : ℤ} (hc : c ≠ 0) :
    (const c).normalize = add (mul (const c) (mul (const 1) (const 1))) (const 0) := by
  simp [normalize, toMonomialList, ofMonomialList, monomToCode, hc]

/-- Normalizing a free variable produces a single monomial with that free variable. -/
theorem normalize_free (i : ℕ) :
    (free i).normalize = add (mul (const 1) (mul (mul (free i) (const 1)) (const 1))) (const 0) :=
  (rfl)

/-- Normalizing a witness variable produces a single monomial with that witness variable. -/
theorem normalize_witness (j : ℕ) :
    (witness j).normalize =
      add (mul (const 1) (mul (const 1) (mul (witness j) (const 1)))) (const 0) :=
  (rfl)

private theorem exists_ofMonomialList_of_isNormalForm {e : PolyCode} (he : e.IsNormalForm) :
    ∃ l : List Monom, (∀ t ∈ l, t.1 ≠ 0) ∧ e = ofMonomialList l := by
  induction he with
  | zero => exact ⟨[], by simp, rfl⟩
  | add hm _ ih =>
    rcases hm with ⟨hc, hfs, hws⟩
    obtain ⟨fs, rfl⟩ := isVarProd_iff_exists_foldr.1 hfs
    obtain ⟨ws, rfl⟩ := isVarProd_iff_exists_foldr.1 hws
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨(_, fs, ws) :: l, by simpa [hc] using hl, rfl⟩

/-- A coded polynomial is fixed by `PolyCode.normalize` if and only if it satisfies
`PolyCode.IsNormalForm`. -/
theorem normalize_eq_self_iff (e : PolyCode) : e.normalize = e ↔ e.IsNormalForm := by
  refine ⟨fun h => h ▸ isNormalForm_normalize e, fun he => ?_⟩
  obtain ⟨l, hl, rfl⟩ := exists_ofMonomialList_of_isNormalForm he
  rw [normalize, toMonomialList_ofMonomialList hl]

/-- Normalization is idempotent. -/
@[simp]
theorem normalize_normalize (e : PolyCode) : e.normalize.normalize = e.normalize :=
  (normalize_eq_self_iff _).2 (isNormalForm_normalize e)

/-- A zero left summand drops out under normalization. -/
theorem normalize_add_of_normalize_eq_const_zero {p q : PolyCode}
    (hp : p.normalize = const 0) : (add p q).normalize = q.normalize := by
  simp [normalize, toMonomialList, toMonomialList_eq_nil_of_normalize hp]

/-- Addition appends normalized summands from left to right. -/
theorem normalize_add_of_normalize_eq_add {p q m p' : PolyCode}
    (hp : p.normalize = add m p') : (add p q).normalize = add m (add p' q).normalize := by
  obtain ⟨t, l, hp', rfl, rfl, _, hl⟩ := toMonomialList_eq_cons_of_normalize hp
  simp only [normalize, toMonomialList, hp', hl, List.cons_append, ofMonomialList_cons]

/-- Multiplying on the left by a polynomial that normalizes to `const 0` yields `const 0`. -/
theorem normalize_mul_of_normalize_left_eq_const_zero {p q : PolyCode}
    (hp : p.normalize = const 0) : (mul p q).normalize = const 0 := by
  simp [normalize, toMonomialList, mulMonomList, toMonomialList_eq_nil_of_normalize hp,
    ofMonomialList]

/-- Multiplying on the right by a polynomial that normalizes to `const 0` yields `const 0`. -/
theorem normalize_mul_of_normalize_right_eq_const_zero {p q : PolyCode}
    (hq : q.normalize = const 0) : (mul p q).normalize = const 0 := by
  simp [normalize, toMonomialList, mulMonomList, toMonomialList_eq_nil_of_normalize hq,
    ofMonomialList]

/-- Multiplication distributes on the left over normalized summands in order. -/
theorem normalize_mul_of_normalize_left_eq_add {p q m p' : PolyCode}
    (hp : p.normalize = add m p') :
    (mul p q).normalize = (add (mul m q) (mul p' q)).normalize := by
  obtain ⟨t, l, hp', rfl, rfl, ht, hl⟩ := toMonomialList_eq_cons_of_normalize hp
  simp [normalize, toMonomialList, mulMonomList, hp', toMonomialList_monomToCode ht, hl]

/-- Multiplication by a single normalized monomial distributes on the right in order. -/
theorem normalize_mul_of_normalize_right_eq_add {p q m n q' : PolyCode}
    (hp : p.normalize = add m (const 0)) (hq : q.normalize = add n q') :
    (mul p q).normalize = (add (mul m n) (mul m q')).normalize := by
  obtain ⟨t, rest, hp₁, rfl, _, ht, hl⟩ := toMonomialList_eq_cons_of_normalize hp
  have hrest : rest = [] := by simpa [toMonomialList] using hl.symm
  subst hrest
  obtain ⟨s, l, hq₂, rfl, rfl, hs, hl⟩ := toMonomialList_eq_cons_of_normalize hq
  simp [normalize, toMonomialList, mulMonomList, hp₁, hq₂, toMonomialList_monomToCode ht,
    toMonomialList_monomToCode hs, hl]

/-- Normalizing the product of two nonzero monomials multiplies their coefficients and concatenates
their free and witness variable blocks in order. -/
theorem normalize_mul_monomial {c₁ c₂ : ℤ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (fs₁ ws₁ fs₂ ws₂ : List ℕ) :
    (mul
      (mul (const c₁)
        (mul (fs₁.foldr (fun i acc => mul (free i) acc) (const 1))
             (ws₁.foldr (fun j acc => mul (witness j) acc) (const 1))))
      (mul (const c₂)
        (mul (fs₂.foldr (fun i acc => mul (free i) acc) (const 1))
             (ws₂.foldr (fun j acc => mul (witness j) acc) (const 1))))).normalize =
    add
      (mul (const (c₁ * c₂))
        (mul ((fs₁ ++ fs₂).foldr (fun i acc => mul (free i) acc) (const 1))
             ((ws₁ ++ ws₂).foldr (fun j acc => mul (witness j) acc) (const 1))))
      (const 0) := by
  have h₁ := toMonomialList_monomToCode (t := (c₁, fs₁, ws₁)) hc₁
  have h₂ := toMonomialList_monomToCode (t := (c₂, fs₂, ws₂)) hc₂
  dsimp only [monomToCode] at h₁ h₂
  rw [normalize, toMonomialList, h₁, h₂]
  simp only [mulMonomList, mulMonom, ofMonomialList, monomToCode, List.product_cons,
    List.nil_product, List.map_cons, List.map_nil, List.append_nil,
    List.foldr_cons, List.foldr_nil]

private theorem sum_mulMonomList {R : Type*} [NonUnitalNonAssocSemiring R] (f : Monom → R)
    (hf : ∀ m₁ m₂ : Monom, f (mulMonom m₁ m₂) = f m₁ * f m₂)
    (l₁ l₂ : List Monom) :
    ((mulMonomList l₁ l₂).map f).sum = (l₁.map f).sum * (l₂.map f).sum := by
  simp only [mulMonomList, SProd.sprod, List.product, List.flatMap_def, List.map_flatten,
    List.sum_flatten, List.map_map, Function.comp_def, hf, List.sum_map_mul_left,
    List.sum_map_mul_right]

private theorem toMvPolynomial_monomToCode (n m : ℕ) (t : Monom) :
    (monomToCode t).toMvPolynomial n m =
      C t.1 * ((t.2.1.map fun i => (free i).toMvPolynomial n m).prod *
        (t.2.2.map fun j => (witness j).toMvPolynomial n m).prod) := by
  have hfold (f : ℕ → PolyCode) (l : List ℕ) :
      (l.foldr (fun (i : ℕ) (acc : PolyCode) => .mul (f i) acc) (.const 1)).toMvPolynomial n m =
        (l.map fun i => (f i).toMvPolynomial n m).prod := by
    rw [← List.foldr_hom (fun e : PolyCode => e.toMvPolynomial n m)
      (fun i acc => (toMvPolynomial_mul n m (f i) acc).symm)]
    simp only [toMvPolynomial_const, map_one, ← List.foldr_map, ← List.prod_eq_foldr]
  simp [monomToCode, hfold]

private theorem toMvPolynomial_ofMonomialList (n m : ℕ) (l : List Monom) :
    (ofMonomialList l).toMvPolynomial n m =
      (l.map fun t => (monomToCode t).toMvPolynomial n m).sum := by
  rw [ofMonomialList, ← List.foldr_hom (fun e : PolyCode => e.toMvPolynomial n m)
    (fun t acc => (toMvPolynomial_add n m (monomToCode t) acc).symm)]
  simp only [toMvPolynomial_const, map_zero, ← List.foldr_map, ← List.sum_eq_foldr]

@[simp]
theorem toMvPolynomial_normalize (n m : ℕ) (e : PolyCode) :
    e.normalize.toMvPolynomial n m = e.toMvPolynomial n m := by
  let evalM (t : Monom) : MvPolynomial (Fin n ⊕ Fin m) ℤ := (monomToCode t).toMvPolynomial n m
  have hmul : ∀ m₁ m₂ : Monom, evalM (mulMonom m₁ m₂) = evalM m₁ * evalM m₂ :=
    fun m₁ m₂ => by
      simp only [evalM, mulMonom, toMvPolynomial_monomToCode, List.map_append, List.prod_append,
        map_mul]
      ring
  have hmain : (e.toMonomialList.map evalM).sum = e.toMvPolynomial n m := by
    induction e with
    | const c =>
      by_cases hc : c = 0 <;> simp [toMonomialList, evalM, toMvPolynomial_monomToCode, hc]
    | free i => simp [toMonomialList, evalM, toMvPolynomial_monomToCode]
    | witness j => simp [toMonomialList, evalM, toMvPolynomial_monomToCode]
    | add p q hp hq => simp [toMonomialList, List.map_append, List.sum_append, hp, hq]
    | mul p q hp hq =>
      simp only [toMonomialList, sum_mulMonomList evalM hmul, hp, hq, toMvPolynomial_mul]
  rw [normalize, toMvPolynomial_ofMonomialList]
  exact hmain

@[simp]
theorem evalInt_normalize (e : PolyCode) (x y : List ℤ) :
    e.normalize.evalInt x y = e.evalInt x y := by
  have h := congrArg (eval (Sum.elim x.get y.get)) (toMvPolynomial_normalize x.length y.length e)
  simpa only [eval_toMvPolynomial, List.ofFn_get] using h

@[simp]
theorem evalNat_normalize (e : PolyCode) (x y : List ℕ) :
    e.normalize.evalNat x y = e.evalNat x y :=
  evalInt_normalize e (x.map Nat.cast) (y.map Nat.cast)

/-- Primitive-recursiveness of multiplying two expanded monomial lists. -/
private theorem primrec₂_mulMonomList : Primrec₂ mulMonomList := by
  have hmul : Primrec fun p : Monom × Monom => mulMonom p.1 p.2 :=
    (Primrec.int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      ((Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.list_map Primrec.list_product (hmul.comp Primrec.snd).to₂).to₂

private theorem primrec_toMonomialList : Primrec toMonomialList :=
  (primrec₂_of_rec (fun (_ : Unit) (e : PolyCode) => e.toMonomialList)
    (fc := fun _ c => if c = 0 then [] else [(c, [], [])])
    (ff := fun _ i => [(1, [i], [])])
    (fw := fun _ j => [(1, [], [j])])
    (fa := fun _ l₁ l₂ => l₁ ++ l₂)
    (fm := fun _ l₁ l₂ => mulMonomList l₁ l₂)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (0 : ℤ)))
      (Primrec.const [])
      (Primrec.list_cons.comp
        (Primrec.snd.pair (Primrec.const (([] : List ℕ), ([] : List ℕ))))
        (Primrec.const []))).to₂
    (Primrec.list_cons.comp
      ((Primrec.const (1 : ℤ)).pair
        ((Primrec.list_cons.comp Primrec.snd (Primrec.const [])).pair (Primrec.const [])))
      (Primrec.const [])).to₂
    (Primrec.list_cons.comp
      ((Primrec.const (1 : ℤ)).pair
        ((Primrec.const []).pair (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
      (Primrec.const [])).to₂
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (primrec₂_mulMonomList.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).comp (Primrec.const ()) .id

/-- Recursive normalization of coded polynomials is primitive recursive. -/
theorem primrec_normalize : Primrec normalize := by
  have hprod (f : ℕ → PolyCode) (hf : Primrec f) :
      Primrec fun l : List ℕ =>
        l.foldr (fun (i : ℕ) (acc : PolyCode) => .mul (f i) acc) (.const 1) :=
    Primrec.list_foldr .id (Primrec.const (const 1))
      (primrec₂_mul.comp (hf.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hmonom : Primrec monomToCode :=
    primrec₂_mul.comp (primrec_const.comp Primrec.fst)
      (primrec₂_mul.comp ((hprod free primrec_free).comp (Primrec.fst.comp Primrec.snd))
        ((hprod witness primrec_witness).comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldr primrec_toMonomialList (Primrec.const (const 0))
    (primrec₂_add.comp (hmonom.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Substitutes an integer constant `c` for the first free variable (`free 0`) and shifts all
remaining free variables down by one. -/
def substFree0 (c : ℤ) : PolyCode → PolyCode
  | .const d => .const d
  | .free 0 => .const c
  | .free (i + 1) => .free i
  | .witness j => .witness j
  | .add p q => .add (p.substFree0 c) (q.substFree0 c)
  | .mul p q => .mul (p.substFree0 c) (q.substFree0 c)

@[simp]
theorem substFree0_const (c d : ℤ) : (const d).substFree0 c = const d := (rfl)

@[simp]
theorem substFree0_free_zero (c : ℤ) : (free 0).substFree0 c = const c := (rfl)

@[simp]
theorem substFree0_free_succ (c : ℤ) (i : ℕ) : (free (i + 1)).substFree0 c = free i := (rfl)

@[simp]
theorem substFree0_witness (c : ℤ) (j : ℕ) : (witness j).substFree0 c = witness j := (rfl)

@[simp]
theorem substFree0_add (c : ℤ) (p q : PolyCode) :
    (add p q).substFree0 c = add (p.substFree0 c) (q.substFree0 c) := (rfl)

@[simp]
theorem substFree0_mul (c : ℤ) (p q : PolyCode) :
    (mul p q).substFree0 c = mul (p.substFree0 c) (q.substFree0 c) := (rfl)

/-- Substituting for the first free variable commutes with `PolyCode.neg`. -/
@[simp]
theorem substFree0_neg (c : ℤ) (p : PolyCode) :
    p.neg.substFree0 c = (p.substFree0 c).neg := (rfl)

/-- Substituting for the first free variable commutes with `PolyCode.sub`. -/
@[simp]
theorem substFree0_sub (c : ℤ) (p q : PolyCode) :
    (p.sub q).substFree0 c = (p.substFree0 c).sub (q.substFree0 c) := (rfl)

/-- Constant substitution for the first free variable is primitive recursive. -/
theorem primrec₂_substFree0 : Primrec₂ substFree0 :=
  primrec₂_of_rec substFree0
    (fc := fun _ d => const d)
    (ff := fun c i => Nat.casesOn i (const c) free)
    (fw := fun _ j => witness j)
    (fa := fun _ p q => add p q)
    (fm := fun _ p q => mul p q)
    (primrec_const.comp Primrec.snd).to₂
    (Primrec.nat_casesOn Primrec.snd (primrec_const.comp Primrec.fst)
      (primrec_free.comp Primrec.snd).to₂).to₂
    (primrec_witness.comp Primrec.snd).to₂
    (primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ _ => rfl) (fun _ i => by cases i <;> rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

@[simp]
theorem evalInt_substFree0 (c : ℤ) (e : PolyCode) (x y : List ℤ) :
    (e.substFree0 c).evalInt x y = e.evalInt (c :: x) y := by
  induction e with
  | const d => rfl
  | free i => cases i <;> simp [List.getD_eq_getElem?_getD]
  | witness j => rfl
  | add p q hp hq => simp [hp, hq]
  | mul p q hp hq => simp [hp, hq]

@[simp]
theorem evalNat_substFree0 (c : ℕ) (e : PolyCode) (x y : List ℕ) :
    (e.substFree0 c).evalNat x y = e.evalNat (c :: x) y := by
  simp [evalNat]

/-- Evaluation of `substFree0 c e` agrees with evaluating `e` with `c` prepended to the free
variable assignment. -/
theorem eval_toMvPolynomial_substFree0 {n m : ℕ} (c : ℤ) (e : PolyCode)
    (x : Fin n → ℤ) (y : Fin m → ℤ) :
    eval (Sum.elim x y) ((e.substFree0 c).toMvPolynomial n m) =
      eval (Sum.elim (Fin.cons c x) y) (e.toMvPolynomial (n + 1) m) := by
  rw [eval_toMvPolynomial, eval_toMvPolynomial, evalInt_substFree0, List.ofFn_cons]

/-- Natural-tuple evaluation of `substFree0 c e` agrees with evaluating `e` with `c` prepended
to the free variable assignment. -/
theorem eval_toMvPolynomial_nat_substFree0 {n m : ℕ} (c : ℕ) (e : PolyCode)
    (x : Fin n → ℕ) (y : Fin m → ℕ) :
    eval (Nat.cast ∘ Sum.elim x y) ((e.substFree0 c).toMvPolynomial n m) =
      eval (Nat.cast ∘ Sum.elim (Fin.cons c x) y) (e.toMvPolynomial (n + 1) m) := by
  rw [Sum.comp_elim, Sum.comp_elim, Fin.comp_cons, eval_toMvPolynomial_substFree0]

end TauCeti.PolyCode
