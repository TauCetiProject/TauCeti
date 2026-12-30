/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
import Mathlib.Data.List.GetD
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Effective coding of integer polynomials and witness search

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
  constructors, a primitive-recursive structural recursion principle `PolyCode.primrec_rec`, and
  primitive-recursiveness of evaluation;
* recursive normalization `PolyCode.normalize` (expanding into a sum of monomial products,
  satisfying `PolyCode.IsNormalForm`) and substitution of an integer constant for the first free
  variable `PolyCode.substFree0`, both primitive recursive and preserving semantics;
* uniform witness search showing that existential natural and integer-system solvability of
  coded polynomials is recursively enumerable, yielding `Dioph.rePred` and the effective reverse
  translation `TauCeti.exists_primrec_polyCodeToCode`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
* `Mathlib.Computability.PartrecCode` (M. M. Carneiro): `PolyCode.encodeCode`,
  `PolyCode.ofNatCode`, and `PolyCode.primrec_rec` are modeled on `Nat.Partrec.Code.encodeCode`,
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

/-- Subtraction of coded polynomials, encoded as `p + (-1) * q`. -/
def sub (p q : PolyCode) : PolyCode :=
  .add p (.neg q)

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

private theorem div_mod_five_tag (q r : ℕ) (hr : r < 5) :
    (5 * q + r) / 5 = q ∧ (5 * q + r) % 5 = r :=
  (Nat.div_mod_unique (by decide : 0 < 5)).mpr ⟨Nat.add_comm r (5 * q), hr⟩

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
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hmod with h | h | h | h | h
    · simp only [h, ↓reduceDIte, encodeCode, Denumerable.encode_ofNat]; omega
    · simp only [h, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, encodeCode]; omega
    · simp only [h, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte,
        encodeCode]
      omega
    · have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      simp only [h, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte, encodeCode,
        ih _ (unpair_div_five_left_lt hpos), ih _ (unpair_div_five_right_lt hpos), Nat.pair_unpair]
      omega
    · have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      simp only [h, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceDIte, encodeCode,
        ih _ (unpair_div_five_left_lt hpos), ih _ (unpair_div_five_right_lt hpos), Nat.pair_unpair]
      omega

/-- Round-trip identity `ofNatCode (encodeCode e) = e`. -/
@[simp]
theorem ofNatCode_encodeCode (e : PolyCode) : ofNatCode (encodeCode e) = e := by
  induction e with
  | const c =>
    have ⟨hd, hm⟩ := div_mod_five_tag (Encodable.encode c) 0 (by decide)
    rw [ofNatCode, encodeCode]
    simp only [Nat.add_zero] at hd hm
    simp only [hm, hd, ↓reduceDIte, Denumerable.ofNat_encode]
  | free i =>
    have ⟨hd, hm⟩ := div_mod_five_tag i 1 (by decide)
    rw [ofNatCode, encodeCode]
    simp only [hm, hd, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
  | witness j =>
    have ⟨hd, hm⟩ := div_mod_five_tag j 2 (by decide)
    rw [ofNatCode, encodeCode]
    simp only [hm, hd, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
  | add p q hp hq =>
    have ⟨hd, hm⟩ := div_mod_five_tag (Nat.pair (encodeCode p) (encodeCode q)) 3 (by decide)
    rw [ofNatCode, encodeCode]
    simp only [hm, hd, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte, Nat.unpair_pair, hp, hq]
  | mul p q hp hq =>
    have ⟨hd, hm⟩ := div_mod_five_tag (Nat.pair (encodeCode p) (encodeCode q)) 4 (by decide)
    rw [ofNatCode, encodeCode]
    simp only [hm, hd, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte, Nat.unpair_pair, hp, hq]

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
theorem primrec_add : Primrec₂ add :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3)).to₂.of_eq fun p q => (encode_add p q).symm

/-- The constructor `PolyCode.mul` is primitive recursive. -/
theorem primrec_mul : Primrec₂ mul :=
  Primrec₂.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 4)).to₂.of_eq fun p q => (encode_mul p q).symm

/-- Negation `PolyCode.neg` is primitive recursive. -/
theorem primrec_neg : Primrec neg :=
  primrec_mul.comp (Primrec.const (const (-1))) .id

/-- Subtraction `PolyCode.sub` is primitive recursive. -/
theorem primrec_sub : Primrec₂ sub :=
  primrec_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)

/-- One strong-recursion step for `PolyCode.primrec_rec`, decoding the tag modulo `5`. -/
private def recStep {α σ : Type*} (fc : α → ℤ → σ) (ff fw : α → ℕ → σ)
    (fa fm : α → σ → σ → σ) (a : α) (L : List σ) : Option σ :=
  let q := L.length / 5
  match L.length % 5 with
  | 0 => some (fc a (Denumerable.ofNat ℤ q))
  | 1 => some (ff a q)
  | 2 => some (fw a q)
  | 3 => (L[q.unpair.1]?).bind fun r₁ => (L[q.unpair.2]?).map fun r₂ => fa a r₁ r₂
  | _ => (L[q.unpair.1]?).bind fun r₁ => (L[q.unpair.2]?).map fun r₂ => fm a r₁ r₂

/-- The step function `recStep` is primitive recursive. -/
private theorem primrec_recStep {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fc : α → ℤ → σ} {ff fw : α → ℕ → σ} {fa fm : α → σ → σ → σ}
    (hc : Primrec₂ fc) (hf : Primrec₂ ff) (hw : Primrec₂ fw)
    (ha : Primrec fun p : α × σ × σ => fa p.1 p.2.1 p.2.2)
    (hm : Primrec fun p : α × σ × σ => fm p.1 p.2.1 p.2.2) :
    Primrec₂ (recStep fc ff fw fa fm) := by
  let combine (op : α → σ → σ → σ) (a : α) (L : List σ) (q : ℕ) : Option σ :=
    (L[q.unpair.1]?).bind fun r₁ => (L[q.unpair.2]?).map fun r₂ => op a r₁ r₂
  have hcomb {op : α → σ → σ → σ}
      (hop : Primrec fun p : α × σ × σ => op p.1 p.2.1 p.2.2) :
      Primrec fun p : (α × List σ) × ℕ => combine op p.1.1 p.1.2 p.2 :=
    Primrec.option_bind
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
    dsimp only [recStep, combine]
    have hmod : L.length % 5 = 0 ∨ L.length % 5 = 1 ∨ L.length % 5 = 2 ∨
        L.length % 5 = 3 ∨ L.length % 5 = 4 := by omega
    rcases hmod with h | h | h | h | h <;> simp [h]

/-- Primitive-recursive structural recursion on `PolyCode`, with a parameter `a : α`. -/
theorem primrec_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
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
    Primrec.nat_strong_rec recOf (primrec_recStep hc hf hw ha hm) fun a n => by
      have hlen : ((List.range n).map (recOf a)).length = n := by simp
      have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      dsimp only [recStep, recOf]
      rw [hlen, ofNat_eq_ofNatCode, ofNatCode]
      rcases hmod with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
        simp [h, List.getElem?_range (unpair_div_five_left_lt hpos),
          List.getElem?_range (unpair_div_five_right_lt hpos), ofNat_eq_ofNatCode]
      · have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
        simp [h, List.getElem?_range (unpair_div_five_left_lt hpos),
          List.getElem?_range (unpair_div_five_right_lt hpos), ofNat_eq_ofNatCode]
  exact (hrec.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).to₂.of_eq fun a e => by
    simp [recOf]

/-- Integer evaluation of coded polynomials is primitive recursive. -/
theorem primrec_evalInt :
    Primrec fun p : PolyCode × List ℤ × List ℤ => p.1.evalInt p.2.1 p.2.2 := by
  have h := primrec_rec (α := List ℤ × List ℤ) (σ := ℤ)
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
  exact (h.comp Primrec.snd Primrec.fst).of_eq fun ⟨e, x, y⟩ => by
    induction e with
    | const c => rfl
    | free i => rfl
    | witness j => rfl
    | add p q hp hq => exact congrArg₂ (· + ·) hp hq
    | mul p q hp hq => exact congrArg₂ (· * ·) hp hq

/-- Natural-number evaluation of coded polynomials is primitive recursive. -/
theorem primrec_evalNat :
    Primrec fun p : PolyCode × List ℕ × List ℕ => p.1.evalNat p.2.1 p.2.2 :=
  primrec_evalInt.comp <| Primrec.fst.pair <|
    (Primrec.list_map (Primrec.fst.comp Primrec.snd)
      (Primrec.int_natCast.comp Primrec.snd).to₂).pair
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.int_natCast.comp Primrec.snd).to₂)

/-! ### Recursive normalization and constant substitution -/

/-- A right-associated product of free variables terminated by `const 1`. -/
inductive IsFreeProd : PolyCode → Prop
  | one : IsFreeProd (.const 1)
  | mul_free (i : ℕ) {p : PolyCode} : IsFreeProd p → IsFreeProd (.mul (.free i) p)

/-- A right-associated product of witness variables terminated by `const 1`. -/
inductive IsWitnessProd : PolyCode → Prop
  | one : IsWitnessProd (.const 1)
  | mul_witness (j : ℕ) {p : PolyCode} : IsWitnessProd p → IsWitnessProd (.mul (.witness j) p)

/-- A monomial term `const c * (fs * ws)` with free-variable block `fs` and witness-variable
block `ws`. -/
inductive IsMonomial : PolyCode → Prop
  | mk (c : ℤ) {fs ws : PolyCode} :
      IsFreeProd fs → IsWitnessProd ws → IsMonomial (.mul (.const c) (.mul fs ws))

/-- A right-associated sum of monomial terms terminated by `const 0`. -/
inductive IsNormalForm : PolyCode → Prop
  | zero : IsNormalForm (.const 0)
  | add {m p : PolyCode} : IsMonomial m → IsNormalForm p → IsNormalForm (.add m p)

private abbrev Monom := ℤ × List ℕ × List ℕ

private def toMonomialList : PolyCode → List Monom
  | .const c => if c = 0 then [] else [(c, [], [])]
  | .free i => [(1, [i], [])]
  | .witness j => [(1, [], [j])]
  | .add p q => p.toMonomialList ++ q.toMonomialList
  | .mul p q =>
    p.toMonomialList.flatMap fun m₁ =>
      q.toMonomialList.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2)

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

private theorem isMonomial_monomToCode (m : Monom) : (monomToCode m).IsMonomial := by
  have hfree (l : List ℕ) :
      IsFreeProd (l.foldr (fun i acc => .mul (.free i) acc) (.const 1)) := by
    induction l with
    | nil => exact .one
    | cons i _ ih => exact .mul_free i ih
  have hwit (l : List ℕ) :
      IsWitnessProd (l.foldr (fun j acc => .mul (.witness j) acc) (.const 1)) := by
    induction l with
    | nil => exact .one
    | cons j _ ih => exact .mul_witness j ih
  exact .mk m.1 (hfree m.2.1) (hwit m.2.2)

private theorem isNormalForm_ofMonomialList (l : List Monom) :
    (ofMonomialList l).IsNormalForm := by
  induction l with
  | nil => exact .zero
  | cons m _ ih => exact .add (isMonomial_monomToCode m) ih

/-- Every normalized polynomial satisfies `PolyCode.IsNormalForm`. -/
theorem isNormalForm_normalize (e : PolyCode) : e.normalize.IsNormalForm :=
  isNormalForm_ofMonomialList e.toMonomialList

private theorem sum_flatMap_monom_mul {R : Type*} [NonUnitalNonAssocSemiring R] (f : Monom → R)
    (hf : ∀ m₁ m₂ : Monom,
      f (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2) = f m₁ * f m₂)
    (l₁ l₂ : List Monom) :
    ((l₁.flatMap fun m₁ =>
        l₂.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2)).map f).sum =
      (l₁.map f).sum * (l₂.map f).sum := by
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, hf, List.sum_map_mul_left, List.sum_map_mul_right]

private theorem toMvPolynomial_monomToCode (n m : ℕ) (t : Monom) :
    (monomToCode t).toMvPolynomial n m =
      C t.1 * ((t.2.1.map fun i => (free i).toMvPolynomial n m).prod *
        (t.2.2.map fun j => (witness j).toMvPolynomial n m).prod) := by
  have hfold (f : ℕ → PolyCode) (l : List ℕ) :
      (l.foldr (fun (i : ℕ) (acc : PolyCode) => .mul (f i) acc) (.const 1)).toMvPolynomial n m =
        (l.map fun i => (f i).toMvPolynomial n m).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  simp [monomToCode, hfold]

private theorem toMvPolynomial_ofMonomialList (n m : ℕ) (l : List Monom) :
    (ofMonomialList l).toMvPolynomial n m =
      (l.map fun t => (monomToCode t).toMvPolynomial n m).sum := by
  induction l with
  | nil => simp [ofMonomialList]
  | cons t l ih =>
    simp only [ofMonomialList, List.foldr_cons, toMvPolynomial_add, List.map_cons, List.sum_cons]
    simp only [ofMonomialList] at ih
    rw [ih]

@[simp]
theorem toMvPolynomial_normalize (n m : ℕ) (e : PolyCode) :
    e.normalize.toMvPolynomial n m = e.toMvPolynomial n m := by
  let evalM (t : Monom) : MvPolynomial (Fin n ⊕ Fin m) ℤ := (monomToCode t).toMvPolynomial n m
  have hmul : ∀ m₁ m₂ : Monom,
      evalM (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2) =
        evalM m₁ * evalM m₂ :=
    fun m₁ m₂ => by
      simp only [evalM, toMvPolynomial_monomToCode, List.map_append, List.prod_append, map_mul]
      ring
  have hmain : (e.toMonomialList.map evalM).sum = e.toMvPolynomial n m := by
    induction e with
    | const c =>
      by_cases hc : c = 0 <;> simp [toMonomialList, evalM, toMvPolynomial_monomToCode, hc]
    | free i => simp [toMonomialList, evalM, toMvPolynomial_monomToCode]
    | witness j => simp [toMonomialList, evalM, toMvPolynomial_monomToCode]
    | add p q hp hq => simp [toMonomialList, List.map_append, List.sum_append, hp, hq]
    | mul p q hp hq =>
      simp only [toMonomialList, sum_flatMap_monom_mul evalM hmul, hp, hq, toMvPolynomial_mul]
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
private theorem primrec_mulMonomList :
    Primrec fun p : Unit × List Monom × List Monom =>
      p.2.1.flatMap fun m₁ =>
        p.2.2.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2) := by
  have hm1 : Primrec fun q : ((Unit × List Monom × List Monom) × Monom) × Monom => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hm2 : Primrec fun q : ((Unit × List Monom × List Monom) × Monom) × Monom => q.2 :=
    Primrec.snd
  have hcomb :
      Primrec₂ fun (p : (Unit × List Monom × List Monom) × Monom) (m₂ : Monom) =>
        (p.2.1 * m₂.1, p.2.2.1 ++ m₂.2.1, p.2.2.2 ++ m₂.2.2) :=
    ((Primrec.int_mul.comp (Primrec.fst.comp hm1) (Primrec.fst.comp hm2)).pair
      ((Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp hm1))
          (Primrec.fst.comp (Primrec.snd.comp hm2))).pair
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp hm1))
          (Primrec.snd.comp (Primrec.snd.comp hm2))))).to₂
  have hinner : Primrec₂ fun (a : Unit × List Monom × List Monom) (m₁ : Monom) =>
      a.2.2.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2) :=
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hcomb).to₂
  exact Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hinner

private theorem primrec_toMonomialList : Primrec toMonomialList := by
  have h := primrec_rec (α := Unit) (σ := List Monom)
    (fc := fun _ c => if c = 0 then [] else [(c, [], [])])
    (ff := fun _ i => [(1, [i], [])])
    (fw := fun _ j => [(1, [], [j])])
    (fa := fun _ l₁ l₂ => l₁ ++ l₂)
    (fm := fun _ l₁ l₂ => l₁.flatMap fun m₁ =>
      l₂.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2))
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
    primrec_mulMonomList
  exact (h.comp (Primrec.const ()) .id).of_eq fun e => by
    induction e with
    | const c => rfl
    | free i => rfl
    | witness j => rfl
    | add p q hp hq => exact congrArg₂ (· ++ ·) hp hq
    | mul p q hp hq =>
      simp only [toMonomialList]
      exact congrArg₂
        (fun a b => a.flatMap fun m₁ =>
          b.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2)) hp hq

/-- Recursive normalization of coded polynomials is primitive recursive. -/
theorem primrec_normalize : Primrec normalize := by
  have hprod (f : ℕ → PolyCode) (hf : Primrec f) :
      Primrec fun l : List ℕ =>
        l.foldr (fun (i : ℕ) (acc : PolyCode) => .mul (f i) acc) (.const 1) :=
    Primrec.list_foldr .id (Primrec.const (const 1))
      (primrec_mul.comp (hf.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hmonom : Primrec monomToCode :=
    primrec_mul.comp (primrec_const.comp Primrec.fst)
      (primrec_mul.comp ((hprod free primrec_free).comp (Primrec.fst.comp Primrec.snd))
        ((hprod witness primrec_witness).comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldr primrec_toMonomialList (Primrec.const (const 0))
    (primrec_add.comp (hmonom.comp (Primrec.fst.comp Primrec.snd))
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

/-- Constant substitution for the first free variable is primitive recursive. -/
theorem primrec_substFree0 : Primrec₂ substFree0 := by
  have h := primrec_rec (α := ℤ) (σ := PolyCode)
    (fc := fun _ d => const d)
    (ff := fun c i => Nat.casesOn i (const c) free)
    (fw := fun _ j => witness j)
    (fa := fun _ p q => add p q)
    (fm := fun _ p q => mul p q)
    (primrec_const.comp Primrec.snd).to₂
    (Primrec.nat_casesOn Primrec.snd (primrec_const.comp Primrec.fst)
      (primrec_free.comp Primrec.snd).to₂).to₂
    (primrec_witness.comp Primrec.snd).to₂
    (primrec_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (primrec_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact h.of_eq fun c e => by
    induction e with
    | const d => rfl
    | free i => cases i <;> rfl
    | witness j => rfl
    | add p q hp hq => simp [hp, hq]
    | mul p q hp hq => simp [hp, hq]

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

/-! ### Uniform witness search -/

private theorem exists_length_eq_iff_exists_ofFn {α : Type*} {m : ℕ} {P : List α → Prop} :
    (∃ l : List α, l.length = m ∧ P l) ↔ ∃ y : Fin m → α, P (List.ofFn y) := by
  rw [List.exists_iff_exists_tuple]
  simp only [List.length_ofFn]
  exact ⟨fun ⟨_, y, rfl, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨m, y, rfl, hy⟩⟩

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
    exists_length_eq_iff_exists_ofFn.trans <|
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
    exists_length_eq_iff_exists_ofFn.trans <|
      exists_congr fun y => forall₂_congr fun e _ =>
        iff_of_eq (congrArg (· = 0) (eval_toMvPolynomial e x y).symm)

end PolyCode

/-- Integer solvability of any finite system of multivariate integer polynomials is recursively
enumerable. -/
theorem rePred_exists_fin_mvPolynomial_int {n m : ℕ} {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j, eval (Sum.elim x y) (p j) = 0 := by
  obtain ⟨s, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  choose e he using fun k : Fin s => (p (σ.symm k)).exists_polyCode
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ,
        ∀ c ∈ List.ofFn e, eval (Sum.elim x y) (c.toMvPolynomial n m) = 0 :=
    (PolyCode.rePred_exists_fin_int_system n).comp
      ((Computable.const (List.ofFn e, m)).pair Computable.id)
  refine REPred.of_eq hre fun x => exists_congr fun y => ?_
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, he]
  exact σ.symm.forall_congr_right (q := fun j => eval (Sum.elim x y) (p j) = 0)

/-- The reverse translation of the theorem of Matiyasevich, Robinson, Davis and Putnam is
primitive recursive in the polynomial code and witness arity. Here `Encodable.encode (List.ofFn x)`
is the encoding of `Fin n → ℕ` induced by `Primcodable.finArrow`. -/
theorem exists_primrec_polyCodeToCode (n : ℕ) :
    ∃ g : PolyCode × ℕ → Nat.Partrec.Code, Primrec g ∧
      ∀ (e : PolyCode) (m : ℕ) (x : Fin n → ℕ),
        ((g (e, m)).eval (Encodable.encode (List.ofFn x))).Dom ↔
          ∃ y : Fin m → ℕ,
            eval (Nat.cast ∘ Sum.elim x y) (e.toMvPolynomial n m) = 0 := by
  have hp : Partrec fun p : (PolyCode × ℕ) × (Fin n → ℕ) =>
      Part.assert (∃ y : Fin p.1.2 → ℕ,
        eval (Nat.cast ∘ Sum.elim p.2 y) (p.1.1.toMvPolynomial n p.1.2) = 0)
        fun _ => Part.some 0 :=
    (PolyCode.rePred_exists_fin_nat n).map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
  refine ⟨fun em => Nat.Partrec.Code.curry c (Encodable.encode em),
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode,
    fun e m x => ?_⟩
  rw [Nat.Partrec.Code.eval_curry, hc]
  dsimp only
  let : Encodable (Fin n → ℕ) := Primcodable.finArrow.toEncodable
  rw [← Primcodable.encode_finArrow x, ← Encodable.encode_prod_val]
  simp [Part.dom_iff_mem, Encodable.encodek]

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
