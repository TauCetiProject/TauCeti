/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
import TauCeti.Computability.Primrec.Int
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
* recursive normalization `PolyCode.normalize` (expanding into a sum of monomial products) and
  substitution of an integer constant for the first free variable `PolyCode.substFree0`, both
  primitive recursive and preserving semantics;
* uniform witness search showing that existential natural and integer-system solvability of
  coded polynomials is recursively enumerable, yielding `Dioph.rePred` and the effective reverse
  translation `TauCeti.exists_primrec_polyCodeToCode`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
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
  simp [evalNat, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> rfl

@[simp]
theorem evalNat_witness (j : ℕ) (x y : List ℕ) :
    (witness j).evalNat x y = (y.getD j 0 : ℤ) := by
  simp [evalNat, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases y[j]? <;> rfl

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
  have h : ((Nat.cast : ℕ → ℤ) ∘ Sum.elim x y) =
      Sum.elim ((Nat.cast : ℕ → ℤ) ∘ x) ((Nat.cast : ℕ → ℤ) ∘ y) := by
    ext (_ | _) <;> rfl
  rw [h, eval_toMvPolynomial]
  simp [evalNat, List.map_ofFn]

/-- Every multivariate integer polynomial in `Fin n ⊕ Fin m` is represented by some
`PolyCode`. -/
theorem exists_toMvPolynomial_eq {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ e : PolyCode, e.toMvPolynomial n m = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨const c, rfl⟩
  | add p q hp hq =>
    obtain ⟨ep, rfl⟩ := hp
    obtain ⟨eq, rfl⟩ := hq
    exact ⟨add ep eq, rfl⟩
  | mul_X p v hp =>
    obtain ⟨ep, rfl⟩ := hp
    rcases v with i | j
    · exact ⟨mul ep (free i.val), by simp [i.isLt]⟩
    · exact ⟨mul ep (witness j.val), by simp [j.isLt]⟩

/-! ### Encoding and primitive-recursive recursion -/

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
    have h₁ : (n / 5).unpair.1 < n := by
      have := Nat.unpair_left_le (n / 5); have := Nat.div_add_mod n 5; omega
    have h₂ : (n / 5).unpair.2 < n := by
      have := Nat.unpair_right_le (n / 5); have := Nat.div_add_mod n 5; omega
    .add (ofNatCode (n / 5).unpair.1) (ofNatCode (n / 5).unpair.2)
  else
    have h₁ : (n / 5).unpair.1 < n := by
      have := Nat.unpair_left_le (n / 5); have := Nat.div_add_mod n 5; omega
    have h₂ : (n / 5).unpair.2 < n := by
      have := Nat.unpair_right_le (n / 5); have := Nat.div_add_mod n 5; omega
    .mul (ofNatCode (n / 5).unpair.1) (ofNatCode (n / 5).unpair.2)
termination_by n

/-- Round-trip identity `encodeCode (ofNatCode n) = n`. -/
theorem encodeCode_ofNatCode : ∀ n : ℕ, encodeCode (ofNatCode n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ofNatCode]
    have := Nat.div_add_mod n 5
    have hlt₁ : 3 ≤ n % 5 → (n / 5).unpair.1 < n := fun _ => by
      have := Nat.unpair_left_le (n / 5); omega
    have hlt₂ : 3 ≤ n % 5 → (n / 5).unpair.2 < n := fun _ => by
      have := Nat.unpair_right_le (n / 5); omega
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hmod with h | h | h | h | h
    · simp only [h, ↓reduceDIte, encodeCode, Denumerable.encode_ofNat]; omega
    · simp only [h, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, encodeCode]; omega
    · simp only [h, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte,
        encodeCode]
      omega
    · simp only [h, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte, encodeCode,
        ih _ (hlt₁ (by omega)), ih _ (hlt₂ (by omega)), Nat.pair_unpair]
      omega
    · simp only [h, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceDIte, encodeCode,
        ih _ (hlt₁ (by omega)), ih _ (hlt₂ (by omega)), Nat.pair_unpair]
      omega

/-- Round-trip identity `ofNatCode (encodeCode e) = e`. -/
theorem ofNatCode_encodeCode (e : PolyCode) : ofNatCode (encodeCode e) = e := by
  induction e with
  | const c =>
    rw [ofNatCode]
    simp only [encodeCode, show 5 * Encodable.encode c % 5 = 0 by omega,
      show 5 * Encodable.encode c / 5 = Encodable.encode c by omega, ↓reduceDIte]
    exact congrArg const (Denumerable.ofNat_encode c)
  | free i =>
    rw [ofNatCode]
    simp only [encodeCode, show (5 * i + 1) % 5 = 1 by omega,
      show (5 * i + 1) / 5 = i by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
  | witness j =>
    rw [ofNatCode]
    simp only [encodeCode, show (5 * j + 2) % 5 = 2 by omega,
      show (5 * j + 2) / 5 = j by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte]
  | add p q hp hq =>
    rw [ofNatCode]
    simp only [encodeCode,
      show (5 * Nat.pair (encodeCode p) (encodeCode q) + 3) % 5 = 3 by omega,
      show (5 * Nat.pair (encodeCode p) (encodeCode q) + 3) / 5 =
        Nat.pair (encodeCode p) (encodeCode q) by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
      ↓reduceDIte, Nat.unpair_pair, hp, hq]
  | mul p q hp hq =>
    rw [ofNatCode]
    simp only [encodeCode,
      show (5 * Nat.pair (encodeCode p) (encodeCode q) + 4) % 5 = 4 by omega,
      show (5 * Nat.pair (encodeCode p) (encodeCode q) + 4) / 5 =
        Nat.pair (encodeCode p) (encodeCode q) by omega,
      show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, ↓reduceDIte, Nat.unpair_pair, hp, hq]

instance instDenumerable : Denumerable PolyCode :=
  Denumerable.mk'
    { toFun := encodeCode
      invFun := ofNatCode
      left_inv := ofNatCode_encodeCode
      right_inv := encodeCode_ofNatCode }

private theorem encode_const (c : ℤ) :
    Encodable.encode (const c) = 5 * Encodable.encode c := (rfl)

private theorem encode_free (i : ℕ) : Encodable.encode (free i) = 5 * i + 1 := (rfl)

private theorem encode_witness (j : ℕ) : Encodable.encode (witness j) = 5 * j + 2 := (rfl)

private theorem encode_add (p q : PolyCode) :
    Encodable.encode (add p q) = 5 * Nat.pair (Encodable.encode p) (Encodable.encode q) + 3 := (rfl)

private theorem encode_mul (p q : PolyCode) :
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
      rw [hlen]
      -- Unfold `Denumerable.ofNat PolyCode n` to `ofNatCode n` to step the strong recursion.
      change _ = some (PolyCode.rec (motive := fun _ => σ) (fc a) (ff a) (fw a)
        (fun _ _ r₁ r₂ => fa a r₁ r₂) (fun _ _ r₁ r₂ => fm a r₁ r₂) (ofNatCode n))
      rw [ofNatCode]
      have := Nat.div_add_mod n 5
      have hlt₁ : 3 ≤ n % 5 → (n / 5).unpair.1 < n := fun _ => by
        have := Nat.unpair_left_le (n / 5); omega
      have hlt₂ : 3 ≤ n % 5 → (n / 5).unpair.2 < n := fun _ => by
        have := Nat.unpair_right_le (n / 5); omega
      rcases hmod with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h, List.getElem?_range (hlt₁ (by omega)), List.getElem?_range (hlt₂ (by omega))]
        rfl
      · simp [h, List.getElem?_range (hlt₁ (by omega)), List.getElem?_range (hlt₂ (by omega))]
        rfl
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

private abbrev Monom := ℤ × List ℕ × List ℕ

private def evalMonom (m : Monom) (x y : List ℤ) : ℤ :=
  m.1 * (m.2.1.map fun i => x.getD i 0).prod * (m.2.2.map fun j => y.getD j 0).prod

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
preserving evaluation and the ordering of free and witness variables. -/
def normalize (e : PolyCode) : PolyCode :=
  ofMonomialList e.toMonomialList

private theorem evalInt_monomToCode (m : Monom) (x y : List ℤ) :
    (monomToCode m).evalInt x y = evalMonom m x y := by
  have hfold (f : ℕ → PolyCode) (l : List ℕ) :
      (l.foldr (fun (i : ℕ) (acc : PolyCode) => .mul (f i) acc) (.const 1)).evalInt x y =
        (l.map fun i => (f i).evalInt x y).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  simp [monomToCode, evalMonom, hfold, mul_assoc]

private theorem evalInt_ofMonomialList (l : List Monom) (x y : List ℤ) :
    (ofMonomialList l).evalInt x y = (l.map fun m => evalMonom m x y).sum := by
  induction l with
  | nil => simp [ofMonomialList]
  | cons m l ih =>
    rw [ofMonomialList, List.foldr_cons, evalInt_add, evalInt_monomToCode,
      List.map_cons, List.sum_cons, ← ofMonomialList, ih]

private theorem sum_flatMap_monom_mul {R : Type*} [CommSemiring R] (f : Monom → R)
    (hf : ∀ m₁ m₂ : Monom,
      f (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2) = f m₁ * f m₂)
    (l₁ l₂ : List Monom) :
    ((l₁.flatMap fun m₁ =>
        l₂.map fun m₂ => (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2)).map f).sum =
      (l₁.map f).sum * (l₂.map f).sum := by
  induction l₁ with
  | nil => simp
  | cons m₁ l₁ ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, add_mul, ih, List.map_map]
    congr 1
    have hinner : ∀ l : List Monom,
        (l.map (f ∘ fun m₂ =>
          (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2))).sum =
          f m₁ * (l.map f).sum := fun l => by
      induction l with
      | nil => simp
      | cons m₂ l₂ ih₂ =>
        rw [List.map_cons, List.sum_cons, ih₂, Function.comp_apply, hf,
          List.map_cons, List.sum_cons, mul_add]
    exact hinner l₂

private theorem evalInt_toMonomialList (e : PolyCode) (x y : List ℤ) :
    (e.toMonomialList.map fun m => evalMonom m x y).sum = e.evalInt x y := by
  have hmul : ∀ m₁ m₂ : Monom,
      evalMonom (m₁.1 * m₂.1, m₁.2.1 ++ m₂.2.1, m₁.2.2 ++ m₂.2.2) x y =
        evalMonom m₁ x y * evalMonom m₂ x y := fun m₁ m₂ => by
    simp only [evalMonom, List.map_append, List.prod_append]
    ring
  induction e with
  | const c => by_cases hc : c = 0 <;> simp [toMonomialList, evalMonom, hc]
  | free i => simp [toMonomialList, evalMonom]
  | witness j => simp [toMonomialList, evalMonom]
  | add p q hp hq => simp [toMonomialList, List.map_append, List.sum_append, hp, hq]
  | mul p q hp hq =>
    simp only [toMonomialList, sum_flatMap_monom_mul (fun m => evalMonom m x y) hmul, hp, hq,
      evalInt_mul]

@[simp]
theorem evalInt_normalize (e : PolyCode) (x y : List ℤ) :
    e.normalize.evalInt x y = e.evalInt x y := by
  rw [normalize, evalInt_ofMonomialList, evalInt_toMonomialList]

@[simp]
theorem evalNat_normalize (e : PolyCode) (x y : List ℕ) :
    e.normalize.evalNat x y = e.evalNat x y :=
  evalInt_normalize e (x.map Nat.cast) (y.map Nat.cast)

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
    rw [ofMonomialList, List.foldr_cons, toMvPolynomial_add, List.map_cons, List.sum_cons,
      ← ofMonomialList, ih]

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
  rw [normalize, toMvPolynomial_ofMonomialList]
  change (e.toMonomialList.map evalM).sum = e.toMvPolynomial n m
  induction e with
  | const c => by_cases hc : c = 0 <;> simp [toMonomialList, evalM, toMvPolynomial_monomToCode, hc]
  | free i => simp [toMonomialList, evalM, toMvPolynomial_monomToCode]
  | witness j => simp [toMonomialList, evalM, toMvPolynomial_monomToCode]
  | add p q hp hq => simp [toMonomialList, List.map_append, List.sum_append, hp, hq]
  | mul p q hp hq =>
    simp only [toMonomialList, sum_flatMap_monom_mul evalM hmul, hp, hq, toMvPolynomial_mul]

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

/-- Evaluation of `substFree0 c e` agrees with evaluating `e` with `c` prepended to the free
variable assignment. -/
theorem eval_toMvPolynomial_substFree0 {n m : ℕ} (c : ℤ) (e : PolyCode)
    (x : Fin n → ℤ) (y : Fin m → ℤ) :
    eval (Sum.elim x y) ((e.substFree0 c).toMvPolynomial n m) =
      eval (Sum.elim (Fin.cons c x) y) (e.toMvPolynomial (n + 1) m) := by
  rw [eval_toMvPolynomial, eval_toMvPolynomial, evalInt_substFree0, List.ofFn_succ,
    Fin.cons_zero]
  rfl

/-! ### Uniform witness search -/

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
  refine REPred.of_eq hre fun ⟨⟨e, m⟩, x⟩ => ?_
  constructor
  · rintro ⟨l, hl, heval⟩
    refine ⟨fun j => l.get (j.cast hl.symm), ?_⟩
    rw [eval_toMvPolynomial_nat]
    have hlist : List.ofFn (fun j : Fin m => l.get (j.cast hl.symm)) = l := by
      apply List.ext_getElem
      · simp [hl]
      · intro i h₁ h₂
        simp
    rw [hlist]
    exact heval
  · rintro ⟨y, hy⟩
    refine ⟨List.ofFn y, List.length_ofFn, ?_⟩
    rwa [← eval_toMvPolynomial_nat]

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
  refine REPred.of_eq hre fun ⟨⟨es, m⟩, x⟩ => ?_
  constructor
  · rintro ⟨l, hl, hall⟩
    refine ⟨fun j => l.get (j.cast hl.symm), fun e he => ?_⟩
    rw [eval_toMvPolynomial]
    have hlist : List.ofFn (fun j : Fin m => l.get (j.cast hl.symm)) = l := by
      apply List.ext_getElem
      · simp [hl]
      · intro i h₁ h₂
        simp
    rw [hlist]
    exact hall e he
  · rintro ⟨y, hy⟩
    refine ⟨List.ofFn y, List.length_ofFn, fun e he => ?_⟩
    rw [← eval_toMvPolynomial]
    exact hy e he

end PolyCode

/-- Integer solvability of any finite system of multivariate integer polynomials is recursively
enumerable. -/
theorem rePred_exists_fin_mvPolynomial_int {n m s : ℕ}
    (p : Fin s → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j, eval (Sum.elim x y) (p j) = 0 := by
  choose e he using fun j => PolyCode.exists_toMvPolynomial_eq (p j)
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ,
        ∀ c ∈ List.ofFn e, eval (Sum.elim x y) (c.toMvPolynomial n m) = 0 :=
    (PolyCode.rePred_exists_fin_int_system n).comp
      ((Computable.const (List.ofFn e, m)).pair Computable.id)
  refine REPred.of_eq hre fun x => exists_congr fun y => ?_
  simp [List.mem_ofFn, he]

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
  have henc : Encodable.encode (List.ofFn x) = Encodable.encode x :=
    congrArg Encodable.encode (List.Vector.toList_ofFn x).symm
  rw [henc, show Nat.pair (Encodable.encode (e, m)) (Encodable.encode x) =
      Encodable.encode ((e, m), x) from rfl]
  simp [Part.dom_iff_mem, Encodable.encodek]

end TauCeti

namespace Dioph

/-- **Diophantine sets are recursively enumerable.** Every Diophantine subset of `Fin n → ℕ` is
semidecidable, by searching for a natural witness tuple of the finite normal form. -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (d : Dioph S) : REPred fun x => x ∈ S := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  obtain ⟨e, rfl⟩ := TauCeti.PolyCode.exists_toMvPolynomial_eq p
  have hre : REPred fun x : Fin n → ℕ =>
      ∃ y : Fin m → ℕ, eval (Nat.cast ∘ Sum.elim x y) (e.toMvPolynomial n m) = 0 :=
    (TauCeti.PolyCode.rePred_exists_fin_nat n).comp
      ((Computable.const (e, m)).pair Computable.id)
  exact REPred.of_eq hre fun x => (hp x).symm

end Dioph
