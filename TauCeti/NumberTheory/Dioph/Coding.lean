/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Effective coding of integer polynomials and witness search

A bare `Poly` in Mathlib is a function accompanied by a propositional polynomiality proof, so it
provides no executable syntax tree. This file defines `TauCeti.IntPolyCode`, an explicit finite
syntax for integer-coefficient multivariate polynomials in separate free (`free i`) and witness
(`witness j`) variables indexed by `ℕ`, together with:

* a `Denumerable` encoding of `IntPolyCode` whose constructors are primitive recursive;
* a computable evaluator `IntPolyCode.eval` (and its natural-assignment wrapper
  `IntPolyCode.evalNat`) agreeing with `MvPolynomial.eval` under `IntPolyCode.toMvPolynomial`;
* uniform recursive enumerability of existential solvability over `ℕ` and `ℤ`
  (`IntPolyCode.rePred_exists_evalNat_eq_zero`, `IntPolyCode.rePred_exists_eval_eq_zero`,
  `IntPolyCode.rePred_exists_forall_eval_eq_zero`).

Combining this with the finite Diophantine normal form (`Dioph.exists_fin_mvPolynomial`) shows
that every Diophantine subset of `Fin n → ℕ` is recursively enumerable (`Dioph.rePred`), and that
every finite polynomial system over `ℤ` defines a recursively enumerable subset of `Fin n → ℤ`
(`TauCeti.rePred_exists_eval_int_eq_zero`).

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8.
-/

public section

namespace TauCeti

/-- Explicit finite syntax for integer-coefficient multivariate polynomials with separate free
variables (`free i`) and existential witness variables (`witness j`). -/
inductive IntPolyCode : Type
  | const (c : ℤ)
  | free (i : ℕ)
  | witness (j : ℕ)
  | add (a b : IntPolyCode)
  | sub (a b : IntPolyCode)
  | mul (a b : IntPolyCode)
  deriving DecidableEq

namespace IntPolyCode

instance : Inhabited IntPolyCode := ⟨.const 0⟩

/-- Encodes an `IntPolyCode` as a natural number, dispatching on the residue modulo `6`. -/
def encodeCode : IntPolyCode → ℕ
  | const c => 6 * Encodable.encode c
  | free i => 6 * i + 1
  | witness j => 6 * j + 2
  | add a b => 6 * Nat.pair (encodeCode a) (encodeCode b) + 3
  | sub a b => 6 * Nat.pair (encodeCode a) (encodeCode b) + 4
  | mul a b => 6 * Nat.pair (encodeCode a) (encodeCode b) + 5

/-- Decodes a natural number back into an `IntPolyCode`, inverse to `encodeCode`. -/
def ofNatCode (n : ℕ) : IntPolyCode :=
  let q := n / 6
  if _h0 : n % 6 = 0 then const (Denumerable.ofNat ℤ q)
  else if _h1 : n % 6 = 1 then free q
  else if _h2 : n % 6 = 2 then witness q
  else if _h3 : n % 6 = 3 then
    have : q.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
    have : q.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
    add (ofNatCode q.unpair.1) (ofNatCode q.unpair.2)
  else if _h4 : n % 6 = 4 then
    have : q.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
    have : q.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
    sub (ofNatCode q.unpair.1) (ofNatCode q.unpair.2)
  else
    have : q.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
    have : q.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
    mul (ofNatCode q.unpair.1) (ofNatCode q.unpair.2)
termination_by n

/-- `ofNatCode` is a left inverse to `encodeCode`. -/
theorem ofNatCode_encodeCode (c : IntPolyCode) : ofNatCode (encodeCode c) = c := by
  induction c with
  | const z =>
    rw [ofNatCode]
    simp only [encodeCode, show (6 * Encodable.encode z) % 6 = 0 by omega,
      show (6 * Encodable.encode z) / 6 = Encodable.encode z by omega, dite_true]
    exact congrArg const (Denumerable.ofNat_encode z)
  | free i =>
    rw [ofNatCode]
    simp [encodeCode, show (6 * i + 1) % 6 = 1 by omega, show (6 * i + 1) / 6 = i by omega]
  | witness j =>
    rw [ofNatCode]
    simp [encodeCode, show (6 * j + 2) % 6 = 2 by omega, show (6 * j + 2) / 6 = j by omega]
  | add a b iha ihb =>
    rw [ofNatCode]
    simp [encodeCode, Nat.unpair_pair, iha, ihb,
      show (6 * Nat.pair a.encodeCode b.encodeCode + 3) / 6 =
        Nat.pair a.encodeCode b.encodeCode by omega,
      show (6 * Nat.pair a.encodeCode b.encodeCode + 3) % 6 = 3 by omega]
  | sub a b iha ihb =>
    rw [ofNatCode]
    simp [encodeCode, Nat.unpair_pair, iha, ihb,
      show (6 * Nat.pair a.encodeCode b.encodeCode + 4) / 6 =
        Nat.pair a.encodeCode b.encodeCode by omega,
      show (6 * Nat.pair a.encodeCode b.encodeCode + 4) % 6 = 4 by omega]
  | mul a b iha ihb =>
    rw [ofNatCode]
    simp [encodeCode, Nat.unpair_pair, iha, ihb,
      show (6 * Nat.pair a.encodeCode b.encodeCode + 5) / 6 =
        Nat.pair a.encodeCode b.encodeCode by omega,
      show (6 * Nat.pair a.encodeCode b.encodeCode + 5) % 6 = 5 by omega]

/-- `encodeCode` is a left inverse to `ofNatCode`. -/
theorem encodeCode_ofNatCode (n : ℕ) : encodeCode (ofNatCode n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ofNatCode]
    split_ifs with h0 h1 h2 h3 h4
    · have hz : Encodable.encode (Denumerable.ofNat ℤ (n / 6)) = n / 6 :=
        Denumerable.encode_ofNat (n / 6)
      simp only [encodeCode, hz]; omega
    · simp [encodeCode]; omega
    · simp [encodeCode]; omega
    · have h1' : (n / 6).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have h2' : (n / 6).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      simp [encodeCode, ih _ h1', ih _ h2', Nat.pair_unpair]; omega
    · have h1' : (n / 6).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have h2' : (n / 6).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      simp [encodeCode, ih _ h1', ih _ h2', Nat.pair_unpair]; omega
    · have h1' : (n / 6).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have h2' : (n / 6).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      simp [encodeCode, ih _ h1', ih _ h2', Nat.pair_unpair]; omega

/-- The standard `Denumerable` encoding of `IntPolyCode` as natural numbers. -/
instance instDenumerable : Denumerable IntPolyCode :=
  Denumerable.mk'
    { toFun := encodeCode
      invFun := ofNatCode
      left_inv := ofNatCode_encodeCode
      right_inv := encodeCode_ofNatCode }

private theorem encode_eq_encodeCode (c : IntPolyCode) : Encodable.encode c = encodeCode c :=
  rfl

private theorem ofNat_eq_ofNatCode (n : ℕ) : Denumerable.ofNat IntPolyCode n = ofNatCode n := by
  dsimp [Denumerable.ofNat, instDenumerable]
  rfl

/-! ### Evaluation and comparison with `MvPolynomial` -/

/-- Evaluates a polynomial code at free-variable list `x` and witness-variable list `y`,
defaulting out-of-range variables to `0`. -/
def eval (x y : List ℤ) : IntPolyCode → ℤ
  | const c => c
  | free i => x.getD i 0
  | witness j => y.getD j 0
  | add a b => a.eval x y + b.eval x y
  | sub a b => a.eval x y - b.eval x y
  | mul a b => a.eval x y * b.eval x y

@[simp] theorem eval_const (x y : List ℤ) (c : ℤ) : (const c).eval x y = c := by rw [eval]
@[simp] theorem eval_free (x y : List ℤ) (i : ℕ) : (free i).eval x y = x.getD i 0 := by rw [eval]
@[simp] theorem eval_witness (x y : List ℤ) (j : ℕ) : (witness j).eval x y = y.getD j 0 := by
  rw [eval]
@[simp] theorem eval_add (x y : List ℤ) (a b : IntPolyCode) :
    (add a b).eval x y = a.eval x y + b.eval x y := by rw [eval]
@[simp] theorem eval_sub (x y : List ℤ) (a b : IntPolyCode) :
    (sub a b).eval x y = a.eval x y - b.eval x y := by rw [eval]
@[simp] theorem eval_mul (x y : List ℤ) (a b : IntPolyCode) :
    (mul a b).eval x y = a.eval x y * b.eval x y := by rw [eval]

/-- Evaluates a polynomial code on natural-number assignments cast to `ℤ`. -/
def evalNat (x y : List ℕ) (c : IntPolyCode) : ℤ :=
  c.eval (x.map Nat.cast) (y.map Nat.cast)

@[simp] theorem evalNat_eq (x y : List ℕ) (c : IntPolyCode) :
    c.evalNat x y = c.eval (x.map Nat.cast) (y.map Nat.cast) := by rw [evalNat]

/-- Interprets an `IntPolyCode` as a multivariate integer polynomial in `ℕ ⊕ ℕ` variables. -/
noncomputable def toMvPolynomial : IntPolyCode → MvPolynomial (ℕ ⊕ ℕ) ℤ
  | const c => MvPolynomial.C c
  | free i => MvPolynomial.X (.inl i)
  | witness j => MvPolynomial.X (.inr j)
  | add a b => a.toMvPolynomial + b.toMvPolynomial
  | sub a b => a.toMvPolynomial - b.toMvPolynomial
  | mul a b => a.toMvPolynomial * b.toMvPolynomial

@[simp] theorem toMvPolynomial_const (c : ℤ) :
    (const c).toMvPolynomial = MvPolynomial.C c := by rw [toMvPolynomial]
@[simp] theorem toMvPolynomial_free (i : ℕ) :
    (free i).toMvPolynomial = MvPolynomial.X (.inl i) := by rw [toMvPolynomial]
@[simp] theorem toMvPolynomial_witness (j : ℕ) :
    (witness j).toMvPolynomial = MvPolynomial.X (.inr j) := by rw [toMvPolynomial]
@[simp] theorem toMvPolynomial_add (a b : IntPolyCode) :
    (add a b).toMvPolynomial = a.toMvPolynomial + b.toMvPolynomial := by rw [toMvPolynomial]
@[simp] theorem toMvPolynomial_sub (a b : IntPolyCode) :
    (sub a b).toMvPolynomial = a.toMvPolynomial - b.toMvPolynomial := by rw [toMvPolynomial]
@[simp] theorem toMvPolynomial_mul (a b : IntPolyCode) :
    (mul a b).toMvPolynomial = a.toMvPolynomial * b.toMvPolynomial := by rw [toMvPolynomial]

/-- `IntPolyCode.eval` agrees with `MvPolynomial.eval` under `IntPolyCode.toMvPolynomial`. -/
@[simp]
theorem eval_toMvPolynomial (c : IntPolyCode) (x y : List ℤ) :
    MvPolynomial.eval (Sum.elim (fun i => x[i]?.getD 0) (fun j => y[j]?.getD 0)) c.toMvPolynomial =
      c.eval x y := by
  induction c with
  | const z => simp
  | free i => simp [List.getD_eq_getElem?_getD]
  | witness j => simp [List.getD_eq_getElem?_getD]
  | add a b iha ihb => simp only [toMvPolynomial_add, map_add, iha, ihb, eval_add]
  | sub a b iha ihb => simp only [toMvPolynomial_sub, map_sub, iha, ihb, eval_sub]
  | mul a b iha ihb => simp only [toMvPolynomial_mul, map_mul, iha, ihb, eval_mul]

/-- Every multivariate integer polynomial in `ℕ ⊕ ℕ` variables is represented by a code. -/
theorem exists_toMvPolynomial_eq (p : MvPolynomial (ℕ ⊕ ℕ) ℤ) :
    ∃ c : IntPolyCode, c.toMvPolynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨const z, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨add a b, by simp⟩
  | mul_X p v hp =>
    obtain ⟨a, rfl⟩ := hp
    rcases v with i | j
    · exact ⟨mul a (free i), by simp⟩
    · exact ⟨mul a (witness j), by simp⟩

/-- Every multivariate integer polynomial in `Fin n ⊕ Fin m` variables is represented by an
`IntPolyCode` whose evaluation matches `MvPolynomial.eval` on list lookups. -/
theorem exists_eval_eq_fin {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ c : IntPolyCode, ∀ x y : List ℤ,
      c.eval x y =
        MvPolynomial.eval (Sum.elim (fun i : Fin n => x.getD i.val 0)
          (fun j : Fin m => y.getD j.val 0)) p := by
  obtain ⟨c, hc⟩ := exists_toMvPolynomial_eq (MvPolynomial.rename (Sum.map Fin.val Fin.val) p)
  refine ⟨c, fun x y => ?_⟩
  rw [← eval_toMvPolynomial, hc, MvPolynomial.eval_rename]
  exact congrArg (fun f => MvPolynomial.eval f p) (by ext (i | j) <;> rfl)

/-- Substitutes the constant `a` for the free variable `free 0`, leaving all other variables
unchanged. -/
def substFreeZero (a : ℤ) : IntPolyCode → IntPolyCode
  | const z => const z
  | free 0 => const a
  | free (i + 1) => free (i + 1)
  | witness j => witness j
  | add p q => add (p.substFreeZero a) (q.substFreeZero a)
  | sub p q => sub (p.substFreeZero a) (q.substFreeZero a)
  | mul p q => mul (p.substFreeZero a) (q.substFreeZero a)

@[simp] theorem substFreeZero_const (a z : ℤ) :
    (const z).substFreeZero a = const z := by rw [substFreeZero]
@[simp] theorem substFreeZero_free_zero (a : ℤ) :
    (free 0).substFreeZero a = const a := by rw [substFreeZero]
@[simp] theorem substFreeZero_free_succ (a : ℤ) (i : ℕ) :
    (free (i + 1)).substFreeZero a = free (i + 1) := by rw [substFreeZero]
@[simp] theorem substFreeZero_witness (a : ℤ) (j : ℕ) :
    (witness j).substFreeZero a = witness j := by rw [substFreeZero]
@[simp] theorem substFreeZero_add (a : ℤ) (p q : IntPolyCode) :
    (add p q).substFreeZero a = add (p.substFreeZero a) (q.substFreeZero a) := by rw [substFreeZero]
@[simp] theorem substFreeZero_sub (a : ℤ) (p q : IntPolyCode) :
    (sub p q).substFreeZero a = sub (p.substFreeZero a) (q.substFreeZero a) := by rw [substFreeZero]
@[simp] theorem substFreeZero_mul (a : ℤ) (p q : IntPolyCode) :
    (mul p q).substFreeZero a = mul (p.substFreeZero a) (q.substFreeZero a) := by rw [substFreeZero]

@[simp]
theorem eval_substFreeZero (a : ℤ) (c : IntPolyCode) (y : List ℤ) :
    (c.substFreeZero a).eval [] y = c.eval [a] y := by
  induction c with
  | const z => simp
  | free i => cases i <;> simp
  | witness j => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | sub p q ihp ihq => simp [ihp, ihq]
  | mul p q ihp ihq => simp [ihp, ihq]

/-! ### Primitive-recursive constructors and evaluation -/

private theorem primrec_six_mul_add (k : ℕ) : Primrec fun n : ℕ => 6 * n + k :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) .id) (Primrec.const k)

/-- The constant constructor `IntPolyCode.const` is primitive recursive. -/
theorem primrec_const : Primrec IntPolyCode.const :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_mul.comp (Primrec.const 6) Primrec.encode).of_eq fun c =>
      (encode_eq_encodeCode (const c)).symm

/-- The free-variable constructor `IntPolyCode.free` is primitive recursive. -/
theorem primrec_free : Primrec IntPolyCode.free :=
  Primrec.encode_iff.1 <| (primrec_six_mul_add 1).of_eq fun i =>
    (encode_eq_encodeCode (free i)).symm

/-- The witness-variable constructor `IntPolyCode.witness` is primitive recursive. -/
theorem primrec_witness : Primrec IntPolyCode.witness :=
  Primrec.encode_iff.1 <| (primrec_six_mul_add 2).of_eq fun j =>
    (encode_eq_encodeCode (witness j)).symm

/-- The addition constructor `IntPolyCode.add` is primitive recursive. -/
theorem primrec_add : Primrec₂ IntPolyCode.add :=
  Primrec.encode_iff.1 <|
    ((primrec_six_mul_add 3).comp
      (Primrec₂.natPair.comp (Primrec.encode.comp .fst) (Primrec.encode.comp .snd))).of_eq
      fun ⟨a, b⟩ => by simp [encode_eq_encodeCode, encodeCode]

/-- The subtraction constructor `IntPolyCode.sub` is primitive recursive. -/
theorem primrec_sub : Primrec₂ IntPolyCode.sub :=
  Primrec.encode_iff.1 <|
    ((primrec_six_mul_add 4).comp
      (Primrec₂.natPair.comp (Primrec.encode.comp .fst) (Primrec.encode.comp .snd))).of_eq
      fun ⟨a, b⟩ => by simp [encode_eq_encodeCode, encodeCode]

/-- The multiplication constructor `IntPolyCode.mul` is primitive recursive. -/
theorem primrec_mul : Primrec₂ IntPolyCode.mul :=
  Primrec.encode_iff.1 <|
    ((primrec_six_mul_add 5).comp
      (Primrec₂.natPair.comp (Primrec.encode.comp .fst) (Primrec.encode.comp .snd))).of_eq
      fun ⟨a, b⟩ => by simp [encode_eq_encodeCode, encodeCode]

/-- Substituting a parameter `a : ℤ` into `free 0` of a fixed code `c` is primitive recursive. -/
theorem primrec_substFreeZero (c : IntPolyCode) :
    Primrec fun a : ℤ => c.substFreeZero a := by
  induction c with
  | const z => exact Primrec.const (const z)
  | free i =>
    cases i with
    | zero => exact primrec_const
    | succ i => exact Primrec.const (free (i + 1))
  | witness j => exact Primrec.const (witness j)
  | add p q ihp ihq => exact primrec_add.comp ihp ihq
  | sub p q ihp ihq => exact primrec_sub.comp ihp ihq
  | mul p q ihp ihq => exact primrec_mul.comp ihp ihq

private def evalBinOp (op : ℤ → ℤ → ℤ) (acc : List ℤ) (q : ℕ) : Option ℤ :=
  (acc[q.unpair.1]?).bind fun a => (acc[q.unpair.2]?).map fun b => op a b

private theorem primrec_evalBinOp {op : ℤ → ℤ → ℤ} (hop : Primrec₂ op) :
    Primrec₂ (evalBinOp op) :=
  Primrec.option_bind
    (Primrec.list_getElem?.comp .fst (Primrec.fst.comp (Primrec.unpair.comp .snd)))
    (Primrec.option_map
      (Primrec.list_getElem?.comp (Primrec.fst.comp .fst)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp .fst))))
      (hop.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

private def evalStep (xy : List ℤ × List ℤ) (acc : List ℤ) : Option ℤ :=
  let n := acc.length
  let q := n / 6
  if n % 6 = 0 then some (Denumerable.ofNat ℤ q)
  else if n % 6 = 1 then some (xy.1.getD q 0)
  else if n % 6 = 2 then some (xy.2.getD q 0)
  else if n % 6 = 3 then evalBinOp (· + ·) acc q
  else if n % 6 = 4 then evalBinOp (· - ·) acc q
  else evalBinOp (· * ·) acc q

private theorem primrec_evalStep : Primrec₂ evalStep := by
  have hlen : Primrec fun p : (List ℤ × List ℤ) × List ℤ => p.2.length :=
    Primrec.list_length.comp .snd
  have hq : Primrec fun p : (List ℤ × List ℤ) × List ℤ => p.2.length / 6 :=
    Primrec.nat_div.comp hlen (Primrec.const 6)
  have hmod : Primrec fun p : (List ℤ × List ℤ) × List ℤ => p.2.length % 6 :=
    Primrec.nat_mod.comp hlen (Primrec.const 6)
  have h0 : Primrec fun p : (List ℤ × List ℤ) × List ℤ =>
      some (Denumerable.ofNat ℤ (p.2.length / 6)) :=
    Primrec.option_some.comp ((Primrec.ofNat ℤ).comp hq)
  have h1 : Primrec fun p : (List ℤ × List ℤ) × List ℤ => some (p.1.1.getD (p.2.length / 6) 0) :=
    Primrec.option_some.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp .fst) hq)
  have h2 : Primrec fun p : (List ℤ × List ℤ) × List ℤ => some (p.1.2.getD (p.2.length / 6) 0) :=
    Primrec.option_some.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp .fst) hq)
  have h3 := (primrec_evalBinOp Primrec.int_add).comp .snd hq
  have h4 := (primrec_evalBinOp Primrec.int_sub).comp .snd hq
  have h5 := (primrec_evalBinOp Primrec.int_mul).comp .snd hq
  exact Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp hmod (Primrec.const 4)) h4 h5

private theorem evalStep_spec (xy : List ℤ × List ℤ) (n : ℕ) :
    evalStep xy ((List.range n).map fun k => (Denumerable.ofNat IntPolyCode k).eval xy.1 xy.2) =
      some ((Denumerable.ofNat IntPolyCode n).eval xy.1 xy.2) := by
  have hget : ∀ k < n,
      ((List.range n).map fun k => (ofNatCode k).eval xy.1 xy.2)[k]? =
        some ((ofNatCode k).eval xy.1 xy.2) := fun k hk => by
    simp [hk]
  have hstep_bin : ∀ (op : ℤ → ℤ → ℤ), n / 6 < n →
      evalBinOp op ((List.range n).map fun k => (ofNatCode k).eval xy.1 xy.2) (n / 6) =
        some (op ((ofNatCode (n / 6).unpair.1).eval xy.1 xy.2)
          ((ofNatCode (n / 6).unpair.2).eval xy.1 xy.2)) := fun op hq => by
    have h1 := hget _ (lt_of_le_of_lt (Nat.unpair_left_le (n / 6)) hq)
    have h2 := hget _ (lt_of_le_of_lt (Nat.unpair_right_le (n / 6)) hq)
    simp only [evalBinOp, h1, h2, Option.bind_some, Option.map_some]
  simp only [evalStep, List.length_map, List.length_range, ofNat_eq_ofNatCode]
  rw [ofNatCode]
  split_ifs with h0 h1 h2 h3 h4
  · simp [eval_const]
  · simp [eval_free]
  · simp [eval_witness]
  · simpa [eval_add] using hstep_bin (· + ·) (by omega)
  · simpa [eval_sub] using hstep_bin (· - ·) (by omega)
  · simpa [eval_mul] using hstep_bin (· * ·) (by omega)

/-- Evaluation of `IntPolyCode` at integer assignment lists is primitive recursive. -/
theorem primrec_eval : Primrec fun p : IntPolyCode × List ℤ × List ℤ => p.1.eval p.2.1 p.2.2 := by
  have h := Primrec.nat_strong_rec
    (fun (xy : List ℤ × List ℤ) (n : ℕ) => (Denumerable.ofNat IntPolyCode n).eval xy.1 xy.2)
    primrec_evalStep evalStep_spec
  exact (h.comp .snd (Primrec.encode.comp .fst)).of_eq fun ⟨c, x, y⟩ => by
    simp [Denumerable.ofNat_encode]

/-- Evaluation of `IntPolyCode` at natural-number assignment lists is primitive recursive. -/
theorem primrec_evalNat :
    Primrec fun p : IntPolyCode × List ℕ × List ℕ => p.1.evalNat p.2.1 p.2.2 :=
  (primrec_eval.comp
    (Primrec.pair .fst
      (Primrec.pair
        (Primrec.list_map (Primrec.fst.comp .snd) (Primrec.int_natCast.comp .snd).to₂)
        (Primrec.list_map (Primrec.snd.comp .snd) (Primrec.int_natCast.comp .snd).to₂)))).of_eq
    fun ⟨_, _, _⟩ => (evalNat_eq _ _ _).symm

/-! ### Uniform witness search -/

/-- Existential solvability of an `IntPolyCode` over natural-number witnesses is uniformly
recursively enumerable in the code and the free-variable assignment. -/
theorem rePred_exists_evalNat_eq_zero :
    REPred fun p : IntPolyCode × List ℕ => ∃ y : List ℕ, p.1.evalNat p.2 y = 0 := by
  have hpred : PrimrecPred fun q : (IntPolyCode × List ℕ) × List ℕ =>
      q.1.1.evalNat q.1.2 q.2 = 0 :=
    Primrec.eq.comp
      (primrec_evalNat.comp
        (Primrec.pair (Primrec.fst.comp .fst) (Primrec.pair (Primrec.snd.comp .fst) .snd)))
      (Primrec.const (0 : ℤ))
  exact REPred.exists hpred.computablePred.to_re

/-- Existential solvability of an `IntPolyCode` over integer witnesses is uniformly recursively
enumerable in the code and the free-variable assignment. -/
theorem rePred_exists_eval_eq_zero :
    REPred fun p : IntPolyCode × List ℤ => ∃ y : List ℤ, p.1.eval p.2 y = 0 := by
  have hpred : PrimrecPred fun q : (IntPolyCode × List ℤ) × List ℤ =>
      q.1.1.eval q.1.2 q.2 = 0 :=
    Primrec.eq.comp
      (primrec_eval.comp
        (Primrec.pair (Primrec.fst.comp .fst) (Primrec.pair (Primrec.snd.comp .fst) .snd)))
      (Primrec.const (0 : ℤ))
  exact REPred.exists hpred.computablePred.to_re

/-- Existential solvability of a finite system of `IntPolyCode` equations over integer witnesses is
uniformly recursively enumerable in the list of codes and the free-variable assignment. -/
theorem rePred_exists_forall_eval_eq_zero :
    REPred fun p : List IntPolyCode × List ℤ =>
      ∃ y : List ℤ, ∀ c ∈ p.1, c.eval p.2 y = 0 := by
  have hrel : PrimrecRel fun (c : IntPolyCode) (xy : List ℤ × List ℤ) => c.eval xy.1 xy.2 = 0 :=
    Primrec.eq.comp primrec_eval (Primrec.const (0 : ℤ))
  have hpred : PrimrecPred fun q : (List IntPolyCode × List ℤ) × List ℤ =>
      ∀ c ∈ q.1.1, c.eval q.1.2 q.2 = 0 :=
    hrel.forall_mem_list.comp (Primrec.fst.comp .fst)
      (Primrec.pair (Primrec.snd.comp .fst) .snd)
  exact REPred.exists hpred.computablePred.to_re

end IntPolyCode

/-- Every finite system of multivariate integer polynomial equations defines a recursively
enumerable subset of `Fin n → ℤ`. -/
theorem rePred_exists_eval_int_eq_zero {n m r : ℕ}
    (p : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun x : Fin n → ℤ =>
      ∃ y : Fin m → ℤ, ∀ j, MvPolynomial.eval (Sum.elim x y) (p j) = 0 := by
  choose cs hcs using fun j : Fin r => IntPolyCode.exists_eval_eq_fin (p j)
  have hlist : Computable fun x : Fin n → ℤ => (List.ofFn cs, List.ofFn x) :=
    Computable.pair (Computable.const _)
      ((Primrec.vector_toList.comp Primrec.vector_ofFn').of_eq List.Vector.toList_ofFn).to_comp
  have hre : REPred fun x : Fin n → ℤ =>
      ∃ y : List ℤ, ∀ c ∈ List.ofFn cs, c.eval (List.ofFn x) y = 0 :=
    IntPolyCode.rePred_exists_forall_eval_eq_zero.comp hlist
  refine hre.of_eq fun x => ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun j => y.getD j.val 0, fun j => ?_⟩
    have hmem : cs j ∈ List.ofFn cs := List.mem_ofFn.2 ⟨j, rfl⟩
    have h := hy (cs j) hmem
    rw [hcs j] at h
    exact (congrArg (fun f => MvPolynomial.eval f (p j)) (by
      ext (i | k) <;> simp)).trans h
  · rintro ⟨y, hy⟩
    refine ⟨List.ofFn y, fun c hc => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
    rw [hcs j, ← hy j]
    exact congrArg (fun f => MvPolynomial.eval f (p j)) (by
      ext (i | k) <;> simp)

end TauCeti

namespace Dioph

/-- Every Diophantine subset of `Fin n → ℕ` is recursively enumerable. -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (hS : Dioph S) :
    REPred fun x => x ∈ S := by
  obtain ⟨m, p, hp⟩ := hS.exists_fin_mvPolynomial
  obtain ⟨c, hc⟩ := TauCeti.IntPolyCode.exists_eval_eq_fin p
  have hcomp : Computable fun x : Fin n → ℕ => (c, List.ofFn x) :=
    Computable.pair (Computable.const c)
      ((Primrec.vector_toList.comp Primrec.vector_ofFn').of_eq List.Vector.toList_ofFn).to_comp
  have hre : REPred fun x : Fin n → ℕ => ∃ y : List ℕ, c.evalNat (List.ofFn x) y = 0 :=
    TauCeti.IntPolyCode.rePred_exists_evalNat_eq_zero.comp hcomp
  refine hre.of_eq fun x => ?_
  rw [hp x]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun j => y.getD j.val 0, ?_⟩
    rw [TauCeti.IntPolyCode.evalNat_eq, hc] at hy
    rw [← hy]
    refine congrArg (fun f => MvPolynomial.eval f p) (by
      ext (i | j)
      · simp [List.getD_eq_getElem?_getD]
      · simp [List.getD_eq_getElem?_getD]
        cases y[j.val]? <;> rfl)
  · rintro ⟨y, hy⟩
    refine ⟨List.ofFn y, ?_⟩
    rw [TauCeti.IntPolyCode.evalNat_eq, hc, ← hy]
    refine congrArg (fun f => MvPolynomial.eval f p) (by
      ext (i | j) <;> simp [List.getD_eq_getElem?_getD])

end Dioph
