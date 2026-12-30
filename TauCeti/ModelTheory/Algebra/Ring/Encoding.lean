/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.ModelTheory.Encoding.Term
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.List

/-!
# Primitive encodings of ring terms

The five function symbols of `FirstOrder.Language.ring` are coded by `Fin 5`, in the order
`0`, `1`, `-`, `+`, `*`, giving `Primcodable (Σ n, Language.ring.Functions n)` and
`Language.ring.PrimrecFunctionArity`. Together with `TauCeti.ModelTheory.Encoding.Term`, this
makes `Language.ring.Term α` primitively encoded (via Mathlib's `Encodable` instance in
`Mathlib.ModelTheory.Encoding`) whenever `α` is primitively encoded.

## Main results

* `TauCeti.Ring.sigmaFunctionsEquiv`: the equivalence `(Σ n, Language.ring.Functions n) ≃ Fin 5`,
  yielding `Primcodable (Σ n, Language.ring.Functions n)`, `TauCeti.Ring.encode_sigmaFunctions`,
  and `Language.ring.PrimrecFunctionArity`.
* `FirstOrder.Ring.primrec_neg`, `FirstOrder.Ring.primrec₂_add`, `FirstOrder.Ring.primrec₂_mul`:
  the ring term constructors are primitive recursive.
* `FirstOrder.Ring.intTerm`, `FirstOrder.Ring.realize_intTerm`,
  `FirstOrder.Ring.primrec_intTerm`: unary integer numerals as ring terms, their realization, and
  primitive recursiveness.
* `FirstOrder.Ring.primrec₂_realize`, `FirstOrder.Ring.primrec_realize`: realization of a ring
  term in a compatible ring with primitive-recursive operations is primitive recursive.

## References

* `Mathlib.ModelTheory.Encoding` for the Polish-notation encoding of first-order terms.
* `Mathlib.ModelTheory.Algebra.Ring.Basic` for `FirstOrder.Language.ring` and
  `FirstOrder.Ring.CompatibleRing`.
-/

public section

open FirstOrder Language

namespace TauCeti.Ring

/-- The five function symbols of the language of rings, listed as `0`, `1`, `-`, `+`, `*`. -/
def sigmaFunctionsEquiv : (Σ n, Language.ring.Functions n) ≃ Fin 5 where
  toFun
    | ⟨_, .zero⟩ => 0
    | ⟨_, .one⟩ => 1
    | ⟨_, .neg⟩ => 2
    | ⟨_, .add⟩ => 3
    | ⟨_, .mul⟩ => 4
  invFun
    | 0 => ⟨0, FirstOrder.Ring.zeroFunc⟩
    | 1 => ⟨0, FirstOrder.Ring.oneFunc⟩
    | 2 => ⟨1, FirstOrder.Ring.negFunc⟩
    | 3 => ⟨2, FirstOrder.Ring.addFunc⟩
    | 4 => ⟨2, FirstOrder.Ring.mulFunc⟩
  left_inv := by rintro ⟨_, f⟩; cases f <;> rfl
  right_inv
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl

@[simp] theorem sigmaFunctionsEquiv_zero :
    sigmaFunctionsEquiv ⟨0, FirstOrder.Ring.zeroFunc⟩ = 0 := (rfl)

@[simp] theorem sigmaFunctionsEquiv_one :
    sigmaFunctionsEquiv ⟨0, FirstOrder.Ring.oneFunc⟩ = 1 := (rfl)

@[simp] theorem sigmaFunctionsEquiv_neg :
    sigmaFunctionsEquiv ⟨1, FirstOrder.Ring.negFunc⟩ = 2 := (rfl)

@[simp] theorem sigmaFunctionsEquiv_add :
    sigmaFunctionsEquiv ⟨2, FirstOrder.Ring.addFunc⟩ = 3 := (rfl)

@[simp] theorem sigmaFunctionsEquiv_mul :
    sigmaFunctionsEquiv ⟨2, FirstOrder.Ring.mulFunc⟩ = 4 := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_zero :
    sigmaFunctionsEquiv.symm 0 = ⟨0, FirstOrder.Ring.zeroFunc⟩ := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_one :
    sigmaFunctionsEquiv.symm 1 = ⟨0, FirstOrder.Ring.oneFunc⟩ := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_two :
    sigmaFunctionsEquiv.symm 2 = ⟨1, FirstOrder.Ring.negFunc⟩ := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_three :
    sigmaFunctionsEquiv.symm 3 = ⟨2, FirstOrder.Ring.addFunc⟩ := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_four :
    sigmaFunctionsEquiv.symm 4 = ⟨2, FirstOrder.Ring.mulFunc⟩ := (rfl)

/-- The function symbols of the language of rings are coded by `Fin 5`. -/
instance instPrimcodableSigmaFunctions : Primcodable (Σ n, Language.ring.Functions n) :=
  Primcodable.ofEquiv (Fin 5) sigmaFunctionsEquiv

/-- The code of a function symbol of the language of rings is its index under
`sigmaFunctionsEquiv`. -/
theorem encode_sigmaFunctions (s : Σ n, Language.ring.Functions n) :
    Encodable.encode s = (sigmaFunctionsEquiv s : ℕ) := by
  simp [Encodable.encode_ofEquiv, Encodable.Subtype.encode_eq]

instance : Language.ring.PrimrecFunctionArity where
  primrec_fst := by
    have hidx : Primrec fun s : Σ n, Language.ring.Functions n => (sigmaFunctionsEquiv s : ℕ) :=
      Primrec.fin_val.comp Primrec.of_equiv
    refine (Primrec.ite (Primrec.nat_le.comp hidx (.const 1)) (.const 0)
      (Primrec.ite (Primrec.eq.comp hidx (.const 2)) (.const 1) (.const 2))).of_eq fun s => ?_
    rcases s with ⟨_, f⟩
    cases f <;> simp

end TauCeti.Ring

namespace FirstOrder.Ring

/-- Negation on ring terms is primitive recursive. -/
theorem primrec_neg {α : Type*} [Primcodable α] :
    Primrec (Neg.neg : Language.ring.Term α → Language.ring.Term α) :=
  ((Term.primrec_func negFunc).comp (Primrec.fin_cons.comp .id (.const ![]))).of_eq
    fun t => by
      rw [neg_def, Functions.apply₁, Matrix.Fin.cons_vecEmpty, id_eq]

private theorem primrec₂_apply₂ {α : Type*} [Primcodable α]
    (f : Language.ring.Functions 2) :
    Primrec₂ (f.apply₂ : Language.ring.Term α → Language.ring.Term α → Language.ring.Term α) :=
  ((Term.primrec_func f).comp
    (Primrec.fin_cons.comp .fst (Primrec.fin_cons.comp .snd (.const ![])))).of_eq fun p => by
      rw [Functions.apply₂, Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons]

/-- Addition on ring terms is primitive recursive. -/
theorem primrec₂_add {α : Type*} [Primcodable α] :
    Primrec₂ ((· + ·) : Language.ring.Term α → Language.ring.Term α → Language.ring.Term α) :=
  (primrec₂_apply₂ addFunc).of_eq fun t₁ t₂ => (add_def _ t₁ t₂).symm

/-- Multiplication on ring terms is primitive recursive. -/
theorem primrec₂_mul {α : Type*} [Primcodable α] :
    Primrec₂ ((· * ·) : Language.ring.Term α → Language.ring.Term α → Language.ring.Term α) :=
  (primrec₂_apply₂ mulFunc).of_eq fun t₁ t₂ => (mul_def _ t₁ t₂).symm

/-- The unary natural numeral `Nat.unaryCast : ℕ → Language.ring.Term α` is primitive
recursive. -/
theorem primrec_natUnaryCast {α : Type*} [Primcodable α] :
    Primrec (Nat.unaryCast : ℕ → Language.ring.Term α) :=
  (Primrec.nat_rec' .id (.const (0 : Language.ring.Term α))
    (primrec₂_add.comp (Primrec.snd.comp .snd) (.const (1 : Language.ring.Term α))).to₂).of_eq
    fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· + 1) ih

/-- Realizing `Nat.unaryCast n` in a compatible ring produces the cast `(n : R)`. -/
@[simp]
theorem realize_natUnaryCast {α R : Type*} [AddMonoidWithOne R] [Mul R] [Neg R]
    [CompatibleRing R] (n : ℕ) (v : α → R) :
    (Nat.unaryCast n : Language.ring.Term α).realize v = (n : R) := by
  induction n with
  | zero => simp [Nat.unaryCast]
  | succ n ih => simp [Nat.unaryCast, ih]

/-- Unary numeral term representing an integer `z : ℤ` in `Language.ring`. -/
def intTerm {α : Type*} : ℤ → Language.ring.Term α
  | Int.ofNat n => Nat.unaryCast n
  | Int.negSucc n => -(Nat.unaryCast (n + 1))

theorem intTerm_ofNat {α : Type*} (n : ℕ) :
    (intTerm (Int.ofNat n) : Language.ring.Term α) = Nat.unaryCast n := by
  rw [intTerm]

@[simp] theorem intTerm_natCast {α : Type*} (n : ℕ) :
    (intTerm (n : ℤ) : Language.ring.Term α) = Nat.unaryCast n :=
  intTerm_ofNat n

@[simp] theorem intTerm_negSucc {α : Type*} (n : ℕ) :
    (intTerm (Int.negSucc n) : Language.ring.Term α) = -(Nat.unaryCast (n + 1)) := by
  rw [intTerm]

@[simp] theorem intTerm_zero {α : Type*} :
    (intTerm (0 : ℤ) : Language.ring.Term α) = 0 := by
  simpa [Nat.unaryCast] using intTerm_ofNat (α := α) 0

/-- Realizing `intTerm z` in a compatible ring produces the integer cast `(z : R)`. -/
@[simp]
theorem realize_intTerm {α R : Type*} [AddGroupWithOne R] [Mul R] [CompatibleRing R]
    (z : ℤ) (v : α → R) :
    (intTerm z : Language.ring.Term α).realize v = (z : R) := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [intTerm_negSucc, realize_neg, realize_natUnaryCast, Int.cast_negSucc]

/-- Constructing the unary numeral term `intTerm z` is primitive recursive. -/
theorem primrec_intTerm {α : Type*} [Primcodable α] :
    Primrec (intTerm : ℤ → Language.ring.Term α) :=
  (Primrec.sumCasesOn Primrec.intEquivNatSumNat
    (primrec_natUnaryCast.comp .snd).to₂
    (primrec_neg.comp (primrec_natUnaryCast.comp (Primrec.succ.comp .snd))).to₂).of_eq
    fun z => by
      have hofNat (n : ℕ) : Equiv.intEquivNatSumNat (Int.ofNat n) = Sum.inl n := rfl
      have hnegSucc (n : ℕ) : Equiv.intEquivNatSumNat (Int.negSucc n) = Sum.inr n := rfl
      cases z with
      | ofNat n => simp only [hofNat, intTerm_ofNat]
      | negSucc n => simp only [hnegSucc, intTerm_negSucc]

/-- Realizing a ring term in a compatible ring with primitive-recursive operations is primitive
recursive, uniformly in a parameter on which the variable assignment depends primitive
recursively. -/
theorem primrec₂_realize {γ α R : Type*} [Primcodable γ] [Primcodable α] [Primcodable R]
    [Add R] [Mul R] [Neg R] [One R] [Zero R] [CompatibleRing R]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R))
    (hneg : Primrec (Neg.neg : R → R))
    {v : γ → α → R} (hv : Primrec₂ v) :
    Primrec₂ fun (c : γ) (t : Language.ring.Term α) => t.realize (v c) := by
  let step : γ → (Σ n, Language.ring.Functions n) × List R → R := fun _ p =>
    let idx := (TauCeti.Ring.sigmaFunctionsEquiv p.1 : ℕ)
    if idx = 0 then 0
    else if idx = 1 then 1
    else if idx = 2 then -(p.2.getD 0 0)
    else if idx = 3 then p.2.getD 0 0 + p.2.getD 1 0
    else p.2.getD 0 0 * p.2.getD 1 0
  have hstep : Primrec₂ step := by
    have hidx : Primrec fun q : γ × (Σ n, Language.ring.Functions n) × List R =>
        (TauCeti.Ring.sigmaFunctionsEquiv q.2.1 : ℕ) :=
      Primrec.fin_val.comp (Primrec.of_equiv.comp (Primrec.fst.comp .snd))
    have h0 : Primrec fun q : γ × (Σ n, Language.ring.Functions n) × List R => q.2.2.getD 0 0 :=
      (Primrec.list_getD (0 : R)).comp (Primrec.snd.comp .snd) (.const 0)
    have h1 : Primrec fun q : γ × (Σ n, Language.ring.Functions n) × List R => q.2.2.getD 1 0 :=
      (Primrec.list_getD (0 : R)).comp (Primrec.snd.comp .snd) (.const 1)
    exact Primrec.ite (Primrec.eq.comp hidx (.const 0)) (.const 0) <|
      Primrec.ite (Primrec.eq.comp hidx (.const 1)) (.const 1) <|
      Primrec.ite (Primrec.eq.comp hidx (.const 2)) (hneg.comp h0) <|
      Primrec.ite (Primrec.eq.comp hidx (.const 3)) (hadd.comp h0 h1) (hmul.comp h0 h1)
  refine Term.primrec₂_of_rec hv hstep (fun _ _ => by simp) fun c l F ts => ?_
  rw [Term.realize_func]
  cases F with
  | zero => simp [step]
  | one => simp [step]
  | neg => simp [step]
  | add => simp [step]
  | mul => simp [step]

/-- Realizing a ring term at a fixed primitive-recursive assignment is primitive recursive. -/
theorem primrec_realize {α R : Type*} [Primcodable α] [Primcodable R]
    [Add R] [Mul R] [Neg R] [One R] [Zero R] [CompatibleRing R]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R))
    (hneg : Primrec (Neg.neg : R → R))
    {v : α → R} (hv : Primrec v) :
    Primrec fun t : Language.ring.Term α => t.realize v :=
  (primrec₂_realize hadd hmul hneg (v := fun _ : Unit => v) (hv.comp .snd).to₂).comp
    (.const ()) .id

end FirstOrder.Ring
