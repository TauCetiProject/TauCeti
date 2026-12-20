/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.Encoding.Substitution

/-!
# Prenex normal forms on codes of formulas

Mathlib's prenex normal form `BoundedFormula.toPrenex` of a bounded formula is computed by
structural recursion: an implication of two prenex formulas is put in prenex form by pulling the
quantifiers of its antecedent out one at a time, turning `∀` into `∃` and back, and then those of
its consequent, raising the bound variables of the other side by one (`BoundedFormula.liftAt 1`)
at each step (`BoundedFormula.toPrenexImp`, `BoundedFormula.toPrenexImpRight`). This file shows
that this operation acts on codes of formulas (`FirstOrder.Language.BoundedFormula.code`) by an
explicit function on natural numbers, which is primitive recursive.

## The quantifier prefix and the matrix

Every prenex formula that `toPrenex` produces is a list `q` of quantifiers (`true` for `∀`,
`false` for `∃`) applied to a quantifier-free matrix, and it is the list and the code of the
matrix that the operation on codes computes. For an atomic formula or falsum the list is empty
and the matrix is the formula; for `∀ φ` the list of `φ` gets `∀` in front; and for `φ → ψ`, with
lists `q₁`, `q₂` and matrices `M₁`, `M₂` at `n + |q₁|` and `n + |q₂|` bound variables, the list is
`q₁` with each quantifier flipped followed by `q₂`, and the matrix is `M₁' → M₂'`, where `M₁'` is
`M₁` raised one bound variable at a time at the thresholds `n + |q₁|, …, n + |q₁| + |q₂| - 1` and
`M₂'` is `M₂` raised at `n, …, n + |q₁| - 1`. The prenex formula is recovered from the list and
the code of the matrix by the quantifiers on codes `TauCeti.FormulaCode.all` and
`TauCeti.FormulaCode.ex`.

## Reading the list encoding

The list and the code of the matrix are read off Mathlib's list encoding of the formula
(`BoundedFormula.listEncode`), a prefix notation, by a right fold that keeps a stack of the
already read subformulas (each recorded by its number of bound variables, its list of
quantifiers and the code of its matrix) and of term letters. A number letter is only reduced once
the letter before it is read: if that is a relation letter, the number is the number of bound
variables of an atomic formula, whose arguments are the following term letters, as many as the
arity of the relation symbol; otherwise `0` marks an implication of the next two subformulas, `1`
a universal quantifier, and `k + 2` falsum with `k` bound variables. Two term letters that are
read as a subformula form an equation. Reading the arity of a relation symbol off its code is the
one step that needs an assumption on the language for primitive recursiveness: the class
`FirstOrder.Language.PrimrecRelationArity`.

## Main definitions

* `TauCeti.FormulaCode.toPrenex`: the prenex normal form on codes of formulas.

## Main results

* `FirstOrder.Language.BoundedFormula.code_toPrenex`: the code of `φ.toPrenex` is
  `TauCeti.FormulaCode.toPrenex` applied to the code of `φ`.
* `TauCeti.FormulaCode.primrec_toPrenex`: the prenex normal form is primitive recursive on codes
  of formulas.

Mathlib's `BoundedFormula.toPrenex_isPrenex` and `BoundedFormula.realize_toPrenex` give that the
formula these codes denote is in prenex normal form and is equivalent to the given one in every
nonempty structure.

## References

The prenex normal form is that of `Mathlib.ModelTheory.Complexity`, and the list encoding of
formulas that of `Mathlib.ModelTheory.Encoding`. The language of groups with coefficients, whose
formulas these codes are meant for, is that of Kharlampovich and Myasnikov, *Implicit function
theorem over free groups*, §2.3.
-/

public section

universe u v w

open Encodable Denumerable

namespace TauCeti.FormulaCode

open FirstOrder Language BoundedFormula

variable {L : Language.{u, v}} {α : Type w}

/-- The data of a prenex formula read off a code: its number of bound variables, its list of
quantifiers (`true` for `∀`) and the code of its quantifier-free matrix. -/
private abbrev Data := ℕ × List Bool × ℕ

/-- The stack of the reader: term letters (by their codes) and read subformulas. -/
private abbrev Stack := List (ℕ ⊕ Data)

section Encodable

variable [Encodable α] [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]

variable (L α) in
/-- Raising the bound variables of a code one at a time, at the thresholds `m, m + 1, …,
m + k - 1`, as `BoundedFormula.toPrenexImp` and `BoundedFormula.toPrenexImpRight` do. -/
private def liftIter (m k c : ℕ) : ℕ :=
  (List.range k).foldl (fun c i => FormulaCode.liftAt L α 1 (m + i) c) c

private theorem liftIter_zero (m c : ℕ) : liftIter L α m 0 c = c := by
  simp [liftIter]

private theorem liftIter_succ (m k c : ℕ) :
    liftIter L α m (k + 1) c = liftIter L α (m + 1) k (FormulaCode.liftAt L α 1 m c) := by
  simp only [liftIter, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.add_zero,
    Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_right_comm m _ 1]

variable (L α) in
/-- The data of the prenex form of an implication, from the data of the prenex forms of its two
sides. -/
private def impData (d₁ d₂ : Data) : Data :=
  (d₁.1, d₁.2.1.map not ++ d₂.2.1,
    FormulaCode.imp (liftIter L α (d₁.1 + d₁.2.1.length) d₂.2.1.length d₁.2.2)
      (liftIter L α d₁.1 d₁.2.1.length d₂.2.2))

/-- The data of the prenex form of a universal quantification, from the data of the prenex form
of its body. -/
private def allData (d : Data) : Data :=
  (d.1 - 1, true :: d.2.1, d.2.2)

/-- The data of an equation, from the codes of its two term letters. -/
private def eqData (e₁ e₂ : ℕ) : Data :=
  ((e₁ / 2).unpair.1, [], Nat.pair (e₁ / 2).unpair.1 (encode [e₁, e₂]))

/-- Taking a subformula off the stack: a read subformula, or an equation of two term letters
(`popFormula_inr`, `popFormula_inl_inl`). -/
private def popFormula (S : Stack) : Data × Stack :=
  Sum.elim (fun e₁ => (eqData e₁ (Sum.elim id (fun _ => 0) S.tail.headI), S.tail.tail))
    (fun d => (d, S.tail)) S.headI

private theorem popFormula_inr (d : Data) (S : Stack) : popFormula (Sum.inr d :: S) = (d, S) :=
  (rfl)

private theorem popFormula_inl_inl (e₁ e₂ : ℕ) (S : Stack) :
    popFormula (Sum.inl e₁ :: Sum.inl e₂ :: S) = (eqData e₁ e₂, S) :=
  (rfl)

variable (L α) in
/-- Reducing the number letter `j`, which is not the number of bound variables of an atomic
formula, on top of the stack `S` of what follows it: `0` is an implication, `1` a universal
quantifier and `k + 2` falsum with `k` bound variables. -/
private def reduceNumber : ℕ → Stack → Stack
  | 0, S => Sum.inr (impData L α (popFormula S).1 (popFormula (popFormula S).2).1) ::
      (popFormula (popFormula S).2).2
  | 1, S => Sum.inr (allData (popFormula S).1) :: (popFormula S).2
  | k + 2, S => Sum.inr (k, [], FormulaCode.bot k) :: S

variable (L α) in
/-- Reducing a number letter on top of the stack, once the letter before it is known not to be a
relation letter. Number letters have the codes `4 * j + 3`. -/
private def reduceTop (S : Stack) : Stack :=
  Sum.elim (fun e => if e % 4 = 3 then reduceNumber L α (e / 4) S.tail else S) (fun _ => S) S.headI

variable (L) in
/-- The arity of the relation symbol of a relation letter, from the code `4 * r + 1` of the
letter. -/
private def relArity (e : ℕ) : ℕ :=
  ((decode (α := Σ i, L.Relations i) (e / 4)).map Sigma.fst).getD 0

variable (L) in
/-- Reading the relation letter `e` on the stack of what follows it: the number of bound
variables on top and as many term letters below it as the arity give an atomic formula. -/
private def pushRel (e : ℕ) (S : Stack) : Stack :=
  Sum.elim (fun c => Sum.inr (c / 4, [], Nat.pair (c / 4)
      (encode (e :: c :: (S.tail.take (relArity L e)).map (Sum.elim id fun _ => 0)))) ::
        S.tail.drop (relArity L e)) (fun _ => []) S.headI

omit [Encodable (Σ i, L.Functions i)] in
private theorem pushRel_inl (e c : ℕ) (S : Stack) :
    pushRel L e (Sum.inl c :: S) = Sum.inr (c / 4, [], Nat.pair (c / 4)
      (encode (e :: c :: (S.take (relArity L e)).map (Sum.elim id fun _ => 0)))) ::
        S.drop (relArity L e) :=
  (rfl)

variable (L α) in
/-- Reading the letter of code `e` on the stack of what follows it. Relation letters have the
codes `4 * r + 1`. -/
private def step (e : ℕ) (S : Stack) : Stack :=
  if e % 4 = 1 then pushRel L e S else Sum.inl e :: reduceTop L α S

variable (L α) in
/-- The stack after reading a list of letter codes. -/
private def run (l : List ℕ) : Stack :=
  l.foldr (step L α) []

/-- The code of the prenex formula with quantifiers `q` (`true` for `∀`) and matrix of code
`c`. -/
private def quantify (q : List Bool) (c : ℕ) : ℕ :=
  q.foldr (fun b c => bif b then FormulaCode.all c else FormulaCode.ex c) c

variable (L α) in
/-- The prenex normal form on codes of formulas over `L` with free variables `α`: from the code of
`φ`, the code of `φ.toPrenex` (`BoundedFormula.code_toPrenex`). On numbers that are not codes of
formulas it takes junk values. -/
protected def toPrenex (c : ℕ) : ℕ :=
  quantify (popFormula (reduceTop L α (run L α (ofNat (List ℕ) c.unpair.2)))).1.2.1
    (popFormula (reduceTop L α (run L α (ofNat (List ℕ) c.unpair.2)))).1.2.2

end Encodable

end TauCeti.FormulaCode

namespace FirstOrder.Language.BoundedFormula

open TauCeti TauCeti.FormulaCode

variable {L : Language.{u, v}} {α : Type w}
variable [Encodable α] [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]

/-! ### Prenex formulas by their quantifiers and the codes of their matrices -/

/-- `IsPrenexWith φ q c`: the formula `φ` is the list of quantifiers `q` (`true` for `∀`) applied
to a quantifier-free formula of code `c`. -/
private inductive IsPrenexWith : ∀ {n : ℕ}, L.BoundedFormula α n → List Bool → ℕ → Prop
  | of_isQF {n : ℕ} {φ : L.BoundedFormula α n} : φ.IsQF → IsPrenexWith φ [] φ.code
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} {q : List Bool} {c : ℕ} :
      IsPrenexWith φ q c → IsPrenexWith φ.all (true :: q) c
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} {q : List Bool} {c : ℕ} :
      IsPrenexWith φ q c → IsPrenexWith φ.ex (false :: q) c

private theorem IsPrenexWith.code_eq {n : ℕ} {φ : L.BoundedFormula α n} {q : List Bool} {c : ℕ}
    (h : IsPrenexWith φ q c) : φ.code = quantify q c := by
  induction h with
  | of_isQF => rfl
  | all _ ih => simp [quantify, code_all, ih]
  | ex _ ih => simp [quantify, code_ex, ih]

private theorem IsPrenexWith.castLE {m n : ℕ} (h : m = n) {φ : L.BoundedFormula α m}
    {q : List Bool} {c : ℕ} (hφ : IsPrenexWith φ q c) : IsPrenexWith (φ.castLE h.le) q c := by
  subst h
  rwa [castLE_rfl]

private theorem IsPrenexWith.liftAt {n : ℕ} {φ : L.BoundedFormula α n} {q : List Bool} {c : ℕ}
    (hφ : IsPrenexWith φ q c) (k m : ℕ) :
    IsPrenexWith (φ.liftAt k m) q (FormulaCode.liftAt L α k m c) := by
  -- `φ.all.liftAt k m` is `((φ.liftAt k m).castLE _).all` by the definition of `liftAt` through
  -- `mapTermRel`, and likewise for `ex`, as in Mathlib's `IsPrenex.liftAt`.
  induction hφ with
  | of_isQF h => rw [← code_liftAt]; exact .of_isQF h.liftAt
  | all _ ih => exact (ih.castLE (by omega)).all
  | ex _ ih => exact (ih.castLE (by omega)).ex

private theorem IsPrenexWith.toPrenexImpRight {n : ℕ} {ψ : L.BoundedFormula α n}
    {q : List Bool} {c : ℕ} (hψ : IsPrenexWith ψ q c) {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    IsPrenexWith (φ.toPrenexImpRight ψ) q
      (FormulaCode.imp (liftIter L α n q.length φ.code) c) := by
  -- `φ.toPrenexImpRight ψ.all` is `((φ.liftAt 1 n).toPrenexImpRight ψ).all` by the defining
  -- equations of `toPrenexImpRight`, and likewise for `ex`; `rw` cannot select the equation for
  -- `ψ.ex`, which is itself an implication.
  induction hψ with
  | of_isQF hψ =>
    rw [hψ.toPrenexImpRight, List.length_nil, liftIter_zero, ← code_imp]
    exact .of_isQF (hφ.imp hψ)
  | @all n ψ q c _ ih =>
    have h := ih (φ := φ.liftAt 1 n) hφ.liftAt
    rw [code_liftAt, ← liftIter_succ] at h
    exact h.all
  | @ex n ψ q c _ ih =>
    have h := ih (φ := φ.liftAt 1 n) hφ.liftAt
    rw [code_liftAt, ← liftIter_succ] at h
    exact h.ex

private theorem IsPrenexWith.toPrenexImp {n : ℕ} {φ : L.BoundedFormula α n} {q₁ : List Bool}
    {c₁ : ℕ} (hφ : IsPrenexWith φ q₁ c₁) {ψ : L.BoundedFormula α n} {q₂ : List Bool} {c₂ : ℕ}
    (hψ : IsPrenexWith ψ q₂ c₂) :
    IsPrenexWith (φ.toPrenexImp ψ) (q₁.map not ++ q₂) (FormulaCode.imp
      (liftIter L α (n + q₁.length) q₂.length c₁) (liftIter L α n q₁.length c₂)) := by
  -- `φ.all.toPrenexImp ψ` is `(φ.toPrenexImp (ψ.liftAt 1 n)).ex` by the defining equations of
  -- `toPrenexImp`, and dually for `ex`, as in the previous proof.
  induction hφ generalizing c₂ with
  | of_isQF hφ =>
    rw [hφ.toPrenexImp, List.map_nil, List.nil_append, List.length_nil, Nat.add_zero,
      liftIter_zero]
    exact hψ.toPrenexImpRight hφ
  | @all n φ q c _ ih =>
    have h := ih (hψ.liftAt 1 n)
    rw [← liftIter_succ, Nat.add_right_comm] at h
    exact h.ex
  | @ex n φ q c _ ih =>
    have h := ih (hψ.liftAt 1 n)
    rw [← liftIter_succ, Nat.add_right_comm] at h
    exact h.all

/-- The data of the prenex form of a formula: its number of bound variables
(`prenexData_fst`), the quantifiers of `φ.toPrenex` and the code of its matrix
(`isPrenexWith_toPrenex`). -/
private def prenexData : ∀ {n : ℕ}, L.BoundedFormula α n → Data
  | n, falsum => (n, [], FormulaCode.bot n)
  | n, equal t₁ t₂ => (n, [], (equal t₁ t₂).code)
  | n, rel R ts => (n, [], (rel R ts).code)
  | _, imp φ ψ => impData L α (prenexData φ) (prenexData ψ)
  | _, all φ => allData (prenexData φ)

private theorem prenexData_fst {n : ℕ} (φ : L.BoundedFormula α n) : (prenexData φ).1 = n := by
  induction φ <;> simp [prenexData, impData, allData, *]

private theorem isPrenexWith_toPrenex {n : ℕ} (φ : L.BoundedFormula α n) :
    IsPrenexWith φ.toPrenex (prenexData φ).2.1 (prenexData φ).2.2 := by
  -- `toPrenex` keeps atomic formulas and commutes with `all` by its defining equations.
  induction φ with
  | falsum =>
    simp only [prenexData]
    rw [← code_bot (L := L) (α := α)]
    exact .of_isQF isQF_bot
  | equal t₁ t₂ => exact .of_isQF (IsAtomic.equal t₁ t₂).isQF
  | rel R ts => exact .of_isQF (IsAtomic.rel R ts).isQF
  | imp φ ψ ih₁ ih₂ =>
    simp only [prenexData, impData, prenexData_fst]
    exact ih₁.toPrenexImp ih₂
  | all φ ih => exact ih.all

/-! ### Reading the list encoding -/

private theorem step_of_mod_ne_one {e : ℕ} (he : e % 4 ≠ 1) (S : Stack) :
    step L α e S = Sum.inl e :: reduceTop L α S := by
  simp [step, he]

private theorem reduceTop_inl_of_mod_ne_three {e : ℕ} (he : e % 4 ≠ 3)
    (S : Stack) : reduceTop L α (Sum.inl e :: S) = Sum.inl e :: S := by
  simp [reduceTop, he]

private theorem reduceTop_inl_of_mod_eq_three {e : ℕ} (he : e % 4 = 3)
    (S : Stack) :
    reduceTop L α (Sum.inl e :: S) = reduceNumber L α (e / 4) S := by
  simp [reduceTop, he]

private theorem step_of_mod_eq_one {e : ℕ} (he : e % 4 = 1) (S : Stack) :
    step L α e S = pushRel L e S := by
  simp [step, he]

omit [Encodable α] [Encodable (Σ i, L.Functions i)] in
/-- The arity read off the code of a relation letter. -/
private theorem relArity_four_mul_encode_add_one (R : Σ n, L.Relations n) :
    relArity L (4 * encode R + 1) = R.1 := by
  simp [relArity, show (4 * encode R + 1) / 4 = encode R by omega]

/-- Reading a list of term letters pushes them on the stack. -/
private theorem reduceTop_run_append_of_forall {T : List ℕ} (hT : ∀ e ∈ T, e % 2 = 0)
    (l : List ℕ) :
    reduceTop L α (run L α (T ++ l)) = T.map Sum.inl ++ reduceTop L α (run L α l) := by
  induction T with
  | nil => simp
  | cons e T ih =>
    have he : e % 2 = 0 := hT e (by simp)
    rw [List.cons_append, run, List.foldr_cons, ← run,
      step_of_mod_ne_one (L := L) (α := α) (by omega),
      reduceTop_inl_of_mod_ne_three (L := L) (α := α) (by omega),
      ih fun e he => hT e (by simp [he]), List.map_cons, List.cons_append]

/-- The code of a term letter. -/
private theorem encode_inl_letter {k : ℕ} (t : L.Term (α ⊕ Fin k)) :
    encode (Sum.inl ⟨k, t⟩ : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) =
      2 * Nat.pair k (encode t) := by
  rw [encode_inl, encode_sigma_val, encode_nat]

/-- The code of a number letter. -/
private theorem encode_inr_inr_letter (j : ℕ) :
    encode (Sum.inr (Sum.inr j) : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) =
      4 * j + 3 := by
  simp only [encode_inr, encode_nat]
  omega

/-- The code of a relation letter. -/
private theorem encode_inr_inl_letter (R : Σ n, L.Relations n) :
    encode (Sum.inr (Sum.inl R) : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) =
      4 * encode R + 1 := by
  simp only [encode_inr, encode_inl]
  omega

/-- The stack after reading a number letter that is not the number of bound variables of an
atomic formula. -/
private theorem reduceTop_run_cons_number (j : ℕ) (l : List ℕ) :
    reduceTop L α (run L α ((4 * j + 3) :: l)) =
      reduceNumber L α j (reduceTop L α (run L α l)) := by
  rw [run, List.foldr_cons, ← run, step_of_mod_ne_one (L := L) (α := α) (by omega),
    reduceTop_inl_of_mod_eq_three (L := L) (α := α) (by omega)]
  congr 1
  omega

/-- Reading the list encoding of a formula in front of a list `l` of letters puts the data of
the prenex form of the formula on the stack of `l`. -/
private theorem popFormula_reduceTop_run {n : ℕ} (φ : L.BoundedFormula α n) (l : List ℕ) :
    popFormula (reduceTop L α (run L α (φ.listEncode.map encode ++ l))) =
      (prenexData φ, reduceTop L α (run L α l)) := by
  induction φ generalizing l with
  | falsum =>
    rw [listEncode, List.map_singleton, encode_inr_inr_letter, List.singleton_append,
      reduceTop_run_cons_number, reduceNumber, popFormula_inr, prenexData]
  | @equal n t₁ t₂ =>
    simp only [listEncode, List.map_cons, List.map_nil, encode_inl_letter, List.cons_append,
      List.nil_append]
    rw [run, List.foldr_cons, List.foldr_cons, ← run,
      step_of_mod_ne_one (L := L) (α := α) (by omega),
      step_of_mod_ne_one (L := L) (α := α) (by omega),
      reduceTop_inl_of_mod_ne_three (L := L) (α := α) (by omega),
      reduceTop_inl_of_mod_ne_three (L := L) (α := α) (by omega),
      popFormula_inl_inl, eqData, prenexData, code_def, ← encode_list_map_encode]
    simp [listEncode]
  | @rel n k R ts =>
    set T := (List.finRange k).map fun i => encode
      (Sum.inl ⟨n, ts i⟩ : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))
    have hT2 : ∀ e ∈ T, e % 2 = 0 := by simp [T, encode_inl]
    have hcode : (rel R ts).listEncode.map encode =
        (4 * encode (⟨k, R⟩ : Σ n, L.Relations n) + 1) :: (4 * n + 3) :: T := by
      simp [listEncode, T, ← encode_inr_inl_letter (L := L) (α := α),
        ← encode_inr_inr_letter (L := L) (α := α)]
    rw [hcode, List.cons_append, List.cons_append, run, List.foldr_cons, List.foldr_cons, ← run,
      step_of_mod_ne_one (L := L) (α := α) (e := 4 * n + 3) (by omega),
      reduceTop_run_append_of_forall hT2,
      step_of_mod_eq_one (L := L) (α := α) (e := 4 * encode (⟨k, R⟩ : Σ n, L.Relations n) + 1)
        (by omega), pushRel_inl,
      relArity_four_mul_encode_add_one, List.take_left' (by simp [T]),
      List.drop_left' (by simp [T])]
    simp only [List.map_map, Sum.elim_comp_inl, List.map_id]
    rw [show (4 * n + 3) / 4 = n by omega]
    rw [reduceTop, List.headI_cons, Sum.elim_inr, popFormula_inr, prenexData, code_def,
      encode_prod_val, encode_nat, ← encode_list_map_encode (rel R ts).listEncode, hcode]
  | imp φ ψ ih₁ ih₂ =>
    rw [listEncode, List.map_append, List.map_cons, encode_inr_inr_letter, List.cons_append,
      List.cons_append, List.append_assoc, reduceTop_run_cons_number, reduceNumber, ih₁, ih₂,
      popFormula_inr, prenexData]
  | all φ ih =>
    rw [listEncode, List.map_cons, encode_inr_inr_letter, List.cons_append,
      reduceTop_run_cons_number, reduceNumber, ih, popFormula_inr, prenexData]

/-- The code of the prenex normal form of a formula is `TauCeti.FormulaCode.toPrenex` applied to
the code of the formula. -/
theorem code_toPrenex {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.toPrenex.code = FormulaCode.toPrenex L α φ.code := by
  have h := popFormula_reduceTop_run φ []
  rw [List.append_nil] at h
  rw [FormulaCode.toPrenex, unpair_code_snd, ofNat_encode_list, h]
  exact (isPrenexWith_toPrenex φ).code_eq

/-! ### Checks

On codes, the universal quantifier of the antecedent of `(∀ x, ⊥) → ⊥` becomes an existential
quantifier in front of the implication. -/

example : FormulaCode.toPrenex L α ((⊥ : L.BoundedFormula α 1).all.imp ⊥).code =
    FormulaCode.ex (FormulaCode.imp (FormulaCode.bot 1) (FormulaCode.bot 1)) := by
  -- Raising the bound variables of falsum gives falsum, by the definition of `liftAt`.
  have h : ((⊥ : L.BoundedFormula α 0).liftAt 1 0 : L.BoundedFormula α 1) = ⊥ := rfl
  rw [← code_toPrenex]
  simp only [toPrenex, toPrenexImp, h, isQF_bot.toPrenexImpRight, code_ex, code_imp, code_bot]

end FirstOrder.Language.BoundedFormula

namespace TauCeti.FormulaCode

open FirstOrder Language

variable {L : Language.{u, v}} {α : Type w}
variable [Primcodable α] [Primcodable (Σ i, L.Functions i)] [Primcodable (Σ i, L.Relations i)]
  [L.PrimrecFunctionArity]

/-! ### Primitive recursiveness -/

private theorem primrec_liftIter : Primrec fun p : ℕ × ℕ × ℕ => liftIter L α p.1 p.2.1 p.2.2 :=
  Primrec.list_foldl (Primrec.list_range.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)
    ((primrec₂_liftAt L α).comp (Primrec.pair (.const 1)
      (Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd)))
      (Primrec.fst.comp .snd)).to₂

private theorem primrec₂_impData : Primrec₂ (impData L α) := by
  have n₁ : Primrec fun p : Data × Data => p.1.1 := Primrec.fst.comp .fst
  have q₁ : Primrec fun p : Data × Data => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp .fst)
  have c₁ : Primrec fun p : Data × Data => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp .fst)
  have q₂ : Primrec fun p : Data × Data => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have c₂ : Primrec fun p : Data × Data => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  exact Primrec.pair n₁ (Primrec.pair
    (Primrec.list_append.comp (Primrec.list_map q₁ (Primrec.not.comp .snd).to₂) q₂)
    (primrec₂_imp.comp
      (primrec_liftIter.comp (Primrec.pair (Primrec.nat_add.comp n₁ (Primrec.list_length.comp q₁))
        (Primrec.pair (Primrec.list_length.comp q₂) c₁)))
      (primrec_liftIter.comp (Primrec.pair n₁ (Primrec.pair (Primrec.list_length.comp q₁) c₂)))))

private theorem primrec_allData : Primrec allData :=
  Primrec.pair (Primrec.nat_sub.comp .fst (.const 1))
    (Primrec.pair (Primrec.list_cons.comp (.const true) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd))

private theorem primrec₂_eqData : Primrec₂ eqData := by
  have k : Primrec fun p : ℕ × ℕ => (p.1 / 2).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp .fst (.const 2)))
  exact Primrec.pair k (Primrec.pair (.const []) (Primrec₂.natPair.comp k
    (Primrec.encode.comp (Primrec.list_cons.comp .fst
      (Primrec.list_cons.comp .snd (.const []))))))

/-- The letter of a term-letter entry of the stack. -/
private theorem primrec_elimLetter :
    Primrec (Sum.elim id fun _ => 0 : ℕ ⊕ Data → ℕ) :=
  (Primrec.sumCasesOn .id Primrec.snd.to₂ (Primrec.const 0).to₂).of_eq fun x => by
    cases x <;> rfl

private theorem primrec_popFormula : Primrec popFormula :=
  Primrec.sumCasesOn Primrec.list_headI
    (Primrec.pair (primrec₂_eqData.comp .snd
      (primrec_elimLetter.comp (Primrec.list_headI.comp (Primrec.list_tail.comp .fst))))
      (Primrec.list_tail.comp (Primrec.list_tail.comp .fst))).to₂
    (Primrec.pair .snd (Primrec.list_tail.comp .fst)).to₂

private theorem primrec₂_reduceNumber : Primrec₂ (reduceNumber L α) := by
  have hp : Primrec fun p : ℕ × Stack => popFormula p.2 := primrec_popFormula.comp .snd
  have hpp : Primrec fun p : ℕ × Stack => popFormula (popFormula p.2).2 :=
    primrec_popFormula.comp (Primrec.snd.comp hp)
  have h0 : Primrec fun p : ℕ × Stack =>
      (Sum.inr (impData L α (popFormula p.2).1 (popFormula (popFormula p.2).2).1) ::
        (popFormula (popFormula p.2).2).2 : Stack) :=
    Primrec.list_cons.comp (Primrec.sumInr.comp (primrec₂_impData.comp (Primrec.fst.comp hp)
      (Primrec.fst.comp hpp))) (Primrec.snd.comp hpp)
  have h1 : Primrec fun p : ℕ × Stack =>
      (Sum.inr (allData (popFormula p.2).1) :: (popFormula p.2).2 : Stack) :=
    Primrec.list_cons.comp (Primrec.sumInr.comp (primrec_allData.comp (Primrec.fst.comp hp)))
      (Primrec.snd.comp hp)
  have h2 : Primrec fun p : ℕ × Stack =>
      (Sum.inr (p.1, [], FormulaCode.bot p.1) :: p.2 : Stack) :=
    Primrec.list_cons.comp (Primrec.sumInr.comp (Primrec.pair .fst (Primrec.pair (.const [])
      (primrec_bot.comp .fst)))) .snd
  refine (Primrec.nat_casesOn .fst h0 (Primrec.nat_casesOn .snd (h1.comp .fst)
    (h2.comp (Primrec.pair .snd (Primrec.snd.comp (Primrec.fst.comp .fst)))).to₂).to₂).of_eq ?_
  rintro ⟨_ | _ | j, S⟩ <;> rfl

private theorem primrec_reduceTop : Primrec (reduceTop L α) :=
  Primrec.sumCasesOn Primrec.list_headI
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 4)) (.const 3))
      (primrec₂_reduceNumber.comp (Primrec.nat_div.comp .snd (.const 4))
        (Primrec.list_tail.comp .fst)) .fst).to₂
    Primrec.fst.to₂

/-- The quantifiers on codes applied to the code of a matrix. -/
private theorem primrec₂_quantify : Primrec₂ quantify :=
  Primrec.list_foldr .fst .snd
    (Primrec.cond (Primrec.fst.comp .snd) (primrec_all.comp (Primrec.snd.comp .snd))
      (primrec_ex.comp (Primrec.snd.comp .snd))).to₂

variable [L.PrimrecRelationArity]

omit [Primcodable (Σ i, L.Functions i)] [L.PrimrecFunctionArity] in
private theorem primrec_relArity : Primrec (relArity L) :=
  Primrec.option_getD.comp (Primrec.option_map (Primrec.decode.comp
    (Primrec.nat_div.comp .id (.const 4))) (PrimrecRelationArity.primrec_fst.comp .snd).to₂)
    (.const 0)

omit [Primcodable (Σ i, L.Functions i)] [L.PrimrecFunctionArity] in
private theorem primrec₂_pushRel : Primrec₂ (pushRel L) := by
  have a : Primrec fun q : (ℕ × Stack) × ℕ => relArity L q.1.1 :=
    primrec_relArity.comp (Primrec.fst.comp .fst)
  have t : Primrec fun q : (ℕ × Stack) × ℕ => q.1.2.tail :=
    Primrec.list_tail.comp (Primrec.snd.comp .fst)
  have k : Primrec fun q : (ℕ × Stack) × ℕ => q.2 / 4 := Primrec.nat_div.comp .snd (.const 4)
  exact Primrec.sumCasesOn (Primrec.list_headI.comp .snd)
    (Primrec.list_cons.comp (Primrec.sumInr.comp (Primrec.pair k (Primrec.pair (.const [])
      (Primrec₂.natPair.comp k (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.fst.comp .fst)
        (Primrec.list_cons.comp .snd (Primrec.list_map (Primrec.list_take.comp a t)
          (primrec_elimLetter.comp .snd).to₂))))))))
      (Primrec.list_drop.comp a t)).to₂
    (Primrec.const []).to₂

private theorem primrec₂_step : Primrec₂ (step L α) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 4)) (.const 1)) primrec₂_pushRel
    (Primrec.list_cons.comp (Primrec.sumInl.comp .fst) (primrec_reduceTop.comp .snd))

private theorem primrec_run : Primrec (run L α) :=
  Primrec.list_foldr .id (.const []) (primrec₂_step.comp (Primrec.fst.comp .snd)
    (Primrec.snd.comp .snd)).to₂

/-- The prenex normal form is primitive recursive on codes of formulas, for primitively encoded
variables and symbols whose arities are primitive recursive. -/
theorem primrec_toPrenex : Primrec (FormulaCode.toPrenex L α) := by
  have h : Primrec fun c : ℕ =>
      (popFormula (reduceTop L α (run L α (ofNat (List ℕ) c.unpair.2)))).1 :=
    Primrec.fst.comp (primrec_popFormula.comp (primrec_reduceTop.comp (primrec_run.comp
      ((Primrec.ofNat _).comp (Primrec.snd.comp Primrec.unpair)))))
  exact primrec₂_quantify.comp (Primrec.fst.comp (Primrec.snd.comp h))
    (Primrec.snd.comp (Primrec.snd.comp h))

end TauCeti.FormulaCode
