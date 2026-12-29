/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import TauCeti.Computability.Primrec.Int
public import TauCeti.Computability.Primrec.List
public import TauCeti.ModelTheory.Encoding.Term
public import TauCeti.NumberTheory.Dioph.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Computability.Primrec.Basic

/-!
# Effective coding of integer polynomials

Mathlib's `Poly α` is a subtype of functions `(α → ℕ) → ℤ` carrying a propositional polynomiality
certificate, so a bare `Poly` supplies no syntactic tree for computable algorithms. This file
provides a finite, primitive-recursively encoded syntax `TauCeti.PolyExpr α` for integer
polynomials in variables `α`, with signed integer coefficients, constants, variables, addition and
multiplication (and derived negation and subtraction).

By identifying `PolyExpr α` with the terms of a small first-order language having `ℤ` as 0-ary
constants and two binary symbols for addition and multiplication, `PolyExpr α` inherits Mathlib's
term encoding (`Encodable`) for any `Encodable α`, and TauCeti's primitive-recursive term encoding
(`Primcodable`) and structural recursion (`Primrec₂.polyExpr_rec`) for any `Primcodable α`.
Consequently:

* evaluation `PolyExpr.eval` agrees with `MvPolynomial.eval` on integer assignments `α → ℤ` and
  with `Poly` evaluation on natural assignments `α → ℕ` (cast to `ℤ`), and is primitive recursive
  whenever variable evaluation is (`Primrec₂.polyExpr_eval`);
* canonical normalization `PolyExpr.normalize` (and `PolyExpr.normalizeSum` on `α ⊕ β`, keeping
  free and witness variable blocks separated) preserves evaluation and the decoded `MvPolynomial`,
  is idempotent, identifies two expressions exactly when they denote the same multivariate integer
  polynomial, produces expressions of the form `PolyExpr.ofTerms l` for canonical term lists
  (`PolyExpr.IsCanonical`, `PolyExpr.exists_isCanonical_normalize`, `PolyExpr.normalize_ofTerms`,
  `PolyExpr.exists_normalizeSum_eq_ofTerms`, `PolyExpr.normalizeSum_ofTerms`), and is primitive
  recursive when `α` (and `β`) carry a `LinearOrder` whose strict order `<` is primitive recursive
  (`Primrec.polyExpr_normalize`, `Primrec.polyExpr_normalizeSum`).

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

@[simp]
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

section TermEquiv

open FirstOrder FirstOrder.Language

/-- The first-order signature of integer polynomials: signed integer constants in arity `0`,
addition (`false`) and multiplication (`true`) in arity `2`, and no other symbols. -/
@[expose]
def lang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ℤ
    | 2 => Bool
    | _ => PEmpty
  Relations _ := PEmpty

/-- Equivalence identifying the function symbols of `PolyExpr.lang` with `ℤ ⊕ Bool`. -/
def sigmaFunctionsEquiv : (Σ n, lang.Functions n) ≃ ℤ ⊕ Bool where
  toFun
    | ⟨0, c⟩ => Sum.inl c
    | ⟨2, b⟩ => Sum.inr b
    | ⟨1, e⟩ => PEmpty.elim e
    | ⟨_ + 3, e⟩ => PEmpty.elim e
  invFun
    | Sum.inl c => ⟨0, c⟩
    | Sum.inr b => ⟨2, b⟩
  left_inv := by
    rintro ⟨n, f⟩
    match n with
    | 0 => rfl
    | 2 => rfl
    | 1 => exact PEmpty.elim f
    | _ + 3 => exact PEmpty.elim f
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

@[simp] theorem sigmaFunctionsEquiv_zero (c : ℤ) :
    sigmaFunctionsEquiv ⟨0, c⟩ = Sum.inl c := (rfl)

@[simp] theorem sigmaFunctionsEquiv_two (b : Bool) :
    sigmaFunctionsEquiv ⟨2, b⟩ = Sum.inr b := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_inl (c : ℤ) :
    sigmaFunctionsEquiv.symm (Sum.inl c) = ⟨0, c⟩ := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_inr (b : Bool) :
    sigmaFunctionsEquiv.symm (Sum.inr b) = ⟨2, b⟩ := (rfl)

/-- The function symbols of `PolyExpr.lang` are primitively coded via `sigmaFunctionsEquiv`. -/
instance instPrimcodableSigmaFunctions : Primcodable (Σ n, lang.Functions n) :=
  Primcodable.ofEquiv (ℤ ⊕ Bool) sigmaFunctionsEquiv

/-- The arity of a function symbol of `PolyExpr.lang` is primitive recursive. -/
instance instPrimrecFunctionArity : lang.PrimrecFunctionArity where
  primrec_fst :=
    ((Primrec₂.sumElim (Primrec.const 0).to₂ (Primrec.const 2).to₂).comp
      (Primrec.const ()) Primrec.of_equiv).of_eq fun s => by
      rcases s with ⟨n, f⟩
      match n with
      | 0 => rfl
      | 2 => rfl
      | 1 => exact PEmpty.elim f
      | _ + 3 => exact PEmpty.elim f

private def toTerm : PolyExpr α → lang.Term α
  | const c => Term.func (l := 0) c Fin.elim0
  | var i => Term.var i
  | add p q => Term.func (l := 2) false ![toTerm p, toTerm q]
  | mul p q => Term.func (l := 2) true ![toTerm p, toTerm q]

private def ofTerm : lang.Term α → PolyExpr α
  | Term.var i => var i
  | Term.func (l := 0) c _ => const c
  | Term.func (l := 2) false ts => add (ofTerm (ts 0)) (ofTerm (ts 1))
  | Term.func (l := 2) true ts => mul (ofTerm (ts 0)) (ofTerm (ts 1))
  | Term.func (l := 1) e _ => PEmpty.elim e
  | Term.func (l := _ + 3) e _ => PEmpty.elim e

private theorem ofTerm_toTerm (e : PolyExpr α) : ofTerm (toTerm e) = e := by
  induction e <;> simp [toTerm, ofTerm, *]

private theorem toTerm_ofTerm (t : lang.Term α) : toTerm (ofTerm t) = t := by
  induction t with
  | var i => rfl
  | @func n f ts ih =>
    match n with
    | 0 =>
      simp only [ofTerm, toTerm]
      congr 1
      ext i
      exact i.elim0
    | 2 =>
      cases f <;>
      · simp only [ofTerm, toTerm]
        congr 1
        ext i
        fin_cases i <;> simp [ih]
    | 1 => exact PEmpty.elim f
    | _ + 3 => exact PEmpty.elim f

/-- Equivalence between `PolyExpr α` and first-order terms over `PolyExpr.lang`. -/
def equivTerm : PolyExpr α ≃ lang.Term α where
  toFun := toTerm
  invFun := ofTerm
  left_inv := ofTerm_toTerm
  right_inv := toTerm_ofTerm

@[simp] theorem equivTerm_const (c : ℤ) :
    equivTerm (const c : PolyExpr α) = Term.func (l := 0) c Fin.elim0 := (rfl)

@[simp] theorem equivTerm_var (i : α) :
    equivTerm (var i) = Term.var i := (rfl)

@[simp] theorem equivTerm_add (p q : PolyExpr α) :
    equivTerm (add p q) = Term.func (l := 2) false ![equivTerm p, equivTerm q] := (rfl)

@[simp] theorem equivTerm_mul (p q : PolyExpr α) :
    equivTerm (mul p q) = Term.func (l := 2) true ![equivTerm p, equivTerm q] := (rfl)

@[simp] theorem equivTerm_symm_var (i : α) :
    equivTerm.symm (Term.var i) = var i := (rfl)

@[simp] theorem equivTerm_symm_const (c : ℤ) (ts : Fin 0 → lang.Term α) :
    equivTerm.symm (Term.func (l := 0) c ts) = const c := (rfl)

@[simp] theorem equivTerm_symm_add (ts : Fin 2 → lang.Term α) :
    equivTerm.symm (Term.func (l := 2) false ts) =
      add (equivTerm.symm (ts 0)) (equivTerm.symm (ts 1)) := (rfl)

@[simp] theorem equivTerm_symm_mul (ts : Fin 2 → lang.Term α) :
    equivTerm.symm (Term.func (l := 2) true ts) =
      mul (equivTerm.symm (ts 0)) (equivTerm.symm (ts 1)) := (rfl)

/-- `equivTerm` intertwines variable renaming `PolyExpr.map` with
`FirstOrder.Language.Term.relabel`. -/
@[simp]
theorem equivTerm_map (f : α → β) (e : PolyExpr α) :
    equivTerm (e.map f) = (equivTerm e).relabel f := by
  induction e with
  | const c =>
    simp only [map_const, equivTerm_const, Term.relabel]
    congr 1
    ext i
    exact i.elim0
  | var i => rfl
  | add p q hp hq =>
    simp only [map_add, equivTerm_add, Term.relabel]
    congr 1
    ext i
    fin_cases i <;> simp [hp, hq]
  | mul p q hp hq =>
    simp only [map_mul, equivTerm_mul, Term.relabel]
    congr 1
    ext i
    fin_cases i <;> simp [hp, hq]

/-- `PolyExpr α` inherits an encoding from any `Encodable α`, via its equivalence with terms of
the polynomial signature (`FirstOrder.Language.Term`). -/
instance instEncodable [Encodable α] : Encodable (PolyExpr α) :=
  Encodable.ofEquiv (lang.Term α) equivTerm

/-- `PolyExpr α` inherits a primitive-recursive encoding from any `Primcodable α`, via its
equivalence with terms of the polynomial signature (`FirstOrder.Language.Term`). -/
instance instPrimcodable [Primcodable α] : Primcodable (PolyExpr α) :=
  Primcodable.ofEquiv (lang.Term α) equivTerm

/-- The primitive encoding of `PolyExpr α` agrees with `PolyExpr.instEncodable`. -/
theorem toEncodable_instPrimcodable [Primcodable α] :
    (Primcodable.toEncodable : Encodable (PolyExpr α)) = instEncodable :=
  (rfl)

/-- `PolyExpr.const` is primitive recursive. -/
theorem primrec_const [Primcodable α] : Primrec (const (α := α)) := by
  have hterm : Primrec fun c : ℤ => equivTerm (const c : PolyExpr α) :=
    Term.primrec_listEncode_iff.1 <|
      (Primrec.list_cons.comp
        (Primrec.sumInr.comp (Primrec.of_equiv_symm.comp Primrec.sumInl))
        (Primrec.const [])).of_eq fun c => by
          simp [Term.listEncode]
  exact ((Primrec.of_equiv_symm (e := equivTerm)).comp hterm).of_eq fun c =>
    equivTerm.symm_apply_apply (const c)

/-- `PolyExpr.var` is primitive recursive. -/
theorem primrec_var [Primcodable α] : Primrec (var (α := α)) :=
  ((Primrec.of_equiv_symm (e := equivTerm)).comp Term.primrec_var).of_eq fun i =>
    equivTerm_symm_var i

private theorem primrec₂_binop [Primcodable α] (b : Bool) :
    Primrec₂ fun p q : PolyExpr α =>
      equivTerm.symm (Term.func (l := 2) b ![equivTerm p, equivTerm q]) := by
  have hts : Primrec fun x : PolyExpr α × PolyExpr α => ![equivTerm x.1, equivTerm x.2] :=
    (Primrec.fin_cons.comp ((Primrec.of_equiv (e := equivTerm)).comp Primrec.fst)
      (Primrec.fin_cons.comp ((Primrec.of_equiv (e := equivTerm)).comp Primrec.snd)
        (Primrec.const Fin.elim0))).of_eq fun x => by
          ext i
          fin_cases i <;> rfl
  exact ((Primrec.of_equiv_symm (e := equivTerm)).comp
    ((Term.primrec_func (L := lang) (n := 2) b).comp hts)).to₂

/-- `PolyExpr.add` is primitive recursive. -/
theorem primrec₂_add [Primcodable α] : Primrec₂ (add (α := α)) :=
  (primrec₂_binop false).of_eq fun p q => by simp

/-- `PolyExpr.mul` is primitive recursive. -/
theorem primrec₂_mul [Primcodable α] : Primrec₂ (mul (α := α)) :=
  (primrec₂_binop true).of_eq fun p q => by simp

/-- `PolyExpr.neg` is primitive recursive. -/
theorem primrec_neg [Primcodable α] : Primrec (neg (α := α)) :=
  primrec₂_mul.comp (Primrec.const (const (-1))) .id

/-- `PolyExpr.sub` is primitive recursive. -/
theorem primrec₂_sub [Primcodable α] : Primrec₂ (sub (α := α)) :=
  (primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)).to₂

private theorem primrec₂_termRecStep {σ : Type*} [Primcodable β] [Primcodable σ]
    {fconst : β → ℤ → σ} {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    Primrec₂ fun (b : β) (p : (Σ i, lang.Functions i) × List (Option σ)) =>
      Sum.elim
        (fun c => some (fconst b c))
        (fun op => (p.2[0]?.bind id).bind fun x => (p.2[1]?.bind id).map fun y =>
          if op then fmul b (x, y) else fadd b (x, y))
        (sigmaFunctionsEquiv p.1) := by
  have hget (k : ℕ) :
      Primrec fun q : β × ((Σ i, lang.Functions i) × List (Option σ)) =>
        q.2.2[k]?.bind id :=
    Primrec.list_getElem?_bind_id.comp (Primrec.snd.comp Primrec.snd) (Primrec.const k)
  have hbin (op : β → σ × σ → σ) (hop : Primrec₂ op) :
      Primrec₂ fun (b : β) (p : (Σ i, lang.Functions i) × List (Option σ)) =>
        (p.2[0]?.bind id).bind fun x => (p.2[1]?.bind id).map fun y => op b (x, y) :=
    (Primrec.option_bind (hget 0)
      (Primrec.option_map ((hget 1).comp Primrec.fst)
        (hop.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂).to₂
  have hbool : Primrec₂ fun (q : β × ((Σ i, lang.Functions i) × List (Option σ)))
      (op : Bool) =>
      (q.2.2[0]?.bind id).bind fun x => (q.2.2[1]?.bind id).map fun y =>
        if op then fmul q.1 (x, y) else fadd q.1 (x, y) :=
    (Primrec.cond Primrec.snd
      ((hbin fmul hm).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      ((hbin fadd ha).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))).to₂.of_eq
      fun q op => by cases op <;> simp
  exact ((Primrec₂.sumElim
    (Primrec.option_some.comp (hc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
    hbool).comp
    .id
    (Primrec.of_equiv.comp (Primrec.fst.comp Primrec.snd))).to₂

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
    Primrec₂ f := by
  have hterm : Primrec₂ fun (b : β) (t : lang.Term α) => some (f b (equivTerm.symm t)) :=
    Term.primrec₂_of_rec (L := lang)
      (g := fun b a => some (fvar b a))
      (Primrec.option_some.comp hv).to₂
      (primrec₂_termRecStep hc ha hm)
      (fun b a => by simp [hvar])
      (fun b {l} F ts => by
        match l with
        | 0 =>
          exact (congrArg (fun e => some (f b e)) (equivTerm_symm_const F ts)).trans
            ((congrArg some (hconst b F)).trans
              (congrArg (Sum.elim (fun c => some (fconst b c)) (fun _ => none))
                (sigmaFunctionsEquiv_zero F)).symm)
        | 2 => cases F <;> simp [hadd, hmul]
        | 1 => exact PEmpty.elim F
        | _ + 3 => exact PEmpty.elim F)
  exact Primrec₂.option_some_iff.1 <|
    (hterm.comp Primrec.fst ((Primrec.of_equiv (e := equivTerm)).comp Primrec.snd)).to₂.of_eq
      fun b e => by rw [equivTerm.symm_apply_apply]

/-- Mapping variables along a primitive-recursive function is primitive recursive on `PolyExpr`. -/
theorem _root_.Primrec.polyExpr_map [Primcodable α] [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (map f) :=
  ((Primrec.of_equiv_symm (e := equivTerm)).comp
    ((Term.primrec_relabel (L := lang) hf).comp
      (Primrec.of_equiv (e := equivTerm)))).of_eq fun e => by
    rw [← equivTerm_map, equivTerm.symm_apply_apply]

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

end TermEquiv

section OfTerms

/-- Build a monomial expression as a right-associated product of variables ending in `const 1`. -/
def ofMono (m : List α) : PolyExpr α :=
  m.foldr (fun a acc => mul (var a) acc) (const 1)

@[simp] theorem ofMono_nil : ofMono ([] : List α) = const 1 := (rfl)

@[simp] theorem ofMono_cons (a : α) (m : List α) :
    ofMono (a :: m) = mul (var a) (ofMono m) := (rfl)

@[simp]
theorem ofMono_map (f : α → β) (m : List α) :
    (ofMono m).map f = ofMono (m.map f) := by
  induction m <;> simp [*]

/-- Evaluating `ofMono m` gives the product of the assigned values of its variables. -/
@[simp]
theorem eval_ofMono (v : α → ℤ) (m : List α) :
    (ofMono m).eval v = (m.map v).prod := by
  induction m <;> simp [*]

/-- The multivariate polynomial decoded from `ofMono m` is the product of its variables. -/
@[simp]
theorem toMvPolynomial_ofMono (m : List α) :
    (ofMono m).toMvPolynomial = (m.map MvPolynomial.X).prod := by
  induction m <;> simp [*]

/-- Building a monomial expression from a variable list is primitive recursive. -/
theorem primrec_ofMono [Primcodable α] : Primrec (ofMono (α := α)) :=
  Primrec.list_foldr .id (Primrec.const (const 1))
    (primrec₂_mul.comp (primrec_var.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- `ofMono` is injective on variable lists. -/
theorem ofMono_injective : Function.Injective (ofMono (α := α)) := by
  intro m₁ m₂ h
  induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons b m₂ => simp [ofMono_nil, ofMono_cons] at h
  | cons a m₁ ih =>
    cases m₂ with
    | nil => simp [ofMono_nil, ofMono_cons] at h
    | cons b m₂ =>
      simp only [ofMono_cons, mul.injEq, var.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

/-- Build a polynomial expression as a right-associated sum of scalar multiples of monomials ending
in `const 0`. -/
def ofTerms (l : List (ℤ × List α)) : PolyExpr α :=
  l.foldr (fun t acc => add (mul (const t.1) (ofMono t.2)) acc) (const 0)

@[simp] theorem ofTerms_nil : ofTerms ([] : List (ℤ × List α)) = const 0 := (rfl)

@[simp] theorem ofTerms_cons (t : ℤ × List α) (l : List (ℤ × List α)) :
    ofTerms (t :: l) = add (mul (const t.1) (ofMono t.2)) (ofTerms l) := (rfl)

@[simp]
theorem ofTerms_map (f : α → β) (l : List (ℤ × List α)) :
    (ofTerms l).map f = ofTerms (l.map (Prod.map id (List.map f))) := by
  induction l <;> simp [*]

/-- Evaluating `ofTerms l` gives the sum of each coefficient times the product of its monomial
variables. -/
@[simp]
theorem eval_ofTerms (v : α → ℤ) (l : List (ℤ × List α)) :
    (ofTerms l).eval v = (l.map fun t => t.1 * (t.2.map v).prod).sum := by
  induction l <;> simp [*]

/-- The multivariate polynomial decoded from `ofTerms l` is the sum of the corresponding scalar
multiples of variable products. -/
@[simp]
theorem toMvPolynomial_ofTerms (l : List (ℤ × List α)) :
    (ofTerms l).toMvPolynomial =
      (l.map fun t => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum := by
  induction l <;> simp [*]

/-- Building a polynomial expression from a list of `(coefficient, monomial)` terms is primitive
recursive. -/
theorem primrec_ofTerms [Primcodable α] : Primrec (ofTerms (α := α)) :=
  Primrec.list_foldr .id (Primrec.const (const 0))
    (primrec₂_add.comp
      (primrec₂_mul.comp (primrec_const.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec_ofMono.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- `ofTerms` is injective on term lists. -/
theorem ofTerms_injective : Function.Injective (ofTerms (α := α)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons s l₂ => simp [ofTerms_nil, ofTerms_cons] at h
  | cons t l₁ ih =>
    cases l₂ with
    | nil => simp [ofTerms_nil, ofTerms_cons] at h
    | cons s l₂ =>
      simp only [ofTerms_cons, add.injEq, mul.injEq, const.injEq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 (ofMono_injective h.1.2)) (ih h.2)

end OfTerms

section Normalize

variable [LinearOrder α]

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

/-- A term list is canonical if its monomials are strictly increasing in the lexicographic list
order, every coefficient is nonzero, and every monomial variable list is sorted. -/
def IsCanonical (l : List (ℤ × List α)) : Prop :=
  l.Pairwise (fun t₁ t₂ => t₁.2 < t₂.2) ∧ ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (· ≤ ·)

/-- Unfolding characterization of `IsCanonical`. -/
theorem isCanonical_iff {l : List (ℤ × List α)} :
    IsCanonical l ↔
      l.Pairwise (fun t₁ t₂ => t₁.2 < t₂.2) ∧ ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (· ≤ ·) :=
  Iff.rfl

/-- The empty term list is canonical. -/
@[simp]
theorem isCanonical_nil : IsCanonical ([] : List (ℤ × List α)) :=
  ⟨.nil, by simp⟩

private noncomputable def evalTerms (l : List (ℤ × List α)) : MvPolynomial α ℤ :=
  (l.map fun t => MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1).sum

private theorem evalTerms_nil : evalTerms ([] : List (ℤ × List α)) = 0 := by
  simp [evalTerms]

private theorem evalTerms_cons (t : ℤ × List α) (l : List (ℤ × List α)) :
    evalTerms (t :: l) =
      MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1 + evalTerms l := by
  simp [evalTerms]

private theorem toMvPolynomial_ofTerms_eq_evalTerms (l : List (ℤ × List α)) :
    (ofTerms l).toMvPolynomial = evalTerms l := by
  rw [toMvPolynomial_ofTerms, evalTerms]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [← Multiset.prod_coe, ← Multiset.map_coe, prod_map_X_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one]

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
    · exact isCanonical_nil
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
  | nil => simp [addTerms, evalTerms_nil]
  | cons t l₁ ih =>
    rw [addTerms, List.foldr_cons, evalTerms_insertTerm, ← addTerms, ih, evalTerms_cons, add_assoc]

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
    l₂.foldr (fun t₂ acc' =>
      insertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) []

private theorem evalTerms_mulTerms (l₁ l₂ : List (ℤ × List α)) :
    evalTerms (mulTerms l₁ l₂) = evalTerms l₁ * evalTerms l₂ := by
  have inner (t₁ : ℤ × List α) (l : List (ℤ × List α)) (acc : List (ℤ × List α)) :
      evalTerms (l.foldr (fun t₂ acc' =>
        insertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) =
      MvPolynomial.monomial (Multiset.toFinsupp (t₁.2 : Multiset α)) t₁.1 * evalTerms l +
        evalTerms acc := by
    induction l with
    | nil => simp [evalTerms_nil]
    | cons t₂ l ih =>
      have hmerge :
          Multiset.toFinsupp (((t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) : Multiset α) =
          Multiset.toFinsupp (t₁.2 : Multiset α) + Multiset.toFinsupp (t₂.2 : Multiset α) := by
        rw [Multiset.coe_eq_coe.2 (List.perm_insertionSort (· ≤ ·) (t₁.2 ++ t₂.2)),
          ← Multiset.coe_add, Multiset.toFinsupp_add]
      rw [List.foldr_cons, evalTerms_insertTerm, ih, evalTerms_cons, hmerge,
        mul_add, MvPolynomial.monomial_mul_monomial]
      abel_nf
  induction l₁ with
  | nil => simp [mulTerms, evalTerms_nil]
  | cons t₁ l₁ ih =>
    rw [mulTerms, List.foldr_cons, inner, ← mulTerms, ih, evalTerms_cons, add_mul]

private theorem isCanonical_mulTerms (l₁ l₂ : List (ℤ × List α)) :
    IsCanonical (mulTerms l₁ l₂) := by
  have inner (t₁ : ℤ × List α) (l : List (ℤ × List α))
      (acc : List (ℤ × List α)) (hacc : IsCanonical acc) :
      IsCanonical (l.foldr (fun t₂ acc' =>
        insertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) := by
    induction l with
    | nil => exact hacc
    | cons t₂ l ih =>
      exact isCanonical_insertTerm (List.pairwise_insertionSort (· ≤ ·) (t₁.2 ++ t₂.2)) ih
  induction l₁ with
  | nil => exact isCanonical_nil
  | cons t₁ l₁ ih => exact inner t₁ l₂ _ ih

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
    · exact isCanonical_nil
    · exact ⟨List.pairwise_singleton _ _, by simp [h]⟩
  | var i => exact ⟨List.pairwise_singleton _ _, by simp [toTerms]⟩
  | add p q hp hq => exact isCanonical_addTerms (fun t ht => (hp.2 t ht).2) hq
  | mul _ _ _ _ => exact isCanonical_mulTerms _ _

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
        have := (Multiset.coe_eq_coe.1 (Multiset.toFinsupp.injective (hd.trans heq.symm)))
          |>.eq_of_pairwise' hs.2 (hmem' u hu).2
        exact ne_of_lt (hslt u hu) this
      have hih := ih ⟨hpair', hmem'⟩
      rw [hnone] at hih
      rw [hih, add_zero]
      simp [hd]
    · have hih := ih ⟨hpair', hmem'⟩
      rw [hih]
      simp [hd, Ne.symm hd]

private theorem coeff_evalTerms_eq_iff_mem {l : List (ℤ × List α)} (hl : IsCanonical l)
    {c : ℤ} {m : List α} (hm : m.Pairwise (· ≤ ·)) (hc : c ≠ 0) :
    (evalTerms l).coeff (Multiset.toFinsupp (m : Multiset α)) = c ↔ (c, m) ∈ l := by
  classical
  rw [coeff_evalTerms_of_canonical hl]
  cases hf : l.find? (fun u =>
      decide (Multiset.toFinsupp (u.2 : Multiset α) = Multiset.toFinsupp (m : Multiset α))) with
  | none =>
    refine ⟨fun h => (hc h.symm).elim, fun hmem => ?_⟩
    have := List.find?_eq_none.1 hf (c, m) hmem
    simp at this
  | some u =>
    have hu := List.mem_of_find?_eq_some hf
    have heq := of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1
    have hum : u.2 = m :=
      (Multiset.coe_eq_coe.1 (Multiset.toFinsupp.injective heq)).eq_of_pairwise' (hl.2 u hu).2 hm
    refine ⟨fun h => (Prod.ext h hum : u = (c, m)) ▸ hu, fun hmem => ?_⟩
    have hnodup : (l.map Prod.snd).Nodup := (hl.1.map Prod.snd fun _ _ h => h).nodup
    have : u = (c, m) := List.inj_on_of_nodup_map hnodup hu hmem hum
    simp [this]

private theorem mem_of_isCanonical_of_evalTerms_eq {l l' : List (ℤ × List α)}
    (hl : IsCanonical l) (hl' : IsCanonical l') (h : evalTerms l = evalTerms l')
    {t : ℤ × List α} (ht : t ∈ l) : t ∈ l' := by
  obtain ⟨hc, hm⟩ := hl.2 t ht
  exact (coeff_evalTerms_eq_iff_mem hl' hm hc).1 <|
    h ▸ (coeff_evalTerms_eq_iff_mem hl hm hc).2 ht

private theorem eq_of_isCanonical_of_evalTerms_eq {l₁ l₂ : List (ℤ × List α)}
    (h₁ : IsCanonical l₁) (h₂ : IsCanonical l₂) (he : evalTerms l₁ = evalTerms l₂) : l₁ = l₂ := by
  let r : (ℤ × List α) → (ℤ × List α) → Prop := fun x y => x.2 < y.2
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm r := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) h₁.1 h₂.1 fun _ =>
    ⟨mem_of_isCanonical_of_evalTerms_eq h₁ h₂ he, mem_of_isCanonical_of_evalTerms_eq h₂ h₁ he.symm⟩

/-- Recursively normalize a polynomial expression into a canonical sorted sum of monomials,
combining like terms and dropping zero terms. -/
def normalize (e : PolyExpr α) : PolyExpr α :=
  ofTerms (toTerms e)

/-- Normalization preserves the decoded multivariate integer polynomial. -/
@[simp]
theorem toMvPolynomial_normalize (e : PolyExpr α) :
    e.normalize.toMvPolynomial = e.toMvPolynomial := by
  rw [normalize, toMvPolynomial_ofTerms_eq_evalTerms, evalTerms_toTerms]

/-- Normalization preserves integer evaluation. -/
@[simp]
theorem eval_normalize (v : α → ℤ) (e : PolyExpr α) : e.normalize.eval v = e.eval v := by
  rw [eval_eq_mvPolynomial_eval, eval_eq_mvPolynomial_eval, toMvPolynomial_normalize]

/-- Normalization preserves the decoded `Poly α`. -/
@[simp]
theorem toPoly_normalize (e : PolyExpr α) : e.normalize.toPoly = e.toPoly := by
  rw [toPoly_eq, toPoly_eq, toMvPolynomial_normalize]

/-- Every normalized expression is `ofTerms l` for some canonical term list `l`. -/
theorem exists_isCanonical_normalize (e : PolyExpr α) :
    ∃ l : List (ℤ × List α), IsCanonical l ∧ e.normalize = ofTerms l :=
  ⟨toTerms e, isCanonical_toTerms e, rfl⟩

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

/-- Normalization leaves `ofTerms l` unchanged whenever `l` is canonical. -/
theorem normalize_ofTerms {l : List (ℤ × List α)} (hl : IsCanonical l) :
    (ofTerms l).normalize = ofTerms l := by
  have he : evalTerms (toTerms (ofTerms l)) = evalTerms l := by
    rw [evalTerms_toTerms, toMvPolynomial_ofTerms_eq_evalTerms]
  exact congrArg ofTerms (eq_of_isCanonical_of_evalTerms_eq (isCanonical_toTerms (ofTerms l)) hl he)

/-- Normalization is idempotent. -/
@[simp]
theorem normalize_normalize (e : PolyExpr α) : e.normalize.normalize = e.normalize :=
  (normalize_eq_iff _ _).2 (toMvPolynomial_normalize e)

/-- Normalizing the zero constant yields the zero constant. -/
@[simp]
theorem normalize_const_zero : (const 0 : PolyExpr α).normalize = const 0 := by
  simpa only [ofTerms_nil] using normalize_ofTerms (isCanonical_nil (α := α))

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
  have hsort : Primrec (List.insertionSort ((· ≤ ·) : α → α → Prop)) :=
    Primrec.list_insertionSort (· ≤ ·) hle
  have hmerge : Primrec₂ fun m₁ m₂ : List α => (m₁ ++ m₂).insertionSort (· ≤ ·) :=
    (hsort.comp Primrec.list_append).to₂
  have hinsT := primrec₂_insertTerm hlt
  have hinner : Primrec₂ fun (p : (ℤ × List α) × List (ℤ × List α)) (acc : List (ℤ × List α)) =>
      p.2.foldr (fun t₂ acc' =>
        insertTerm (p.1.1 * t₂.1, (p.1.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc :=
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
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) : Primrec (normalize (α := α)) :=
  primrec_ofTerms.comp (primrec_toTerms hlt)

end Normalize

section NormalizeSum

variable [LinearOrder α] [LinearOrder β]

/-- Canonical normalization on a sum variable type `α ⊕ β`, using the lexicographic sum order so
that the free (`Sum.inl`) and witness (`Sum.inr`) variable blocks remain separated and ordered. -/
def normalizeSum (e : PolyExpr (α ⊕ β)) : PolyExpr (α ⊕ β) :=
  (e.map toLex).normalize.map ofLex

/-- `normalizeSum` is `normalize` transported across the lexicographic sum order. -/
theorem normalizeSum_eq (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum = (e.map toLex).normalize.map ofLex :=
  (rfl)

/-- `normalizeSum` preserves the decoded multivariate integer polynomial. -/
@[simp]
theorem toMvPolynomial_normalizeSum (e : PolyExpr (α ⊕ β)) :
    e.normalizeSum.toMvPolynomial = e.toMvPolynomial := by
  simp only [normalizeSum, toMvPolynomial_map, toMvPolynomial_normalize,
    MvPolynomial.rename_rename, Function.comp_def, ofLex_toLex]
  exact MvPolynomial.rename_id_apply _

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

/-- Every `normalizeSum`-normalized expression is `ofTerms l` for a term list whose monomials
are strictly increasing in the lexicographic sum order, have nonzero coefficients, and list all
free (`Sum.inl`) variables in order before all witness (`Sum.inr`) variables. -/
theorem exists_normalizeSum_eq_ofTerms (e : PolyExpr (α ⊕ β)) :
    ∃ l : List (ℤ × List (α ⊕ β)),
      l.Pairwise (fun t₁ t₂ => List.Lex (Sum.Lex (· < ·) (· < ·)) t₁.2 t₂.2) ∧
        (∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (Sum.Lex (· ≤ ·) (· ≤ ·))) ∧
        e.normalizeSum = ofTerms l := by
  obtain ⟨l, ⟨hpair, hmem⟩, he⟩ := exists_isCanonical_normalize (e.map toLex)
  refine ⟨l.map (Prod.map id (List.map ofLex)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hpair.imp fun {t₁ t₂} h =>
      (@List.lt_iff_lex_lt (α ⊕ β) ⟨Sum.Lex (· < ·) (· < ·)⟩ _ _).1 <|
        (@List.map_lt_map_iff_of_injective _ _ _ ⟨Sum.Lex (· < ·) (· < ·)⟩
          ofLex (fun _ _ => Sum.Lex.lt_def.symm) ofLex.injective).2 h
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h0, hsort⟩ := hmem u hu
    exact ⟨h0, List.pairwise_map.2 (hsort.imp fun h => Sum.Lex.le_def.1 h)⟩
  · rw [normalizeSum_eq, he, ofTerms_map]

/-- `normalizeSum` leaves `ofTerms l` unchanged whenever `l` is canonical for the lexicographic
sum order (with `Sum.inl` variables ordered before `Sum.inr` variables). -/
theorem normalizeSum_ofTerms {l : List (ℤ × List (α ⊕ β))}
    (hpair : l.Pairwise (fun t₁ t₂ => List.Lex (Sum.Lex (· < ·) (· < ·)) t₁.2 t₂.2))
    (hmem : ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (Sum.Lex (· ≤ ·) (· ≤ ·))) :
    (ofTerms l).normalizeSum = ofTerms l := by
  let l' : List (ℤ × List (α ⊕ₗ β)) := l.map (Prod.map id (List.map toLex))
  have hcan : IsCanonical l' := by
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_map]
      exact hpair.imp fun {t₁ t₂} h =>
        (@List.map_lt_map_iff_of_injective _ _ ⟨Sum.Lex (· < ·) (· < ·)⟩ _
            toLex (fun _ _ => Sum.Lex.toLex_lt_toLex) toLex.injective).2 <|
          (@List.lt_iff_lex_lt (α ⊕ β) ⟨Sum.Lex (· < ·) (· < ·)⟩ _ _).2 h
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨h0, hsort⟩ := hmem u hu
      exact ⟨h0, List.pairwise_map.2 (hsort.imp fun h => Sum.Lex.toLex_le_toLex.2 h)⟩
  have hmap : (ofTerms l).map toLex = ofTerms l' := ofTerms_map toLex l
  rw [normalizeSum_eq, hmap, normalize_ofTerms hcan, ofTerms_map]
  simp [l', List.map_map, Function.comp_def, Prod.map]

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
  let : Primcodable (α ⊕ₗ β) := Primcodable.ofEquiv (α ⊕ β) ofLex
  have hofLex : Primrec (ofLex : α ⊕ₗ β → α ⊕ β) := Primrec.of_equiv (e := ofLex)
  have htoLex : Primrec (toLex : α ⊕ β → α ⊕ₗ β) := by
    simpa only [ofLex_symm_eq] using Primrec.of_equiv_symm (e := ofLex (α := α ⊕ β))
  have hsumLt : PrimrecRel ((· < ·) : α ⊕ₗ β → α ⊕ₗ β → Prop) :=
    ((hα.sum_lex hβ).comp (hofLex.comp Primrec.fst) (hofLex.comp Primrec.snd)).primrecRel.of_eq
      fun _ _ => Sum.Lex.lt_def.symm
  exact hofLex.polyExpr_map.comp ((Primrec.polyExpr_normalize hsumLt).comp htoLex.polyExpr_map)

end NormalizeSum

end PolyExpr

end TauCeti
