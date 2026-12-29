/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Pre
public import TauCeti.Computability.Primrec.List
public import TauCeti.ModelTheory.Encoding.Term
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.Int

/-!
# Primitive-recursive coding and normalization for `FreeAlgebra.Pre`

By identifying `FreeAlgebra.Pre R α` with the terms of a small first-order language
`FreeAlgebra.Pre.lang R` having `R` as 0-ary constants and two binary symbols for addition and
multiplication, `FreeAlgebra.Pre R α` inherits Mathlib's term encoding (`Encodable`) whenever `R`
and `α` are `Encodable`, and TauCeti's primitive-recursive term encoding (`Primcodable`) and
structural recursion (`Primrec₂.freeAlgebraPre_rec`) whenever `R` and `α` are `Primcodable`.

From these we obtain primitive-recursiveness of:

* the constructors and builders (`FreeAlgebra.Pre.primrec_ofScalar`, `primrec_of`, `primrec₂_add`,
  `primrec₂_mul`, `primrec_neg`, `primrec₂_sub`, `primrec_ofMono`, `primrec_ofTerms`);
* variable renaming (`Primrec.freeAlgebraPre_map`);
* structural evaluation (`Primrec₂.freeAlgebra_liftFun`) and its integer specializations
  (`Primrec₂.freeAlgebra_liftFun_int`, `FreeAlgebra.primrec₂_liftFun_int_fin`,
  `FreeAlgebra.primrec₂_liftFun_int_fin_nat`, `FreeAlgebra.primrec₂_liftFun_int_sum_fin_list`);
* commutative term-list arithmetic and canonical normalization
  (`Primrec₂.freeAlgebraPre_commInsertTerm`, `Primrec₂.freeAlgebraPre_addTerms`,
  `Primrec₂.freeAlgebraPre_mulTerms`, `Primrec.freeAlgebraPre_commTerms`,
  `Primrec.freeAlgebraPre_commNormalize`, `Primrec.freeAlgebraPre_commNormalizeSum`).
-/

public section

open FirstOrder FirstOrder.Language

namespace FreeAlgebra.Pre

universe u v

/-- The first-order signature of free-algebra pre-terms over `R`: scalars `R` in arity `0`,
addition (`false`) and multiplication (`true`) in arity `2`, and no other symbols. -/
@[expose]
def lang (R : Type u) : FirstOrder.Language.{u, 0} where
  Functions
    | 0 => R
    | 2 => ULift.{u} Bool
    | _ => PEmpty
  Relations _ := PEmpty

/-- Equivalence identifying the function symbols of `FreeAlgebra.Pre.lang R` with `R ⊕ Bool`. -/
def sigmaFunctionsEquiv (R : Type u) : (Σ n, (lang R).Functions n) ≃ R ⊕ Bool where
  toFun
    | ⟨0, c⟩ => Sum.inl c
    | ⟨2, b⟩ => Sum.inr b.down
    | ⟨1, e⟩ => PEmpty.elim e
    | ⟨_ + 3, e⟩ => PEmpty.elim e
  invFun
    | Sum.inl c => ⟨0, c⟩
    | Sum.inr b => ⟨2, ULift.up b⟩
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

@[simp] theorem sigmaFunctionsEquiv_zero {R : Type u} (c : R) :
    sigmaFunctionsEquiv R ⟨0, c⟩ = Sum.inl c := (rfl)

@[simp] theorem sigmaFunctionsEquiv_two {R : Type u} (b : Bool) :
    sigmaFunctionsEquiv R ⟨2, ULift.up b⟩ = Sum.inr b := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_inl {R : Type u} (c : R) :
    (sigmaFunctionsEquiv R).symm (Sum.inl c) = ⟨0, c⟩ := (rfl)

@[simp] theorem sigmaFunctionsEquiv_symm_inr {R : Type u} (b : Bool) :
    (sigmaFunctionsEquiv R).symm (Sum.inr b) = ⟨2, ULift.up b⟩ := (rfl)

/-- The function symbols of `FreeAlgebra.Pre.lang R` inherit an encoding from `R`. -/
instance instEncodableSigmaFunctions {R : Type u} [Encodable R] :
    Encodable (Σ n, (lang R).Functions n) :=
  Encodable.ofEquiv (R ⊕ Bool) (sigmaFunctionsEquiv R)

/-- The function symbols of `FreeAlgebra.Pre.lang R` are primitively coded via
`sigmaFunctionsEquiv`. -/
instance instPrimcodableSigmaFunctions {R : Type u} [Primcodable R] :
    Primcodable (Σ n, (lang R).Functions n) :=
  Primcodable.ofEquiv (R ⊕ Bool) (sigmaFunctionsEquiv R)

/-- The primitive encoding of function symbols agrees with `instEncodableSigmaFunctions`. -/
theorem toEncodable_instPrimcodableSigmaFunctions {R : Type u} [Primcodable R] :
    (Primcodable.toEncodable : Encodable (Σ n, (lang R).Functions n)) =
      instEncodableSigmaFunctions := (rfl)

/-- The arity of a function symbol of `FreeAlgebra.Pre.lang R` is primitive recursive. -/
instance instPrimrecFunctionArity {R : Type u} [Primcodable R] :
    (lang R).PrimrecFunctionArity where
  primrec_fst :=
    ((Primrec₂.sumElim (Primrec.const 0).to₂ (Primrec.const 2).to₂).comp
      (Primrec.const ()) Primrec.of_equiv).of_eq fun s => by
      rcases s with ⟨n, f⟩
      match n with
      | 0 => rfl
      | 2 => rfl
      | 1 => exact PEmpty.elim f
      | _ + 3 => exact PEmpty.elim f

private def toTerm {R : Type u} {α : Type v} : Pre R α → (lang R).Term α
  | ofScalar c => Term.func (l := 0) c Fin.elim0
  | of i => Term.var i
  | add p q => Term.func (l := 2) (ULift.up false) ![toTerm p, toTerm q]
  | mul p q => Term.func (l := 2) (ULift.up true) ![toTerm p, toTerm q]

private def ofTerm {R : Type u} {α : Type v} : (lang R).Term α → Pre R α
  | Term.var i => of i
  | Term.func (l := 0) c _ => ofScalar c
  | Term.func (l := 2) ⟨false⟩ ts => add (ofTerm (ts 0)) (ofTerm (ts 1))
  | Term.func (l := 2) ⟨true⟩ ts => mul (ofTerm (ts 0)) (ofTerm (ts 1))
  | Term.func (l := 1) e _ => PEmpty.elim e
  | Term.func (l := _ + 3) e _ => PEmpty.elim e

private theorem ofTerm_toTerm {R : Type u} {α : Type v} (e : Pre R α) :
    ofTerm (toTerm e) = e := by
  induction e <;> simp [toTerm, ofTerm, *]

private theorem toTerm_ofTerm {R : Type u} {α : Type v} (t : (lang R).Term α) :
    toTerm (ofTerm t) = t := by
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
      rcases f with ⟨f⟩
      cases f <;>
      · simp only [ofTerm, toTerm]
        congr 1
        ext i
        fin_cases i <;> simp [ih]
    | 1 => exact PEmpty.elim f
    | _ + 3 => exact PEmpty.elim f

/-- Equivalence between `FreeAlgebra.Pre R α` and first-order terms over
`FreeAlgebra.Pre.lang R`. -/
def equivTerm (R : Type u) (α : Type v) : Pre R α ≃ (lang R).Term α where
  toFun := toTerm
  invFun := ofTerm
  left_inv := ofTerm_toTerm
  right_inv := toTerm_ofTerm

@[simp] theorem equivTerm_ofScalar {R : Type u} {α : Type v} (c : R) :
    equivTerm R α (ofScalar c) = Term.func (l := 0) c Fin.elim0 := (rfl)

@[simp] theorem equivTerm_of {R : Type u} {α : Type v} (i : α) :
    equivTerm R α (of i) = Term.var i := (rfl)

@[simp] theorem equivTerm_add {R : Type u} {α : Type v} (p q : Pre R α) :
    equivTerm R α (add p q) =
      Term.func (l := 2) (ULift.up false) ![equivTerm R α p, equivTerm R α q] := (rfl)

@[simp] theorem equivTerm_mul {R : Type u} {α : Type v} (p q : Pre R α) :
    equivTerm R α (mul p q) =
      Term.func (l := 2) (ULift.up true) ![equivTerm R α p, equivTerm R α q] := (rfl)

@[simp] theorem equivTerm_symm_var {R : Type u} {α : Type v} (i : α) :
    (equivTerm R α).symm (Term.var i) = of i := (rfl)

@[simp] theorem equivTerm_symm_ofScalar {R : Type u} {α : Type v} (c : R)
    (ts : Fin 0 → (lang R).Term α) :
    (equivTerm R α).symm (Term.func (l := 0) c ts) = ofScalar c := (rfl)

@[simp] theorem equivTerm_symm_add {R : Type u} {α : Type v} (ts : Fin 2 → (lang R).Term α) :
    (equivTerm R α).symm (Term.func (l := 2) (ULift.up false) ts) =
      add ((equivTerm R α).symm (ts 0)) ((equivTerm R α).symm (ts 1)) := (rfl)

@[simp] theorem equivTerm_symm_mul {R : Type u} {α : Type v} (ts : Fin 2 → (lang R).Term α) :
    (equivTerm R α).symm (Term.func (l := 2) (ULift.up true) ts) =
      mul ((equivTerm R α).symm (ts 0)) ((equivTerm R α).symm (ts 1)) := (rfl)

/-- `equivTerm` intertwines variable renaming `FreeAlgebra.Pre.map` with
`FirstOrder.Language.Term.relabel`. -/
@[simp]
theorem equivTerm_map {R : Type u} {α β : Type v} (f : α → β) (e : Pre R α) :
    equivTerm R β (e.map f) = (equivTerm R α e).relabel f := by
  induction e with
  | ofScalar c =>
    simp only [map_ofScalar, equivTerm_ofScalar, Term.relabel]
    congr 1
    ext i
    exact i.elim0
  | of i => simp [Term.relabel]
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

/-- `FreeAlgebra.Pre R α` inherits an encoding from `R` and `α`, via its equivalence with terms
of `FreeAlgebra.Pre.lang R`. -/
instance instEncodable {R : Type u} {α : Type v} [Encodable R] [Encodable α] :
    Encodable (Pre R α) :=
  Encodable.ofEquiv ((lang R).Term α) (equivTerm R α)

/-- `FreeAlgebra.Pre R α` inherits a primitive-recursive encoding from `R` and `α`, via its
equivalence with terms of `FreeAlgebra.Pre.lang R`. -/
instance instPrimcodable {R : Type u} {α : Type v} [Primcodable R] [Primcodable α] :
    Primcodable (Pre R α) :=
  Primcodable.ofEquiv ((lang R).Term α) (equivTerm R α)

/-- The primitive encoding of `FreeAlgebra.Pre R α` agrees with `instEncodable`. -/
theorem toEncodable_instPrimcodable {R : Type u} {α : Type v} [Primcodable R] [Primcodable α] :
    (Primcodable.toEncodable : Encodable (Pre R α)) = instEncodable := (rfl)

section Constructors

variable {R : Type u} {α : Type v} [Primcodable R] [Primcodable α]

/-- `FreeAlgebra.Pre.ofScalar` is primitive recursive. -/
theorem primrec_ofScalar : Primrec (ofScalar (R := R) (X := α)) :=
  (Primrec.of_equiv_iff (equivTerm R α)).1 <|
    Term.primrec_listEncode_iff.1 <|
      (Primrec.list_cons.comp
        (Primrec.sumInr.comp (Primrec.of_equiv_symm.comp Primrec.sumInl))
        (Primrec.const [])).of_eq fun c => by
          simp [Term.listEncode]

/-- `FreeAlgebra.Pre.of` is primitive recursive. -/
theorem primrec_of : Primrec (of (R := R) (X := α)) :=
  (Primrec.of_equiv_iff (equivTerm R α)).1 <|
    Term.primrec_var.of_eq fun i => (equivTerm_of i).symm

private theorem primrec₂_binop (b : Bool) :
    Primrec₂ fun p q : Pre R α =>
      (equivTerm R α).symm
        (Term.func (l := 2) (ULift.up b) ![equivTerm R α p, equivTerm R α q]) := by
  have hts : Primrec fun x : Pre R α × Pre R α => ![equivTerm R α x.1, equivTerm R α x.2] :=
    (Primrec.fin_cons.comp ((Primrec.of_equiv (e := equivTerm R α)).comp Primrec.fst)
      (Primrec.fin_cons.comp ((Primrec.of_equiv (e := equivTerm R α)).comp Primrec.snd)
        (Primrec.const Fin.elim0))).of_eq fun x => by
          ext i
          fin_cases i <;> rfl
  exact ((Primrec.of_equiv_symm (e := equivTerm R α)).comp
    ((Term.primrec_func (L := lang R) (n := 2) (ULift.up b)).comp hts)).to₂

/-- `FreeAlgebra.Pre.add` is primitive recursive. -/
theorem primrec₂_add : Primrec₂ (add (R := R) (X := α)) :=
  (primrec₂_binop false).of_eq fun p q => by simp

/-- `FreeAlgebra.Pre.mul` is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ (mul (R := R) (X := α)) :=
  (primrec₂_binop true).of_eq fun p q => by simp

/-- `FreeAlgebra.Pre.neg` is primitive recursive. -/
theorem primrec_neg [One R] [Neg R] : Primrec (neg (R := R) (α := α)) :=
  (primrec₂_mul.comp (Primrec.const (ofScalar (-1))) .id).of_eq fun e => (neg_def e).symm

/-- `FreeAlgebra.Pre.sub` is primitive recursive. -/
theorem primrec₂_sub [One R] [Neg R] : Primrec₂ (sub (R := R) (α := α)) :=
  (primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)).to₂.of_eq
    fun p q => (sub_def p q).symm

/-- Building a monomial pre-term from a variable list is primitive recursive. -/
theorem primrec_ofMono [One R] : Primrec (ofMono (R := R) (α := α)) :=
  (Primrec.list_foldr .id (Primrec.const (ofScalar 1))
    (primrec₂_mul.comp (primrec_of.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun m => by
    dsimp only [id_eq]; induction m <;> simp [*]

/-- Building a pre-term from a list of `(coefficient, monomial)` terms is primitive recursive. -/
theorem primrec_ofTerms [Zero R] [One R] : Primrec (ofTerms (R := R) (α := α)) :=
  (Primrec.list_foldr .id (Primrec.const (ofScalar 0))
    (primrec₂_add.comp
      (primrec₂_mul.comp (primrec_ofScalar.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec_ofMono.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => by
    dsimp only [id_eq]; induction l <;> simp [*]

end Constructors

private theorem primrec₂_termRecStep {R : Type u} {β σ : Type*}
    [Primcodable R] [Primcodable β] [Primcodable σ]
    {fconst : β → R → σ} {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (ha : Primrec₂ fadd) (hm : Primrec₂ fmul) :
    Primrec₂ fun (b : β) (p : (Σ i, (lang R).Functions i) × List (Option σ)) =>
      Sum.elim
        (fun c => some (fconst b c))
        (fun op => (p.2[0]?.bind id).bind fun x => (p.2[1]?.bind id).map fun y =>
          if op then fmul b (x, y) else fadd b (x, y))
        (sigmaFunctionsEquiv R p.1) := by
  have hget (k : ℕ) :
      Primrec fun q : β × ((Σ i, (lang R).Functions i) × List (Option σ)) =>
        q.2.2[k]?.bind id :=
    Primrec.list_getElem?_bind_id.comp (Primrec.snd.comp Primrec.snd) (Primrec.const k)
  have hbin (op : β → σ × σ → σ) (hop : Primrec₂ op) :
      Primrec₂ fun (b : β) (p : (Σ i, (lang R).Functions i) × List (Option σ)) =>
        (p.2[0]?.bind id).bind fun x => (p.2[1]?.bind id).map fun y => op b (x, y) :=
    (Primrec.option_bind (hget 0)
      (Primrec.option_map ((hget 1).comp Primrec.fst)
        (hop.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂).to₂
  have hbool : Primrec₂ fun (q : β × ((Σ i, (lang R).Functions i) × List (Option σ)))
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

end FreeAlgebra.Pre

open FreeAlgebra.Pre

/-- Structural recursion on `FreeAlgebra.Pre R α`, with a parameter `b : β`, is primitive
recursive whenever `f` satisfies primitive-recursive equations on all four constructors. -/
theorem Primrec₂.freeAlgebraPre_rec {R : Type u} {α : Type v} {β σ : Type*}
    [Primcodable R] [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : β → FreeAlgebra.Pre R α → σ}
    {fconst : β → R → σ} {fvar : β → α → σ}
    {fadd : β → σ × σ → σ} {fmul : β → σ × σ → σ}
    (hc : Primrec₂ fconst) (hv : Primrec₂ fvar)
    (ha : Primrec₂ fadd) (hm : Primrec₂ fmul)
    (hconst : ∀ b c, f b (.ofScalar c) = fconst b c)
    (hvar : ∀ b i, f b (.of i) = fvar b i)
    (hadd : ∀ b p q, f b (.add p q) = fadd b (f b p, f b q))
    (hmul : ∀ b p q, f b (.mul p q) = fmul b (f b p, f b q)) :
    Primrec₂ f := by
  have hterm : Primrec₂ fun (b : β) (t : (lang R).Term α) =>
      some (f b ((equivTerm R α).symm t)) :=
    Term.primrec₂_of_rec (L := lang R)
      (g := fun b a => some (fvar b a))
      (Primrec.option_some.comp hv).to₂
      (primrec₂_termRecStep hc ha hm)
      (fun b a => by simp [hvar])
      (fun b {l} F ts => by
        match l with
        | 0 =>
          exact (congrArg (fun e => some (f b e)) (equivTerm_symm_ofScalar F ts)).trans
            ((congrArg some (hconst b F)).trans
              (congrArg (Sum.elim (fun c => some (fconst b c)) (fun _ => none))
                (sigmaFunctionsEquiv_zero F)).symm)
        | 2 =>
          rcases F with ⟨F⟩
          cases F <;> simp [hadd, hmul]
        | 1 => exact PEmpty.elim F
        | _ + 3 => exact PEmpty.elim F)
  exact Primrec₂.option_some_iff.1 <|
    (hterm.comp Primrec.fst ((Primrec.of_equiv (e := equivTerm R α)).comp Primrec.snd)).to₂.of_eq
      fun b e => by rw [(equivTerm R α).symm_apply_apply]

/-- Mapping variables along a primitive-recursive function is primitive recursive on
`FreeAlgebra.Pre`. -/
theorem Primrec.freeAlgebraPre_map {R : Type u} {α β : Type v}
    [Primcodable R] [Primcodable α] [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (FreeAlgebra.Pre.map (R := R) f) :=
  (Primrec.of_equiv_iff (equivTerm R β)).1 <|
    ((Term.primrec_relabel (L := lang R) hf).comp
      (Primrec.of_equiv (e := equivTerm R α))).of_eq fun e => (equivTerm_map f e).symm

/-- Evaluation via `FreeAlgebra.liftFun` is primitive recursive in the parameter and the pre-term
when variable evaluation, scalar embedding, addition, and multiplication are primitive recursive. -/
theorem Primrec₂.freeAlgebra_liftFun {R : Type u} {α : Type v} {β A : Type*}
    [CommSemiring R] [Primcodable R] [Primcodable α] [Primcodable β]
    [Semiring A] [Algebra R A] [Primcodable A]
    {v : β → α → A} (hv : Primrec₂ v)
    (halg : Primrec (algebraMap R A))
    (hadd : Primrec₂ ((· + ·) : A → A → A))
    (hmul : Primrec₂ ((· * ·) : A → A → A)) :
    Primrec₂ fun (b : β) (e : FreeAlgebra.Pre R α) => FreeAlgebra.liftFun R α (v b) e :=
  Primrec₂.freeAlgebraPre_rec (R := R) (α := α) (β := β) (σ := A)
    (halg.comp Primrec.snd).to₂
    hv
    (hadd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (hmul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Integer evaluation of `FreeAlgebra.Pre ℤ α` is primitive recursive whenever variable
evaluation is. -/
theorem Primrec₂.freeAlgebra_liftFun_int {α β : Type*} [Primcodable α] [Primcodable β]
    {v : β → α → ℤ} (hv : Primrec₂ v) :
    Primrec₂ fun (b : β) (e : FreeAlgebra.Pre ℤ α) => FreeAlgebra.liftFun ℤ α (v b) e :=
  hv.freeAlgebra_liftFun Primrec.id Primrec.int_add Primrec.int_mul

namespace FreeAlgebra

/-- Evaluating a `FreeAlgebra.Pre ℤ (Fin n)` at an integer tuple is primitive recursive. -/
theorem primrec₂_liftFun_int_fin (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℤ) (e : Pre ℤ (Fin n)) => liftFun ℤ (Fin n) x e :=
  Primrec.fin_app.freeAlgebra_liftFun_int

/-- Evaluating a `FreeAlgebra.Pre ℤ (Fin n)` at a natural tuple (cast to `ℤ`) is primitive
recursive. -/
theorem primrec₂_liftFun_int_fin_nat (n : ℕ) :
    Primrec₂ fun (x : Fin n → ℕ) (e : Pre ℤ (Fin n)) =>
      liftFun ℤ (Fin n) ((Nat.cast : ℕ → ℤ) ∘ x) e :=
  Primrec₂.freeAlgebra_liftFun_int (v := fun (x : Fin n → ℕ) i => (x i : ℤ))
    (Primrec.int_natCast.comp Primrec.fin_app)

/-- Evaluating a `FreeAlgebra.Pre ℤ (Fin n ⊕ ℕ)` at a tuple of `n` free integer variables and a
list of integer witnesses (defaulting to `0` past the end of the list) is primitive recursive. -/
theorem primrec₂_liftFun_int_sum_fin_list (n : ℕ) :
    Primrec₂ fun (p : (Fin n → ℤ) × List ℤ) (e : Pre ℤ (Fin n ⊕ ℕ)) =>
      liftFun ℤ (Fin n ⊕ ℕ) (Sum.elim p.1 fun j => p.2.getD j 0) e :=
  (Primrec₂.sumElim
    (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD 0).comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).freeAlgebra_liftFun_int

end FreeAlgebra

/-- `FreeAlgebra.Pre.commInsertTerm` is primitive recursive when addition on `R` and `<` on `α`
are primitive recursive. -/
theorem Primrec₂.freeAlgebraPre_commInsertTerm {R : Type u} {α : Type v}
    [AddCommMonoid R] [DecidableEq R] [Primcodable R] [LinearOrder α] [Primcodable α]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    Primrec₂ (FreeAlgebra.Pre.commInsertTerm (R := R) (α := α)) := by
  have hmlt : PrimrecRel ((· < ·) : List α → List α → Prop) :=
    hlt.list_lex.of_eq fun a b => (List.lt_iff_lex_lt a b).symm
  have ht : Primrec fun p : ((R × List α) × List (R × List α)) ×
      (R × List α) × List (R × List α) × List (R × List α) => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hs : Primrec fun p : ((R × List α) × List (R × List α)) ×
      (R × List α) × List (R × List α) × List (R × List α) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hl : Primrec fun p : ((R × List α) × List (R × List α)) ×
      (R × List α) × List (R × List α) × List (R × List α) => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hih : Primrec fun p : ((R × List α) × List (R × List α)) ×
      (R × List α) × List (R × List α) × List (R × List α) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsum := hadd.comp (Primrec.fst.comp ht) (Primrec.fst.comp hs)
  have hstep :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp ht) (Primrec.const 0))
      (Primrec.list_cons.comp hs hl)
      (Primrec.ite (hmlt.comp (Primrec.snd.comp ht) (Primrec.snd.comp hs))
        (Primrec.list_cons.comp ht (Primrec.list_cons.comp hs hl))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp ht) (Primrec.snd.comp hs))
          (Primrec.ite (Primrec.eq.comp hsum (Primrec.const 0)) hl
            (Primrec.list_cons.comp (Primrec.pair hsum (Primrec.snd.comp hs)) hl))
          (Primrec.list_cons.comp hs hih)))
  have hnil : Primrec fun t : R × List α => if t.1 = 0 then [] else [t] :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp .id (Primrec.const []))
  refine (Primrec.list_rec Primrec.snd (hnil.comp Primrec.fst) hstep.to₂).to₂.of_eq ?_
  intro t l
  induction l with
  | nil => simp [commInsertTerm_nil]
  | cons s l ih => simp [commInsertTerm_cons, ih]

/-- `FreeAlgebra.Pre.addTerms` is primitive recursive when addition on `R` and `<` on `α` are
primitive recursive. -/
theorem Primrec₂.freeAlgebraPre_addTerms {R : Type u} {α : Type v}
    [AddCommMonoid R] [DecidableEq R] [Primcodable R] [LinearOrder α] [Primcodable α]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    Primrec₂ (FreeAlgebra.Pre.addTerms (R := R) (α := α)) :=
  (Primrec.list_foldr Primrec.fst Primrec.snd
    ((Primrec₂.freeAlgebraPre_commInsertTerm hadd hlt).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq
    fun l₁ l₂ => (FreeAlgebra.Pre.addTerms_def l₁ l₂).symm

/-- `FreeAlgebra.Pre.mulTerms` is primitive recursive when addition and multiplication on `R` and
`<` on `α` are primitive recursive. -/
theorem Primrec₂.freeAlgebraPre_mulTerms {R : Type u} {α : Type v}
    [AddCommMonoid R] [Mul R] [DecidableEq R] [Primcodable R] [LinearOrder α] [Primcodable α]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R))
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    Primrec₂ (FreeAlgebra.Pre.mulTerms (R := R) (α := α)) := by
  have hinsT := Primrec₂.freeAlgebraPre_commInsertTerm hadd hlt
  have hle : PrimrecRel ((· ≤ ·) : α → α → Prop) :=
    (PrimrecPred.of_eq (hlt.or Primrec.eq) fun p => le_iff_lt_or_eq.symm).primrecRel
  have hmerge : Primrec₂ fun m₁ m₂ : List α => (m₁ ++ m₂).insertionSort (· ≤ ·) :=
    ((Primrec.list_insertionSort (· ≤ ·) hle).comp Primrec.list_append).to₂
  have hinner : Primrec₂ fun (p : (R × List α) × List (R × List α)) (acc : List (R × List α)) =>
      p.2.foldr (fun t₂ acc' =>
        commInsertTerm (p.1.1 * t₂.1, (p.1.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc :=
    (Primrec.list_foldr (Primrec.snd.comp Primrec.fst) Primrec.snd
      (hinsT.comp
        (Primrec.pair
          (hmul.comp
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (hmerge.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact (Primrec.list_foldr Primrec.fst (Primrec.const [])
    (hinner.comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq
    fun l₁ l₂ => (FreeAlgebra.Pre.mulTerms_def l₁ l₂).symm

/-- `FreeAlgebra.Pre.commTerms` is primitive recursive when addition and multiplication on `R` and
`<` on `α` are primitive recursive. -/
theorem Primrec.freeAlgebraPre_commTerms {R : Type u} {α : Type v}
    [CommSemiring R] [DecidableEq R] [Primcodable R] [LinearOrder α] [Primcodable α]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R))
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    Primrec (FreeAlgebra.Pre.commTerms (R := R) (α := α)) := by
  have hvar : Primrec₂ fun (_ : Unit) (i : α) =>
      if (1 : R) = 0 then ([] : List (R × List α)) else [(1, [i])] :=
    (Primrec.ite (Primrec.eq.comp (Primrec.const (1 : R)) (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
        (Primrec.const []))).to₂
  exact (Primrec₂.freeAlgebraPre_rec (R := R) (α := α) (β := Unit) (σ := List (R × List α))
    (f := fun _ => commTerms)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const []))
        (Primrec.const []))).to₂
    hvar
    ((Primrec₂.freeAlgebraPre_addTerms hadd hlt).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    ((Primrec₂.freeAlgebraPre_mulTerms hadd hmul hlt).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ _ => commTerms_ofScalar _) (fun _ _ => commTerms_of _)
    (fun _ _ _ => commTerms_add _ _) (fun _ _ _ => commTerms_mul _ _)).comp
    (Primrec.const ()) .id

/-- Commutative canonical normalization on `FreeAlgebra.Pre R α` is primitive recursive when
addition and multiplication on `R` and `<` on `α` are primitive recursive. -/
theorem Primrec.freeAlgebraPre_commNormalize {R : Type u} {α : Type v}
    [CommSemiring R] [DecidableEq R] [Primcodable R] [LinearOrder α] [Primcodable α]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R))
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    Primrec (FreeAlgebra.Pre.commNormalize (R := R) (α := α)) :=
  (primrec_ofTerms.comp (Primrec.freeAlgebraPre_commTerms hadd hmul hlt)).of_eq
    fun e => (commNormalize_eq e).symm

/-- `FreeAlgebra.Pre.commNormalizeSum` is primitive recursive when addition and multiplication on
`R` and the orders on `α` and `β` are primitive recursive. -/
theorem Primrec.freeAlgebraPre_commNormalizeSum {R : Type u} {α β : Type v}
    [CommSemiring R] [DecidableEq R] [Primcodable R]
    [LinearOrder α] [LinearOrder β] [Primcodable α] [Primcodable β]
    (hadd : Primrec₂ ((· + ·) : R → R → R))
    (hmul : Primrec₂ ((· * ·) : R → R → R))
    (hα : PrimrecRel ((· < ·) : α → α → Prop))
    (hβ : PrimrecRel ((· < ·) : β → β → Prop)) :
    Primrec (FreeAlgebra.Pre.commNormalizeSum (R := R) (α := α) (β := β)) := by
  let : Primcodable (α ⊕ₗ β) := Primcodable.ofEquiv (α ⊕ β) ofLex
  have hofLex : Primrec (ofLex : α ⊕ₗ β → α ⊕ β) := Primrec.of_equiv (e := ofLex)
  have htoLex : Primrec (toLex : α ⊕ β → α ⊕ₗ β) := by
    simpa only [ofLex_symm_eq] using Primrec.of_equiv_symm (e := ofLex (α := α ⊕ β))
  have hsumLt : PrimrecRel ((· < ·) : α ⊕ₗ β → α ⊕ₗ β → Prop) :=
    ((hα.sum_lex hβ).comp (hofLex.comp Primrec.fst) (hofLex.comp Primrec.snd)).primrecRel.of_eq
      fun _ _ => Sum.Lex.lt_def.symm
  exact (hofLex.freeAlgebraPre_map.comp
    ((Primrec.freeAlgebraPre_commNormalize hadd hmul hsumLt).comp htoLex.freeAlgebraPre_map)).of_eq
    fun e => (commNormalizeSum_eq e).symm
