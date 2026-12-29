/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dioph.PolyCode.Basic
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.List

/-!
# Recursive normalization of polynomial codes

This file defines a primitive-recursive normalizer `TauCeti.PolyCode.normalize` on
`TauCeti.PolyCode α` that expands a syntax tree into a list of `(coefficient, monomial)` terms,
combines equal monomials, drops zero terms, and orders variables and monomials using supplied
comparators. The block-preserving specialization `TauCeti.PolyCode.normalizeBlock` on `β ⊕ γ`
keeps free variables (`.inl`) before witness variables (`.inr`) and orders each block by `<`.

Normalization preserves the decoded `MvPolynomial`, executable evaluation on `ℤ` and `ℕ`, the
decoded `Poly`, and variable membership (`PolyCode.mem_toNormal_vars`). Because the semantic
correctness proofs do not require order axioms on the comparators, they apply uniformly to any
primitive-recursive comparators.

## Main definitions

* `TauCeti.PolyCode.insertVar`, `TauCeti.PolyCode.mergeVars`: ordered variable insertion/merging.
* `TauCeti.PolyCode.addTerm`, `TauCeti.PolyCode.addNormal`, `TauCeti.PolyCode.mulNormal`,
  `TauCeti.PolyCode.toNormal`: term-list arithmetic and expansion.
* `TauCeti.PolyCode.ofMonomial`, `TauCeti.PolyCode.ofNormal`, `TauCeti.PolyCode.normalize`:
  rebuilding a syntax tree from a normalized term list.
* `TauCeti.PolyCode.sumLt`, `TauCeti.PolyCode.listLexLt`, `TauCeti.PolyCode.normalizeBlock`:
  block-preserving variable/monomial comparators and specialization.

## Main results

* `TauCeti.PolyCode.toMvPolynomial_normalize`, `TauCeti.PolyCode.eval_normalize`,
  `TauCeti.PolyCode.evalNat_normalize`, `TauCeti.PolyCode.toPoly_normalize`,
  `TauCeti.PolyCode.toPoly_normalize_of_eq`.
* `TauCeti.PolyCode.toMvPolynomial_normalizeBlock`, `TauCeti.PolyCode.eval_normalizeBlock`,
  `TauCeti.PolyCode.evalNat_normalizeBlock`, `TauCeti.PolyCode.toPoly_normalizeBlock`.
* `TauCeti.PolyCode.mem_toNormal_vars`: normalization introduces no new variables.
* `TauCeti.PolyCode.primrec_normalize`, `TauCeti.PolyCode.primrec_normalizeBlock`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8,
  pp. 260–264.
-/

public section

namespace TauCeti.PolyCode

section Normalize

variable {α β γ : Type*}

/-- Insert a variable into a list at the first position where `vlt a b` holds. -/
def insertVar (vlt : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if vlt a b then a :: b :: bs else b :: insertVar vlt a bs

/-- Merge two variable lists while preserving the ordering induced by `vlt`. -/
def mergeVars (vlt : α → α → Bool) (l₁ l₂ : List α) : List α :=
  l₁.foldr (insertVar vlt) l₂

/-- Insert a term `(z, m)` into a normal-form term list, dropping zero coefficients, combining
equal monomials, and placing new monomials at the first position where `mlt m m'` holds. -/
def addTerm [DecidableEq α] (mlt : List α → List α → Bool) (z : ℤ) (m : List α) :
    List (ℤ × List α) → List (ℤ × List α)
  | [] => if z = 0 then [] else [(z, m)]
  | (z', m') :: rest =>
    if m = m' then
      if z + z' = 0 then rest else (z + z', m') :: rest
    else if mlt m m' then (z, m) :: (z', m') :: rest
    else (z', m') :: addTerm mlt z m rest

/-- Add two normal-form term lists. -/
def addNormal [DecidableEq α] (mlt : List α → List α → Bool)
    (p q : List (ℤ × List α)) : List (ℤ × List α) :=
  p.foldr (fun t acc => addTerm mlt t.1 t.2 acc) q

/-- Multiply two normal-form term lists. -/
def mulNormal [DecidableEq α] (vlt : α → α → Bool) (mlt : List α → List α → Bool)
    (p q : List (ℤ × List α)) : List (ℤ × List α) :=
  p.foldr (fun t acc =>
    q.foldr (fun u acc' => addTerm mlt (t.1 * u.1) (mergeVars vlt t.2 u.2) acc') acc) []

/-- Convert a polynomial code into a normalized list of `(coefficient, monomial)` terms. -/
def toNormal [DecidableEq α] (vlt : α → α → Bool) (mlt : List α → List α → Bool) :
    PolyCode α → List (ℤ × List α)
  | .const z => if z = 0 then [] else [(z, [])]
  | .var a => [(1, [a])]
  | .add p q => addNormal mlt (toNormal vlt mlt p) (toNormal vlt mlt q)
  | .mul p q => mulNormal vlt mlt (toNormal vlt mlt p) (toNormal vlt mlt q)

/-- Rebuild a polynomial code from a monomial variable list. -/
def ofMonomial : List α → PolyCode α
  | [] => const 1
  | a :: as => mul (var a) (ofMonomial as)

/-- Rebuild a polynomial code from a list of `(coefficient, monomial)` terms. -/
def ofNormal : List (ℤ × List α) → PolyCode α
  | [] => const 0
  | (z, m) :: rest => add (mul (const z) (ofMonomial m)) (ofNormal rest)

/-- Recursively normalize a polynomial code using variable comparator `vlt` and monomial
comparator `mlt`. -/
def normalize [DecidableEq α] (vlt : α → α → Bool) (mlt : List α → List α → Bool)
    (c : PolyCode α) : PolyCode α :=
  ofNormal (toNormal vlt mlt c)

/-- Block-preserving comparator on `β ⊕ γ`: every left (free) variable precedes every right
(witness) variable, and variables within each block are ordered by `<`. -/
def sumLt [LT β] [DecidableLT β] [LT γ] [DecidableLT γ] : β ⊕ γ → β ⊕ γ → Bool
  | .inl a, .inl b => decide (a < b)
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false
  | .inr a, .inr b => decide (a < b)

/-- Lexicographic comparator on variable lists derived from a variable comparator `vlt`. -/
def listLexLt [DecidableEq α] (vlt : α → α → Bool) (l₁ l₂ : List α) : Bool :=
  match (List.range (min l₁.length l₂.length)).find? (fun i => decide (l₁[i]? ≠ l₂[i]?)) with
  | some i =>
    match l₁[i]?, l₂[i]? with
    | some a, some b => vlt a b
    | _, _ => false
  | none => decide (l₁.length < l₂.length)

/-- Normalize a two-block polynomial code while keeping free variables (`.inl`) before witness
variables (`.inr`) and ordering each block by `<`. -/
def normalizeBlock [DecidableEq β] [DecidableEq γ] [LT β] [DecidableLT β] [LT γ] [DecidableLT γ]
    (c : PolyCode (β ⊕ γ)) : PolyCode (β ⊕ γ) :=
  c.normalize sumLt (listLexLt sumLt)

private theorem toMvPolynomial_ofMonomial_insertVar (vlt : α → α → Bool) (a : α) :
    ∀ l : List α, (ofMonomial (insertVar vlt a l)).toMvPolynomial =
      MvPolynomial.X a * (ofMonomial l).toMvPolynomial
  | [] => by simp [insertVar, ofMonomial]
  | b :: bs => by
    unfold insertVar
    split_ifs
    · simp [ofMonomial]
    · simp only [ofMonomial, toMvPolynomial_mul, toMvPolynomial_var,
        toMvPolynomial_ofMonomial_insertVar vlt a bs]
      rw [mul_left_comm]

private theorem toMvPolynomial_ofMonomial_mergeVars (vlt : α → α → Bool) :
    ∀ l₁ l₂ : List α, (ofMonomial (mergeVars vlt l₁ l₂)).toMvPolynomial =
      (ofMonomial l₁).toMvPolynomial * (ofMonomial l₂).toMvPolynomial
  | [], l₂ => by simp [mergeVars, ofMonomial]
  | a :: as, l₂ => by
    simp only [mergeVars, List.foldr_cons, toMvPolynomial_ofMonomial_insertVar, ofMonomial,
      toMvPolynomial_mul, toMvPolynomial_var]
    rw [show List.foldr (insertVar vlt) l₂ as = mergeVars vlt as l₂ from rfl,
      toMvPolynomial_ofMonomial_mergeVars vlt as l₂, mul_assoc]

private theorem toMvPolynomial_ofNormal_addTerm [DecidableEq α]
    (mlt : List α → List α → Bool) (z : ℤ) (m : List α) :
    ∀ rest : List (ℤ × List α), (ofNormal (addTerm mlt z m rest)).toMvPolynomial =
      MvPolynomial.C z * (ofMonomial m).toMvPolynomial + (ofNormal rest).toMvPolynomial
  | [] => by
    unfold addTerm
    split_ifs with hz <;> simp [hz, ofNormal]
  | (z', m') :: rest => by
    unfold addTerm
    split_ifs with hm hzz hmlt
    · subst hm
      simp only [ofNormal, toMvPolynomial_add, toMvPolynomial_mul, toMvPolynomial_const]
      rw [← add_assoc, ← add_mul, ← MvPolynomial.C_add, hzz, map_zero, zero_mul, zero_add]
    · subst hm
      simp only [ofNormal, toMvPolynomial_add, toMvPolynomial_mul, toMvPolynomial_const]
      rw [← add_assoc, ← add_mul, ← MvPolynomial.C_add]
    · simp [ofNormal]
    · simp only [ofNormal, toMvPolynomial_add, toMvPolynomial_mul, toMvPolynomial_const,
        toMvPolynomial_ofNormal_addTerm mlt z m rest]
      rw [add_left_comm]

private theorem toMvPolynomial_ofNormal_addNormal [DecidableEq α]
    (mlt : List α → List α → Bool) :
    ∀ p q : List (ℤ × List α), (ofNormal (addNormal mlt p q)).toMvPolynomial =
      (ofNormal p).toMvPolynomial + (ofNormal q).toMvPolynomial
  | [], q => by simp [addNormal, ofNormal]
  | (z, m) :: p, q => by
    unfold addNormal
    rw [List.foldr_cons, toMvPolynomial_ofNormal_addTerm]
    rw [show List.foldr (fun t acc => addTerm mlt t.1 t.2 acc) q p = addNormal mlt p q from rfl,
      toMvPolynomial_ofNormal_addNormal mlt p q]
    simp [ofNormal, add_assoc]

private theorem toMvPolynomial_ofNormal_mulNormal_row [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool) (t : ℤ × List α) :
    ∀ (q acc : List (ℤ × List α)),
      (ofNormal (q.foldr (fun u acc' =>
        addTerm mlt (t.1 * u.1) (mergeVars vlt t.2 u.2) acc') acc)).toMvPolynomial =
      (MvPolynomial.C t.1 * (ofMonomial t.2).toMvPolynomial) * (ofNormal q).toMvPolynomial +
        (ofNormal acc).toMvPolynomial
  | [], acc => by simp [ofNormal]
  | (z', m') :: q, acc => by
    rw [List.foldr_cons, toMvPolynomial_ofNormal_addTerm,
      toMvPolynomial_ofNormal_mulNormal_row vlt mlt t q acc,
      toMvPolynomial_ofMonomial_mergeVars]
    simp only [ofNormal, toMvPolynomial_add, toMvPolynomial_mul, toMvPolynomial_const]
    rw [mul_add, ← add_assoc]
    congr 1
    rw [MvPolynomial.C_mul, mul_assoc, mul_left_comm (MvPolynomial.C z'), ← mul_assoc]

private theorem toMvPolynomial_ofNormal_mulNormal [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool) :
    ∀ p q : List (ℤ × List α), (ofNormal (mulNormal vlt mlt p q)).toMvPolynomial =
      (ofNormal p).toMvPolynomial * (ofNormal q).toMvPolynomial
  | [], q => by simp [mulNormal, ofNormal]
  | (z, m) :: p, q => by
    unfold mulNormal
    rw [List.foldr_cons, toMvPolynomial_ofNormal_mulNormal_row]
    rw [show p.foldr (fun t acc => q.foldr (fun u acc' =>
      addTerm mlt (t.1 * u.1) (mergeVars vlt t.2 u.2) acc') acc) [] =
        mulNormal vlt mlt p q from rfl,
      toMvPolynomial_ofNormal_mulNormal vlt mlt p q]
    simp [ofNormal, add_mul]

/-- Normalization preserves the decoded `MvPolynomial`. -/
@[simp]
theorem toMvPolynomial_normalize [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool) (c : PolyCode α) :
    (c.normalize vlt mlt).toMvPolynomial = c.toMvPolynomial := by
  unfold normalize
  induction c with
  | const z =>
    unfold toNormal
    split_ifs with hz <;> simp [hz, ofNormal, ofMonomial]
  | var a => simp [toNormal, ofNormal, ofMonomial]
  | add p q hp hq =>
    simp [toNormal, toMvPolynomial_ofNormal_addNormal, hp, hq]
  | mul p q hp hq =>
    simp [toNormal, toMvPolynomial_ofNormal_mulNormal, hp, hq]

/-- Normalization preserves executable integer evaluation. -/
@[simp]
theorem eval_normalize [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool) (c : PolyCode α) (v : α → ℤ) :
    (c.normalize vlt mlt).eval v = c.eval v := by
  simp [eval_eq_mvPolynomial_eval]

/-- Normalization preserves executable natural-number evaluation. -/
theorem evalNat_normalize [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool) (c : PolyCode α) (v : α → ℕ) :
    (c.normalize vlt mlt).evalNat v = c.evalNat v := by
  simp [evalNat_eq_eval]

/-- Normalization preserves the decoded native `Poly`. -/
@[simp]
theorem toPoly_normalize [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool) (c : PolyCode α) :
    (c.normalize vlt mlt).toPoly = c.toPoly := by
  ext v
  simp

/-- Normalizing a code that represents a native `Poly` yields another code representing the
same `Poly`. -/
theorem toPoly_normalize_of_eq [DecidableEq α]
    (vlt : α → α → Bool) (mlt : List α → List α → Bool)
    {f : Poly α} {c : PolyCode α} (hc : c.toPoly = f) :
    (c.normalize vlt mlt).toPoly = f := by
  simp [hc]

/-- Block-preserving normalization preserves the decoded `MvPolynomial`. -/
@[simp]
theorem toMvPolynomial_normalizeBlock [DecidableEq β] [DecidableEq γ]
    [LT β] [DecidableLT β] [LT γ] [DecidableLT γ] (c : PolyCode (β ⊕ γ)) :
    c.normalizeBlock.toMvPolynomial = c.toMvPolynomial :=
  toMvPolynomial_normalize _ _ c

/-- Block-preserving normalization preserves executable integer evaluation. -/
@[simp]
theorem eval_normalizeBlock [DecidableEq β] [DecidableEq γ]
    [LT β] [DecidableLT β] [LT γ] [DecidableLT γ] (c : PolyCode (β ⊕ γ)) (v : β ⊕ γ → ℤ) :
    c.normalizeBlock.eval v = c.eval v :=
  eval_normalize _ _ c v

/-- Block-preserving normalization preserves executable natural-number evaluation. -/
theorem evalNat_normalizeBlock [DecidableEq β] [DecidableEq γ]
    [LT β] [DecidableLT β] [LT γ] [DecidableLT γ] (c : PolyCode (β ⊕ γ)) (v : β ⊕ γ → ℕ) :
    c.normalizeBlock.evalNat v = c.evalNat v :=
  evalNat_normalize _ _ c v

/-- Block-preserving normalization preserves the decoded native `Poly`. -/
@[simp]
theorem toPoly_normalizeBlock [DecidableEq β] [DecidableEq γ]
    [LT β] [DecidableLT β] [LT γ] [DecidableLT γ] (c : PolyCode (β ⊕ γ)) :
    c.normalizeBlock.toPoly = c.toPoly :=
  toPoly_normalize _ _ c

private theorem mem_insertVar (vlt : α → α → Bool) (a x : α) :
    ∀ l : List α, x ∈ insertVar vlt a l → x = a ∨ x ∈ l
  | [], hx => by simpa [insertVar] using hx
  | b :: bs, hx => by
    unfold insertVar at hx
    split_ifs at hx
    · simpa [or_assoc] using hx
    · rcases List.mem_cons.1 hx with rfl | hmem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases mem_insertVar vlt a x bs hmem with rfl | hmem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem')

private theorem mem_mergeVars (vlt : α → α → Bool) (x : α) :
    ∀ l₁ l₂ : List α, x ∈ mergeVars vlt l₁ l₂ → x ∈ l₁ ∨ x ∈ l₂
  | [], l₂, hx => Or.inr hx
  | a :: as, l₂, hx => by
    rcases mem_insertVar vlt a x _ hx with rfl | hmem
    · exact Or.inl (List.mem_cons_self ..)
    · rcases mem_mergeVars vlt x as l₂ hmem with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h2

private theorem mem_addTerm [DecidableEq α] (mlt : List α → List α → Bool)
    (z : ℤ) (m : List α) (S : List α) (hm : ∀ a ∈ m, a ∈ S) :
    ∀ rest : List (ℤ × List α), (∀ t ∈ rest, ∀ a ∈ t.2, a ∈ S) →
      ∀ t ∈ addTerm mlt z m rest, ∀ a ∈ t.2, a ∈ S
  | [], _, t, ht, a, ha => by
    unfold addTerm at ht
    by_cases hz : z = 0
    · simp [hz] at ht
    · simp only [hz, ↓reduceIte, List.mem_singleton] at ht
      subst ht; exact hm a ha
  | (z', m') :: rest, hrest, t, ht, a, ha => by
    unfold addTerm at ht
    by_cases hm' : m = m'
    · by_cases hzz : z + z' = 0
      · simp only [hm', ↓reduceIte, hzz] at ht
        exact hrest t (List.mem_cons_of_mem _ ht) a ha
      · simp only [hm', ↓reduceIte, hzz, List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact hrest (z', m') (List.mem_cons_self ..) a ha
        · exact hrest t (List.mem_cons_of_mem _ hmem) a ha
    · by_cases hmlt : mlt m m' = true
      · simp only [hm', ↓reduceIte, hmlt, List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact hm a ha
        · exact hrest t (List.mem_cons.2 hmem) a ha
      · simp only [hm', ↓reduceIte, hmlt, Bool.false_eq_true, List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact hrest (z', m') (List.mem_cons_self ..) a ha
        · exact mem_addTerm mlt z m S hm rest (fun u hu => hrest u (List.mem_cons_of_mem _ hu))
            t hmem a ha

private theorem mem_addNormal [DecidableEq α] (mlt : List α → List α → Bool) (S : List α) :
    ∀ p q : List (ℤ × List α),
      (∀ t ∈ p, ∀ a ∈ t.2, a ∈ S) → (∀ t ∈ q, ∀ a ∈ t.2, a ∈ S) →
      ∀ t ∈ addNormal mlt p q, ∀ a ∈ t.2, a ∈ S
  | [], _, _, hq => hq
  | (z, m) :: p, q, hp, hq =>
    mem_addTerm mlt z m S (hp (z, m) (List.mem_cons_self ..)) _
      (mem_addNormal mlt S p q (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hq)

private theorem mem_mulNormal_row [DecidableEq α] (vlt : α → α → Bool)
    (mlt : List α → List α → Bool) (S : List α) (t : ℤ × List α) (ht : ∀ a ∈ t.2, a ∈ S) :
    ∀ q acc : List (ℤ × List α),
      (∀ u ∈ q, ∀ a ∈ u.2, a ∈ S) → (∀ u ∈ acc, ∀ a ∈ u.2, a ∈ S) →
      ∀ u ∈ q.foldr (fun v acc' =>
        addTerm mlt (t.1 * v.1) (mergeVars vlt t.2 v.2) acc') acc, ∀ a ∈ u.2, a ∈ S
  | [], _, _, hacc => hacc
  | (z', m') :: q, acc, hq, hacc =>
    mem_addTerm mlt _ _ S (fun a ha => by
      rcases mem_mergeVars vlt a _ _ ha with h1 | h2
      · exact ht a h1
      · exact hq (z', m') (List.mem_cons_self ..) a h2) _
      (mem_mulNormal_row vlt mlt S t ht q acc (fun v hv => hq v (List.mem_cons_of_mem _ hv)) hacc)

private theorem mem_mulNormal [DecidableEq α] (vlt : α → α → Bool)
    (mlt : List α → List α → Bool) (S : List α) :
    ∀ p q : List (ℤ × List α),
      (∀ t ∈ p, ∀ a ∈ t.2, a ∈ S) → (∀ t ∈ q, ∀ a ∈ t.2, a ∈ S) →
      ∀ t ∈ mulNormal vlt mlt p q, ∀ a ∈ t.2, a ∈ S
  | [], _, _, _ => fun _ ht => by simp [mulNormal] at ht
  | (z, m) :: p, q, hp, hq =>
    mem_mulNormal_row vlt mlt S (z, m) (hp (z, m) (List.mem_cons_self ..)) q _ hq
      (mem_mulNormal vlt mlt S p q (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hq)

/-- Normalization introduces no new variables: every variable occurring in a term of
`toNormal vlt mlt c` already occurred in `c`. -/
theorem mem_toNormal_vars [DecidableEq α] (vlt : α → α → Bool) (mlt : List α → List α → Bool)
    (c : PolyCode α) : ∀ t ∈ toNormal vlt mlt c, ∀ a ∈ t.2, a ∈ c.vars := by
  induction c with
  | const z =>
    intro t ht
    unfold toNormal at ht
    split_ifs at ht
    · simp at ht
    · simp only [List.mem_singleton] at ht; subst ht; simp
  | var x =>
    intro t ht a ha
    simp only [toNormal, List.mem_singleton] at ht; subst ht
    simpa using ha
  | add p q hp hq =>
    simp only [toNormal, vars_add]
    exact mem_addNormal mlt (p.vars ++ q.vars) _ _
      (fun t ht a ha => List.mem_append_left _ (hp t ht a ha))
      (fun t ht a ha => List.mem_append_right _ (hq t ht a ha))
  | mul p q hp hq =>
    simp only [toNormal, vars_mul]
    exact mem_mulNormal vlt mlt (p.vars ++ q.vars) _ _
      (fun t ht a ha => List.mem_append_left _ (hp t ht a ha))
      (fun t ht a ha => List.mem_append_right _ (hq t ht a ha))

end Normalize

section PrimrecNormalize

variable {α β γ : Type*} [Primcodable α]

/-- `insertVar` is primitive recursive when the variable comparator is. -/
theorem primrec_insertVar {vlt : α → α → Bool} (hvlt : Primrec₂ vlt) :
    Primrec₂ (insertVar vlt) :=
  (Primrec.list_rec Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
    (Primrec.cond (hvlt.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂).to₂.of_eq fun a l => by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [insertVar, Bool.cond_eq_ite] at ih ⊢
      split_ifs
      · rfl
      · exact congrArg (b :: ·) ih

/-- `mergeVars` is primitive recursive when the variable comparator is. -/
theorem primrec_mergeVars {vlt : α → α → Bool} (hvlt : Primrec₂ vlt) :
    Primrec₂ (mergeVars vlt) :=
  (Primrec.list_foldr Primrec.fst Primrec.snd
    ((primrec_insertVar hvlt).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

/-- `addTerm` is primitive recursive when the monomial comparator is. -/
theorem primrec_addTerm [DecidableEq α] {mlt : List α → List α → Bool} (hmlt : Primrec₂ mlt) :
    Primrec fun p : (ℤ × List α) × List (ℤ × List α) => addTerm mlt p.1.1 p.1.2 p.2 := by
  have hbase : Primrec fun p : (ℤ × List α) × List (ℤ × List α) =>
      if p.1.1 = 0 then ([] : List (ℤ × List α)) else [p.1] :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      (Primrec.const []) (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
  have hsum : Primrec fun q : ((ℤ × List α) × List (ℤ × List α)) ×
      (ℤ × List α) × List (ℤ × List α) × List (ℤ × List α) =>
      q.1.1.1 + q.2.1.1 :=
    Primrec₂.int_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hstep : Primrec₂ fun (p : (ℤ × List α) × List (ℤ × List α))
      (q : (ℤ × List α) × List (ℤ × List α) × List (ℤ × List α)) =>
      if p.1.2 = q.1.2 then
        if p.1.1 + q.1.1 = 0 then q.2.1 else (p.1.1 + q.1.1, q.1.2) :: q.2.1
      else if mlt p.1.2 q.1.2 then p.1 :: q.1 :: q.2.1
      else q.1 :: q.2.2 :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.ite (Primrec.eq.comp hsum (Primrec.const 0))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp
          (Primrec.pair hsum (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite
        (Primrec.eq.comp (hmlt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) (Primrec.const true))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  exact (Primrec.list_rec Primrec.snd hbase hstep).of_eq fun ⟨⟨z, m⟩, rest⟩ => by
    induction rest with
    | nil => rfl
    | cons t rs ih => cases t; simp [addTerm, ih]

/-- `addNormal` is primitive recursive when the monomial comparator is. -/
theorem primrec_addNormal [DecidableEq α] {mlt : List α → List α → Bool} (hmlt : Primrec₂ mlt) :
    Primrec₂ (addNormal mlt) :=
  (Primrec.list_foldr Primrec.fst Primrec.snd
    ((primrec_addTerm hmlt).comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).to₂).to₂

/-- `mulNormal` is primitive recursive when both comparators are. -/
theorem primrec_mulNormal [DecidableEq α] {vlt : α → α → Bool} {mlt : List α → List α → Bool}
    (hvlt : Primrec₂ vlt) (hmlt : Primrec₂ mlt) : Primrec₂ (mulNormal vlt mlt) :=
  have hrow : Primrec₂ fun (q : (List (ℤ × List α) × List (ℤ × List α)) ×
      (ℤ × List α) × List (ℤ × List α)) (p : (ℤ × List α) × List (ℤ × List α)) =>
      addTerm mlt (q.2.1.1 * p.1.1) (mergeVars vlt q.2.1.2 p.1.2) p.2 :=
    ((primrec_addTerm hmlt).comp <|
      Primrec.pair
        (Primrec.pair
          (Primrec₂.int_mul.comp
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          ((primrec_mergeVars hvlt).comp
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)).to₂
  (Primrec.list_foldr Primrec.fst (Primrec.const [])
    (Primrec.list_foldr (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd) hrow).to₂).to₂

/-- `toNormal` is primitive recursive when both comparators are. -/
theorem primrec_toNormal [DecidableEq α] {vlt : α → α → Bool} {mlt : List α → List α → Bool}
    (hvlt : Primrec₂ vlt) (hmlt : Primrec₂ mlt) : Primrec (toNormal vlt mlt) :=
  have hc : Primrec₂ fun (_ : Unit) (z : ℤ) =>
      if z = 0 then ([] : List (ℤ × List α)) else [(z, [])] :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const []))
        (Primrec.const []))).to₂
  have hv : Primrec₂ fun (_ : Unit) (a : α) => ([((1 : ℤ), [a])] : List (ℤ × List α)) :=
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
      (Primrec.const [])).to₂
  ((primrec_fold (β := Unit) hc hv
    ((primrec_addNormal hmlt).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
    ((primrec_mulNormal hvlt hmlt).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).comp (Primrec.const ()) Primrec.id).of_eq fun c => by
    induction c with
    | const z => simp [toNormal]
    | var a => simp [toNormal]
    | add p q hp hq =>
      simp only [fold_add, id_eq, toNormal] at hp hq ⊢
      exact congrArg₂ (addNormal mlt) hp hq
    | mul p q hp hq =>
      simp only [fold_mul, id_eq, toNormal] at hp hq ⊢
      exact congrArg₂ (mulNormal vlt mlt) hp hq

/-- `ofMonomial` is primitive recursive. -/
theorem primrec_ofMonomial : Primrec (ofMonomial : List α → PolyCode α) :=
  (Primrec.list_foldr Primrec.id (Primrec.const (const 1))
    (primrec₂_mul.comp (primrec_var.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => by
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons, id_eq, ofMonomial] at ih ⊢
      exact congrArg (mul (var a)) ih

/-- `ofNormal` is primitive recursive. -/
theorem primrec_ofNormal : Primrec (ofNormal : List (ℤ × List α) → PolyCode α) :=
  (Primrec.list_foldr Primrec.id (Primrec.const (const 0))
    (primrec₂_add.comp
      (primrec₂_mul.comp (primrec_const.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec_ofMonomial.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p => by
    induction p with
    | nil => rfl
    | cons t ts ih =>
      cases t
      simp only [List.foldr_cons, id_eq, ofNormal] at ih ⊢
      exact congrArg (add (mul (const _) (ofMonomial _))) ih

/-- Normalization is primitive recursive when both comparators are. -/
theorem primrec_normalize [DecidableEq α] {vlt : α → α → Bool} {mlt : List α → List α → Bool}
    (hvlt : Primrec₂ vlt) (hmlt : Primrec₂ mlt) : Primrec (normalize vlt mlt) :=
  primrec_ofNormal.comp (primrec_toNormal hvlt hmlt)

/-- `sumLt` is primitive recursive when `<` is primitive recursive on both blocks. -/
theorem primrec_sumLt [Primcodable β] [Primcodable γ] [LT β] [DecidableLT β] [LT γ] [DecidableLT γ]
    (hβ : PrimrecRel ((· < ·) : β → β → Prop)) (hγ : PrimrecRel ((· < ·) : γ → γ → Prop)) :
    Primrec₂ (sumLt : β ⊕ γ → β ⊕ γ → Bool) :=
  (Primrec.sumCasesOn Primrec.fst
    (Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst)
      (hβ.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.const true).to₂).to₂
    (Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.const false).to₂
      (hγ.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂.of_eq fun x y => by
    cases x <;> cases y <;> rfl

/-- `listLexLt` is primitive recursive when the variable comparator is. -/
theorem primrec_listLexLt [DecidableEq α] {vlt : α → α → Bool} (hvlt : Primrec₂ vlt) :
    Primrec₂ (listLexLt vlt) := by
  have hlen1 : Primrec fun p : List α × List α => p.1.length := Primrec.list_length.comp Primrec.fst
  have hlen2 : Primrec fun p : List α × List α => p.2.length := Primrec.list_length.comp Primrec.snd
  have hmin : Primrec fun p : List α × List α => min p.1.length p.2.length :=
    Primrec.ite (Primrec.nat_le.comp hlen1 hlen2) hlen1 hlen2
  have hdiff : Primrec₂ fun (p : List α × List α) (i : ℕ) => decide (p.1[i]? ≠ p.2[i]?) :=
    Primrec.not.comp <| Primrec.eq.decide.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hfind : Primrec fun p : List α × List α =>
      (List.range (min p.1.length p.2.length)).find? (fun i => decide (p.1[i]? ≠ p.2[i]?)) :=
    Primrec.list_find? (Primrec.list_range.comp hmin) hdiff
  have hcmp : Primrec₂ fun (p : List α × List α) (i : ℕ) =>
      match p.1[i]?, p.2[i]? with
      | some a, some b => vlt a b
      | _, _ => false :=
    (Primrec.option_casesOn (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const false)
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.const false)
        (hvlt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂.of_eq fun p i => by
      dsimp only
      cases p.1[i]? with
      | none => rfl
      | some a => cases p.2[i]? <;> simp
  exact (Primrec.option_casesOn hfind (Primrec.nat_lt.decide.comp hlen1 hlen2) hcmp).to₂.of_eq
    fun l₁ l₂ => by
      simp only [listLexLt]
      cases (List.range (min l₁.length l₂.length)).find? (fun i => decide (l₁[i]? ≠ l₂[i]?)) <;>
        rfl

/-- Block-preserving normalization is primitive recursive when `<` is primitive recursive on both
variable blocks (for instance on `Fin n ⊕ Fin m` and `ℕ ⊕ ℕ`). -/
theorem primrec_normalizeBlock [Primcodable β] [Primcodable γ] [DecidableEq β] [DecidableEq γ]
    [LT β] [DecidableLT β] [LT γ] [DecidableLT γ]
    (hβ : PrimrecRel ((· < ·) : β → β → Prop)) (hγ : PrimrecRel ((· < ·) : γ → γ → Prop)) :
    Primrec (normalizeBlock : PolyCode (β ⊕ γ) → PolyCode (β ⊕ γ)) :=
  primrec_normalize (primrec_sumLt hβ hγ) (primrec_listLexLt (primrec_sumLt hβ hγ))

end PrimrecNormalize

end TauCeti.PolyCode
