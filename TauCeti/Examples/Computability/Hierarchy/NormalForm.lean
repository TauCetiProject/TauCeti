/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.Hierarchy.NormalForm.Boolean
import TauCeti.Computability.Hierarchy.NormalForm.Quantifier
import TauCeti.Computability.Hierarchy.NormalForm.Substitution

/-!
# Displayed arithmetical normal-form codes and their effective transformations

These examples exercise only the public API of `QuantifierPrefix` and `NormalFormCode` without
unfolding module-private bodies: prefix order and contraction, concrete valid oracle-dependent
codes, primitive recursive Boolean transformations (`neg`, `and`, `or`), quantifier addition
(`addExists`, `addForall`) and substitution (`preimage`), soundness and completeness for
arithmetical pointclasses, and Π⁰₂-completeness / undecidability of validity.
-/

open Encodable TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy NormalFormCode

-- Prefix order: `zero` lies below every positive prefix, while Σ⁰₁ and Π⁰₁ are incomparable.
example : QuantifierPrefix.zero < .sigma 0 ∧
    ¬(QuantifierPrefix.sigma 0 ≤ .pi 0) ∧ ¬(QuantifierPrefix.pi 0 ≤ .sigma 0) := by
  refine ⟨by simp [QuantifierPrefix.lt_iff], ?_, ?_⟩ <;> simp [QuantifierPrefix.le_iff]

-- Prefix contraction versus alternation under `addExists` and `addForall`.
example : (QuantifierPrefix.sigma 1).addExists = .sigma 1 ∧
    (QuantifierPrefix.sigma 1).addForall = .pi 2 ∧
    (QuantifierPrefix.pi 0).dual = .sigma 0 := by
  simp

-- Semantic characterization of quantifier addition (including same-polarity contraction).
example (p : QuantifierPrefix) (R : List ℕ → Prop) (xs : List ℕ)
    (Z : Set ℕ) (S : ℕ × ℕ → Prop) (hS : p.IsClass Z S) :
    (p.addExists.Eval (fun l => R (p.expandExists l)) xs ↔ ∃ y, p.Eval R (y :: xs)) ∧
    (p.addForall.Eval (fun l => R (p.expandForall l)) xs ↔ ∀ y, p.Eval R (y :: xs)) ∧
    p.addExists.IsClass Z (fun x => ∃ y, S (x, y)) ∧
    p.addForall.IsClass Z (fun x => ∀ y, S (x, y)) :=
  ⟨by simp, by simp, hS.exists_nat, hS.forall_nat⟩

-- A concrete valid oracle-dependent Δ⁰₀ code querying whether `encode [x] ∈ Z`.
example (Z : Set ℕ) :
    let nf : NormalFormCode := ⟨.zero, 1, Code.oracle⟩
    nf.IsValid Z ∧ ∀ x : ℕ, nf.EvalList Z [x] ↔ encode [x] ∈ Z := by
  intro nf
  refine ⟨isValid_iff.2 fun l _ => ?_, fun x => ?_⟩
  · by_cases h : encode l ∈ Z
    · exact ⟨true, by simp [nf, h]⟩
    · exact ⟨false, by simp [nf, h]⟩
  · rw [evalList_iff, QuantifierPrefix.eval_zero, matrixHolds_iff]
    simp [nf, Set.indicator]

-- Valid codes combine effectively under `neg`, `and`, and `or`, satisfying exact semantics.
example (Z : Set ℕ) {nf₁ nf₂ : NormalFormCode}
    (h₁ : nf₁.IsValid Z) (h₂ : nf₂.IsValid Z)
    (hq : nf₁.quantifiers = nf₂.quantifiers) (ha : nf₁.arity = nf₂.arity)
    (xs : List ℕ) (hxs : xs.length = nf₁.arity) :
    ∃ nfAnd nfOr,
      nf₁.and nf₂ = some nfAnd ∧ nf₁.or nf₂ = some nfOr ∧
      nfAnd.neg.IsValid Z ∧
      (nfAnd.neg.EvalList Z xs ↔ ¬(nf₁.EvalList Z xs ∧ nf₂.EvalList Z xs)) ∧
      (nfOr.EvalList Z xs ↔ nf₁.EvalList Z xs ∨ nf₂.EvalList Z xs) := by
  obtain ⟨nfAnd, hand⟩ := (exists_and_iff nf₁ nf₂).2 ⟨hq, ha⟩
  obtain ⟨nfOr, hor⟩ := (exists_or_iff nf₁ nf₂).2 ⟨hq, ha⟩
  have hvalid := h₁.and h₂ hand
  refine ⟨nfAnd, nfOr, hand, hor, hvalid.neg, ?_, evalList_or h₁ h₂ hor hxs⟩
  rw [evalList_neg hvalid (by simpa [arity_and hand] using hxs), evalList_and h₁ h₂ hand hxs]

-- Mismatched prefixes or arities cause `and` and `or` to return `none`.
example {nf₁ nf₂ : NormalFormCode}
    (h : nf₁.quantifiers ≠ nf₂.quantifiers ∨ nf₁.arity ≠ nf₂.arity) :
    nf₁.and nf₂ = none ∧ nf₁.or nf₂ = none := by
  simp [h]

-- Double negation of `falseCode` is valid and remains identically false on tuples.
example (Z : Set ℕ) (p : QuantifierPrefix) (k : ℕ)
    (x : Fin (falseCode p k).neg.neg.arity → ℕ) :
    (falseCode p k).neg.neg.IsValid Z ∧ ¬(falseCode p k).neg.neg.Holds Z x := by
  have hf := isValid_falseCode Z p k
  refine ⟨hf.neg.neg, ?_⟩
  rw [holds_neg hf.neg, holds_neg hf]
  simp

-- Composite Boolean code transformations remain primitive recursive on encoded codes.
example : Primrec fun p : NormalFormCode × NormalFormCode =>
    encode ((p.1.and p.2).map neg) :=
  Primrec.encode.comp
    ((Primrec.option_map (primrec₂_and.comp Primrec.fst Primrec.snd)
      (primrec_neg.comp Primrec.snd)))

-- Soundness: any valid normal-form code defines a predicate in its displayed pointclass.
example (Z : Set ℕ) {nf : NormalFormCode} (h : nf.IsValid Z) :
    nf.quantifiers.IsClass Z (nf.Holds Z) :=
  h.isClass_holds

-- Completeness: every Σ⁰₂ predicate on pairs is realized by a valid normal-form code.
example (Z : Set ℕ) (P : (Fin 2 → ℕ) → Prop) (hP : IsSigma Z 2 P) :
    ∃ nf : NormalFormCode, nf.quantifiers = .sigma 1 ∧ nf.arity = 2 ∧ nf.IsValid Z ∧
      ∀ x, nf.EvalList Z (List.ofFn x) ↔ P x := by
  simpa using isSigma_iff_exists_normalFormCode.1 hP

-- Exact Π⁰₂-completeness and undecidability of `NormalFormCode.IsValid Z`.
example (Z : Set ℕ) :
    IsPi Z 2 (NormalFormCode.IsValid Z) ∧
    OneOneReducible (· ∈ totality Z) (NormalFormCode.IsValid Z) ∧
    ¬IsSigma Z 2 (NormalFormCode.IsValid Z) ∧
    ¬ComputablePred (NormalFormCode.IsValid Z) :=
  ⟨isPi_two_isValid, oneOneReducible_totality_isValid,
    not_isSigma_two_isValid, not_computablePred_isValid⟩

-- Matrix-level characterizations and `QuantifierPrefix.eval_and_unpair_iff` / `eval_or_unpair_iff`.
example (Z : Set ℕ) {nf₁ nf₂ nfAnd nfOr : NormalFormCode}
    (h₁ : nf₁.IsValid Z) (h₂ : nf₂.IsValid Z)
    (hand : nf₁.and nf₂ = some nfAnd) (hor : nf₁.or nf₂ = some nfOr)
    {l : List ℕ} (hl : l.length = nf₁.quantifiers.depth + nf₁.arity)
    (p : QuantifierPrefix) (R₁ R₂ : List ℕ → Prop) (xs₁ xs₂ xs : List ℕ) :
    (falseCode p nf₁.arity).matrix = Code.zero ∧
    nf₁.neg.matrix = Code.boolNot nf₁.matrix ∧
    (nf₁.neg.MatrixHolds Z l ↔ ¬nf₁.MatrixHolds Z l) ∧
    (nfAnd.MatrixHolds Z l ↔
      nf₁.MatrixHolds Z ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.1) ++
        l.drop nf₁.quantifiers.depth) ∧
      nf₂.MatrixHolds Z ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.2) ++
        l.drop nf₁.quantifiers.depth)) ∧
    (nfOr.MatrixHolds Z l ↔
      nf₁.MatrixHolds Z ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.1) ++
        l.drop nf₁.quantifiers.depth) ∨
      nf₂.MatrixHolds Z ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.2) ++
        l.drop nf₁.quantifiers.depth)) ∧
    (p.Eval (fun m =>
        R₁ ((m.take p.depth).map (fun y => y.unpair.1) ++ xs₁) ∧
        R₂ ((m.take p.depth).map (fun y => y.unpair.2) ++ xs₂)) xs ↔
      p.Eval R₁ xs₁ ∧ p.Eval R₂ xs₂) ∧
    (p.Eval (fun m =>
        R₁ ((m.take p.depth).map (fun y => y.unpair.1) ++ xs₁) ∨
        R₂ ((m.take p.depth).map (fun y => y.unpair.2) ++ xs₂)) xs ↔
      p.Eval R₁ xs₁ ∨ p.Eval R₂ xs₂) :=
  ⟨matrix_falseCode p nf₁.arity, matrix_neg nf₁, h₁.matrixHolds_neg hl,
    matrixHolds_and h₁ h₂ hand hl, matrixHolds_or h₁ h₂ hor hl,
    QuantifierPrefix.eval_and_unpair_iff p R₁ R₂ xs₁ xs₂ xs,
    QuantifierPrefix.eval_or_unpair_iff p R₁ R₂ xs₁ xs₂ xs⟩

-- Strict dual order simplification, Boolean closure of `IsClass`, and explicit code equations.
example (Z : Set ℕ) (p q : QuantifierPrefix) {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : p.IsClass Z P) (hQ : p.IsClass Z Q) {nf₁ nf₂ nfAnd nfOr : NormalFormCode}
    (hq : nf₁.quantifiers = nf₂.quantifiers) (ha : nf₁.arity = nf₂.arity)
    (hand : nf₁.and nf₂ = some nfAnd) (hor : nf₁.or nf₂ = some nfOr) :
    (p.dual < q.dual ↔ p < q) ∧
    p.IsClass Z (fun x => P x ∧ Q x) ∧
    p.IsClass Z (fun x => P x ∨ Q x) ∧
    (∃ c₁ c₂ : Code,
      nf₁.and nf₂ = some ⟨nf₁.quantifiers, nf₁.arity,
        Code.boolAnd (Code.comp nf₁.matrix c₁) (Code.comp nf₂.matrix c₂)⟩ ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c₁ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.1) ++
            l.drop nf₁.quantifiers.depth)) ∧
        Code.eval O c₂ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.2) ++
            l.drop nf₁.quantifiers.depth))) ∧
    (∃ c₁ c₂ : Code,
      nf₁.or nf₂ = some ⟨nf₁.quantifiers, nf₁.arity,
        Code.boolOr (Code.comp nf₁.matrix c₁) (Code.comp nf₂.matrix c₂)⟩ ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c₁ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.1) ++
            l.drop nf₁.quantifiers.depth)) ∧
        Code.eval O c₂ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.2) ++
            l.drop nf₁.quantifiers.depth))) ∧
    (∃ c₁ c₂ : Code,
      nfAnd.matrix = Code.boolAnd (Code.comp nf₁.matrix c₁) (Code.comp nf₂.matrix c₂) ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c₁ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.1) ++
            l.drop nf₁.quantifiers.depth)) ∧
        Code.eval O c₂ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.2) ++
            l.drop nf₁.quantifiers.depth))) ∧
    (∃ c₁ c₂ : Code,
      nfOr.matrix = Code.boolOr (Code.comp nf₁.matrix c₁) (Code.comp nf₂.matrix c₂) ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c₁ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.1) ++
            l.drop nf₁.quantifiers.depth)) ∧
        Code.eval O c₂ (encode l) = Part.some (encode
          ((l.take nf₁.quantifiers.depth).map (fun y => y.unpair.2) ++
            l.drop nf₁.quantifiers.depth))) :=
  ⟨by simp, hP.and hQ, hP.or hQ, exists_and_eq_some hq ha, exists_or_eq_some hq ha,
    exists_matrix_and hand, exists_matrix_or hor⟩

-- Quantifying the oracle query `encode [x] ∈ Z` gives a valid Σ⁰₁ code for `∃ x, encode [x] ∈ Z`.
example (Z : Set ℕ) :
    let nf : NormalFormCode := ⟨.zero, 1, Code.oracle⟩
    nf.addExists.quantifiers = .sigma 0 ∧ nf.addExists.IsValid Z ∧
      (nf.addExists.EvalList Z [] ↔ ∃ x : ℕ, encode [x] ∈ Z) := by
  intro nf
  have hval : nf.IsValid Z := isValid_iff.2 fun l _ => by
    by_cases h : encode l ∈ Z
    · exact ⟨true, by simp [nf, h]⟩
    · exact ⟨false, by simp [nf, h]⟩
  refine ⟨by simp [nf], hval.addExists (by simp [nf]), ?_⟩
  rw [evalList_addExists]
  refine exists_congr fun x => ?_
  rw [evalList_iff, QuantifierPrefix.eval_zero, matrixHolds_iff]
  simp [nf, Set.indicator]

-- An `∃` in front of a Σ⁰₂ code contracts into its leading block, while an `∀` alternates.
example (Z : Set ℕ) {nf : NormalFormCode} (h : nf.IsValid Z) (hq : nf.quantifiers = .sigma 1)
    (xs : List ℕ) :
    nf.addExists.quantifiers = .sigma 1 ∧ nf.addForall.quantifiers = .pi 2 ∧
      (nf.addForall.EvalList Z xs ↔ ∀ y, nf.EvalList Z (y :: xs)) ∧
      (nf.arity ≠ 0 → IsSigma Z 2 (nf.addExists.Holds Z)) := by
  refine ⟨by simp [hq], by simp [hq], evalList_addForall Z nf xs, fun ha => ?_⟩
  simpa [hq] using (h.addExists ha).isClass_holds

-- Duplicating a variable by substitution turns a binary code into a unary one.
example (Z : Set ℕ) {nf : NormalFormCode} (h : nf.IsValid Z) (ha : nf.arity = 2) :
    ∃ nf' : NormalFormCode, nf'.quantifiers = nf.quantifiers ∧ nf'.arity = 1 ∧
      nf'.IsValid Z ∧ ∀ x, nf'.EvalList Z [x] ↔ nf.EvalList Z [x, x] := by
  have hdup : Primrec fun n : ℕ =>
      encode [(Denumerable.ofNat (List ℕ) n).headI, (Denumerable.ofNat (List ℕ) n).headI] :=
    Primrec.encode.comp (Primrec.list_cons.comp (Primrec.list_headI.comp (Primrec.ofNat (List ℕ)))
      (Primrec.list_cons.comp (Primrec.list_headI.comp (Primrec.ofNat (List ℕ)))
        (Primrec.const [])))
  obtain ⟨g, hg⟩ := Code.exists_code_of_computable hdup.to_comp
  have hgx (x : ℕ) : encode [x, x] ∈ Code.eval Z.oracle g (encode [x]) := by simp [hg]
  refine ⟨nf.preimage 1 g, quantifiers_preimage .., arity_preimage .., h.preimage fun xs hxs => ?_,
    fun x => evalList_preimage (hgx x)⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hxs
  exact ⟨[x, x], by simp [ha], hgx x⟩

-- Quantifier addition and substitution remain primitive recursive under composition.
example : Primrec fun p : NormalFormCode × Code => (p.1.preimage 2 p.2).addExists.addForall :=
  primrec_addForall.comp (primrec_addExists.comp (primrec_preimage.comp
    (Primrec.fst.pair ((Primrec.const 2).pair Primrec.snd))))
