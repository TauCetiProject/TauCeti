/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SAT.ComputationTableau
public import TauCeti.Computability.SAT.Language
public import TauCeti.Computability.TuringMachine.BitPrinter.Encoding
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import TauCeti.Algebra.Polynomial.Eval.Monotone

/-!
# SAT formulas for polynomial-time verifiers

The tableau is instantiated with the length and time bounds of a polynomial-time verifier.
Its variables are encoded by two unary coordinates and a tag from a fixed finite alphabet.
The resulting bit string is in the canonical CNF-SAT language exactly when the verifier
accepts some bounded certificate. The finite tags and their bit strings depend only on the
verifier, so the same printer handles every input word.
-/

public section

namespace TauCeti.Propositional.Tableau

open Std.Internal.Sat Turing Function

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private abbrev Tag (tm : FinTM2) :=
  (Option tm.Λ × tm.σ) ⊕ (Σ k, Option (tm.Letter k))

private noncomputable def tagNumber (tm : FinTM2) [Finite (tm.Γ tm.k₁)] : Tag tm ↪ ℕ :=
  let _ := Fintype.ofFinite (Tag tm)
  (Fintype.equivFin (Tag tm)).toEmbedding.trans Fin.valEmbedding

private def coordinates {tm : FinTM2} : Atom tm → ℕ × ℕ × Tag tm
  | .control t l s => (t, 0, .inl (l, s))
  | .cell t k i a => (t, i, .inr ⟨k, a⟩)

private theorem coordinates_injective (tm : FinTM2) : Injective (coordinates (tm := tm)) := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private def packAtomDigits (t i : ℕ) (tag : List Bool) : List Bool :=
  BitString.pair (List.replicate t true) (BitString.pair (List.replicate i true) tag)

/-- Binary digits of the variable name. The last digit is one even when the coordinates and
tag are all zero. -/
noncomputable def atomDigits {tm : FinTM2} [Finite (tm.Γ tm.k₁)] (v : Atom tm) : List Bool :=
  let (t, i, tag) := coordinates v
  packAtomDigits t i (Computability.encodeNat (tagNumber tm tag) ++ [true])

/-- The binary representation distinguishes every pair of distinct tableau atoms. -/
theorem atomDigits_injective (tm : FinTM2) [Finite (tm.Γ tm.k₁)] :
    Injective (atomDigits (tm := tm)) := by
  intro a b hab
  refine coordinates_injective tm ?_
  rcases hA : coordinates a with ⟨ta, ia, ka⟩
  rcases hB : coordinates b with ⟨tb, ib, kb⟩
  simp only [atomDigits, hA, hB, packAtomDigits] at hab
  simp only [Prod.mk.injEq]
  obtain ⟨ht, hrest⟩ := BitString.pair_injective2 hab
  obtain ⟨hi, hk⟩ := BitString.pair_injective2 hrest
  have htag : ka = kb := (tagNumber tm).injective
    (Computability.encodingNatBool.encode_injective (List.append_cancel_right hk))
  exact ⟨by simpa using congrArg List.length ht, by simpa using congrArg List.length hi, htag⟩

/-- The last digit of a tableau variable name is one. -/
@[simp]
theorem getLast?_atomDigits {tm : FinTM2} [Finite (tm.Γ tm.k₁)] (v : Atom tm) :
    (atomDigits v).getLast? = some true := by
  simp [atomDigits, packAtomDigits, BitString.pair_def, List.getLast?_append]

/-- The natural-number name of a tableau variable in the SAT encoding. -/
noncomputable def atomNumber {tm : FinTM2} [Finite (tm.Γ tm.k₁)] (v : Atom tm) : ℕ :=
  Computability.decodeNat (atomDigits v)

/-- Encoding a tableau variable's number recovers its canonical digits. -/
@[simp]
theorem encodeNat_atomNumber {tm : FinTM2} [Finite (tm.Γ tm.k₁)] (v : Atom tm) :
    Computability.encodeNat (atomNumber v) = atomDigits v := by
  obtain ⟨n, hn⟩ := Computability.mem_range_encodeNat_iff.mpr (Or.inr (getLast?_atomDigits v))
  rw [atomNumber, ← hn, Computability.decode_encodeNat]

/-- Distinct tableau atoms receive distinct SAT variable numbers. -/
theorem atomNumber_injective (tm : FinTM2) [Finite (tm.Γ tm.k₁)] :
    Injective (atomNumber (tm := tm)) := by
  intro a b h
  exact atomDigits_injective tm (by
    simpa only [encodeNat_atomNumber] using congrArg Computability.encodeNat h)

/-- The bounded tableau written in the canonical SAT encoding. -/
noncomputable def encode (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (x : List (tm.Γ tm.k₀)) (bound time : ℕ) (y : List (tm.Γ tm.k₁)) : List Bool :=
  encodeCNF ((clauses tm x bound time y).map fun C => C.map (Prod.map atomNumber id))

/-- The encoded tableau is satisfiable exactly when some witness of length at most `bound`
makes the machine halt with output `y` within `time` steps. -/
@[simp]
theorem encode_mem_satLang_iff (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (x : List (tm.Γ tm.k₀)) (bound time : ℕ) (y : List (tm.Γ tm.k₁)) :
    encode tm x bound time y ∈ satLang ↔
      ∃ w : List (tm.Γ tm.k₀), w.length ≤ bound ∧
        tm.stepOrStay^[time] (initList tm (x ++ w)) = haltList tm y := by
  classical
  rw [encode, encodeCNF_mem_satLang_iff, cnfOfLists_map,
    satisfiable_image_relabel (atomNumber_injective tm), satisfiable_clauses_iff]

open BitPrinter

variable {V : Type}

private theorem isPoly_literal {t i : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hi : IsPolyCount i) (tag : List Bool) (sign : Bool) :
    IsPoly (fun X => sign :: BitString.delim (packAtomDigits (t X) (i X) tag)) :=
  (isPoly_const [sign]).append
    (IsPoly.delim (ht.pair (hi.pair (isPoly_const tag))))

private noncomputable def literalPrinter (tm : FinTM2) [Finite (tm.Γ tm.k₁)] :
    LiteralPrinter tm where
  bits l := encodeLit (atomNumber l.1, l.2)
  control ht l s sign := by
    simpa only [encodeLit_def, encodeNat_atomNumber, atomDigits, coordinates] using
      isPoly_literal ht (isPolyCount_const 0)
        (Computability.encodeNat (tagNumber tm (.inl (l, s))) ++ [true]) sign
  cell ht hi k a sign := by
    simpa only [encodeLit_def, encodeNat_atomNumber, atomDigits, coordinates] using
      isPoly_literal ht hi
        (Computability.encodeNat (tagNumber tm (.inr ⟨k, a⟩)) ++ [true]) sign

/-- The canonical encoding of a bounded tableau can be printed in polynomial time. -/
theorem isPoly_encode (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (e : Bool → tm.Γ tm.k₀)
    {x : (V → List Bool) → List Bool} (hx : IsPoly x) {bound time : (V → List Bool) → ℕ}
    (hb : IsPolyCount bound) (ht : IsPolyCount time) (y : List (tm.Γ tm.k₁)) :
    IsPoly (fun X => encode tm ((x X).map e) (bound X) (time X) y) := by
  have hclause : (literalPrinter tm).clauseBits = fun C =>
      true :: ((C.flatMap fun l => true :: encodeLit (atomNumber l.1, l.2)) ++ [false]) := by
    funext C
    simp only [LiteralPrinter.clauseBits_eq_flatMap, literalPrinter]
  simpa only [encode, encodeCNF_eq_flatMap, encodeClause_eq_flatMap,
    LiteralPrinter.formulaBits_eq_flatMap, hclause, List.flatMap_map, Prod.map, id_eq] using
    ((literalPrinter tm).isPoly_tableau e hx hb ht y).append (isPoly_const [false])

end TauCeti.Propositional.Tableau

namespace TauCeti.Propositional

open TauCeti.Computability Turing Function StateTransition

private theorem verifier_output {f : List Bool → List Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (x w : List Bool) (bound : ℕ) (hw : w.length ≤ bound) :
    m.tm.stepOrStay^[(m.time.eval (2 * x.length + 1 + bound))]
        (initList m.tm ((BitString.delim x ++ w).map m.inputAlphabet.symm)) =
      haltList m.tm ((f (BitString.pair x w)).map m.outputAlphabet.symm) := by
  have h := m.outputsFun (BitString.pair x w)
  have ht : m.time.eval (BitString.pair x w).length ≤
      m.time.eval (2 * x.length + 1 + bound) := by
    rw [BitString.length_pair]
    exact m.time.eval_monotone (Nat.add_le_add_left hw _)
  have h' : TM2OutputsInTime m.tm ((BitString.pair x w).map m.inputAlphabet.symm)
      (some ((f (BitString.pair x w)).map m.outputAlphabet.symm))
      (m.time.eval (2 * x.length + 1 + bound)) :=
    ⟨h.toEvalsTo, h.steps_le_m.trans ht⟩
  rw [← BitString.pair_def]
  exact FinTM2.iterate_stepOrStay_eq_of_outputs h'

/-- The SAT code of the tableau of a verifier on a paired input word and bounded certificate. -/
noncomputable def verifierSATCode {f : List Bool → List Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  let _ : Finite (m.tm.Γ m.tm.k₁) := Finite.of_injective _ m.outputAlphabet.injective
  let bound := p.eval x.length
  Tableau.encode m.tm ((BitString.delim x).map m.inputAlphabet.symm) bound
    (m.time.eval (2 * x.length + 1 + bound)) [m.outputAlphabet.symm true]

/-- The verifier tableau accepts precisely when the verifier returns true on a pair formed
from the input and a certificate of the allowed length. -/
@[simp]
theorem verifierSATCode_mem_satLang_iff {f : List Bool → List Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (p : Polynomial ℕ) (x : List Bool) :
    verifierSATCode m p x ∈ satLang ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ f (BitString.pair x w) = [true] := by
  let bound := p.eval x.length
  rw [verifierSATCode, Tableau.encode_mem_satLang_iff]
  constructor
  · rintro ⟨w, hw, hrun⟩
    let w' := w.map m.inputAlphabet
    have hlen : w'.length ≤ bound := by simpa only [w', List.length_map] using hw
    have hm : w'.map m.inputAlphabet.symm = w := by
      simp [w', List.map_map, comp_def]
    have he := verifier_output m x w' bound hlen
    rw [List.map_append, hm, hrun] at he
    refine ⟨w', hlen, List.map_injective_iff.mpr m.outputAlphabet.symm.injective ?_⟩
    simpa [haltList] using (congrArg (fun c : m.tm.Cfg => c.stk m.tm.k₁) he).symm
  · rintro ⟨w, hw, h⟩
    have he := verifier_output m x w bound hw
    rw [List.map_append, h, List.map_cons, List.map_nil] at he
    exact ⟨w.map m.inputAlphabet.symm, by simpa only [List.length_map] using hw, he⟩

/-- The map from an input to the SAT code of its verifier tableau runs in polynomial time. -/
theorem isPolyTime_verifierSATCode {f : List Bool → List Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) id f) (p : Polynomial ℕ) :
    IsPolyTime (verifierSATCode m p) := by
  let _ : Finite (m.tm.Γ m.tm.k₁) := Finite.of_injective _ m.outputAlphabet.injective
  have hx := BitPrinter.isPoly_arg ()
  have hprefix := hx.delim
  have hb := hx.length.eval p
  have ht := (hprefix.length.add hb).eval m.time
  apply BitPrinter.IsPoly.isPolyTime
  simpa only [verifierSATCode, BitString.length_delim] using
    Tableau.isPoly_encode m.tm m.inputAlphabet.symm hprefix hb ht [m.outputAlphabet.symm true]

end TauCeti.Propositional
