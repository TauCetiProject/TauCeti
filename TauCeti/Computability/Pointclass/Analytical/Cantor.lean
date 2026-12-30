/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TypeTwo.Cantor
import TauCeti.Data.List.Sections

/-!
# Collapse of the Cantor-space normal form to `Π⁰₁`

Replacing the Baire-space witness `x : ℕ → ℕ` in the Kleene normal form for `Σ¹₁` by a
Cantor-space witness `Z : Set ℕ` collapses the class to lightface `Π⁰₁`:
`IsSigma11Cantor p ↔ ArithmeticalHierarchy.IsPi ∅ 1 p`.

For a fixed program `c` and input `n`, the set of sets `Z ⊆ ℕ` on which `c` halts against
`Z.oracle` is open in Cantor space `ℕ → Bool` by the use principle. By compactness of Cantor
space, `c` halts against every `Z` exactly when at some level `m`, every binary word of length
`m` causes `c` to halt at fuel `m`. That test is primitive recursive, so universal halting is
`Σ⁰₁` and its negation (existence of a diverging `Z`) is `Π⁰₁`. Conversely, a `Π⁰₁` predicate is
expressed by a program ignoring its oracle.

## Main definitions

* `TauCeti.IsSigma11Cantor`: the Kleene normal form with witnesses in `Set ℕ` (Cantor space).

## Main results

* `TauCeti.isSigma11Cantor_nat_iff`: on `ℕ`, `IsSigma11Cantor` uses the input directly.
* `TauCeti.isSigma11Cantor_iff`: **the compactness collapse**,
  `IsSigma11Cantor p ↔ ArithmeticalHierarchy.IsPi ∅ 1 p`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter III.1.
-/

public section

open Encodable TauCeti.Oracle.Single

namespace TauCeti

/-- The Kleene normal form with witnesses in Cantor space `Set ℕ`. Unlike `TauCeti.IsSigma11`,
this class collapses to lightface `Π⁰₁` by compactness (`TauCeti.isSigma11Cantor_iff`). -/
def IsSigma11Cantor {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ c : Code, ∀ a, p a ↔ ∃ Z : Set ℕ, ¬ (Code.eval Z.oracle c (encode a)).Dom

/-- Defining characterization of `TauCeti.IsSigma11Cantor`. -/
theorem isSigma11Cantor_iff_exists_code {α : Type*} [Primcodable α] {p : α → Prop} :
    IsSigma11Cantor p ↔
      ∃ c : Code, ∀ a, p a ↔ ∃ Z : Set ℕ, ¬ (Code.eval Z.oracle c (encode a)).Dom :=
  Iff.rfl

/-- On `ℕ`, `IsSigma11Cantor` uses the natural-number input directly. -/
theorem isSigma11Cantor_nat_iff {p : ℕ → Prop} :
    IsSigma11Cantor p ↔
      ∃ c : Code, ∀ n, p n ↔ ∃ Z : Set ℕ, ¬ (Code.eval Z.oracle c n).Dom := by
  simp [IsSigma11Cantor]

/-- Every binary word of length `m` makes `c` halt on `n` at fuel `m`. -/
private def cantorCovered (c : Code) (n m : ℕ) : Bool :=
  (List.allBoolLists m).all fun w => (Code.evaln (Code.bitAnswers w) m c n).isSome

private theorem primrec_cantorCovered (c : Code) :
    Primrec fun q : ℕ × ℕ => cantorCovered c q.1 q.2 :=
  Primrec.list_all (Primrec.list_allBoolLists.comp Primrec.snd)
    (Primrec.option_isSome.comp (Code.primrec_evaln_bitAnswers.comp
      (Primrec.snd.pair ((Primrec.snd.comp Primrec.fst).pair
        ((Primrec.const c).pair (Primrec.fst.comp Primrec.fst)))))).to₂

/-- Soundness of the finite cover test: if every length-`m` word halts at fuel `m`, then `c`
halts against every set oracle. -/
private theorem forall_dom_of_cantorCovered {c : Code} {n m : ℕ}
    (h : cantorCovered c n m = true) : ∀ Z : Set ℕ, (Code.eval Z.oracle c n).Dom := by
  classical
  intro Z
  let w : List Bool := (List.range m).map fun i => decide (i ∈ Z)
  have hw : w ∈ List.allBoolLists m := List.mem_allBoolLists.2 (by simp [w])
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 h w hw)
  exact Part.dom_iff_mem.2
    ⟨d.output, Code.mem_eval_oracle_of_evaln_bitAnswers (Set.extendsBits_map_range Z m) hd⟩

/-- Completeness of the finite cover test by compactness of Cantor space `ℕ → Bool`. -/
private theorem exists_cantorCovered_of_forall_dom {c : Code} {n : ℕ}
    (h : ∀ Z : Set ℕ, (Code.eval Z.oracle c n).Dom) : ∃ m, cantorCovered c n m = true := by
  obtain ⟨m, hm⟩ := TypeTwo.exists_forall_mem_allBoolLists_isSome_evaln
    (O := TypeTwo.toBaire)
    (σ := fun _ w => Code.bitAnswers w)
    (fun x => by
      let Z : Set ℕ := {i | x i = true}
      have hO : Z.oracle = (TypeTwo.toBaire x : ℕ →. ℕ) := funext fun z => by
        rw [Set.oracle_apply, PFun.coe_val, TypeTwo.toBaire_apply]
        cases hx : x z <;> simp [Z, hx]
      rw [← hO]
      exact h Z)
    (fun {_ k w x} hlen hkm hx z hzk => by
      have hzw : z < w.length := hlen ▸ lt_of_lt_of_le hzk hkm
      rw [Code.bitAnswers_of_lt hzw, TypeTwo.toBaire_apply, ← hx z hzk]
      simp [List.getD_eq_getElem?_getD, hzw])
  exact ⟨m, List.all_eq_true.2 hm⟩

/-- **The compactness collapse.** A predicate admits a Kleene normal form with witnesses in
Cantor space `Set ℕ` if and only if it is lightface `Π⁰₁`. -/
theorem isSigma11Cantor_iff {α : Type*} [Primcodable α] (p : α → Prop) :
    IsSigma11Cantor p ↔ ArithmeticalHierarchy.IsPi ∅ 1 p := by
  constructor
  · rintro ⟨c, hc⟩
    rw [← ArithmeticalHierarchy.isSigma_not_iff]
    have hneg : ∀ a, ¬ p a ↔ ∃ m, cantorCovered c (encode a) m = true := fun a => by
      rw [hc a, not_exists]
      simp only [not_not]
      exact ⟨exists_cantorCovered_of_forall_dom, fun ⟨m, hm⟩ => forall_dom_of_cantorCovered hm⟩
    exact ArithmeticalHierarchy.isSigma_one_iff.2
      ⟨fun q => cantorCovered c (encode q.1) q.2,
        ((primrec_cantorCovered c).comp
          ((Primrec.encode.comp Primrec.fst).pair Primrec.snd)).computableIn, hneg⟩
  · intro hp
    obtain ⟨c, hc⟩ := ArithmeticalHierarchy.isSigma_one_iff_exists_code.1
      (ArithmeticalHierarchy.isSigma_not_iff.2 hp)
    refine ⟨c.subst .zero, fun a => ?_⟩
    have hval : ∀ Z : Set ℕ, Code.eval Z.oracle (c.subst .zero) (encode a) =
        Code.eval (∅ : Set ℕ).oracle c (encode a) := fun Z => by
      rw [Code.eval_subst, Set.oracle_empty]
      congr 1
      funext k
      exact Code.eval_zero k
    constructor
    · intro ha
      exact ⟨∅, fun hdom => (hc a).2 (by rwa [hval ∅] at hdom) ha⟩
    · rintro ⟨Z, hZ⟩
      by_contra hna
      have hdom : (Code.eval (∅ : Set ℕ).oracle c (encode a)).Dom := (hc a).1 hna
      exact hZ (by rwa [hval Z])

end TauCeti
