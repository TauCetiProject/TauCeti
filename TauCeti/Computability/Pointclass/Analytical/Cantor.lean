/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.Code
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Substitution.Basic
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
  (List.allBoolLists m).all fun w =>
    (Code.evaln (fun z => (w.map Bool.toNat)[z]?) m c n).isSome

private theorem primrec_cantorCovered (c : Code) :
    Primrec fun q : ℕ × ℕ => cantorCovered c q.1 q.2 :=
  Primrec.list_all (Primrec.list_allBoolLists.comp Primrec.snd)
    (Primrec.option_isSome.comp (Code.primrec_evaln_list.comp
      ((Primrec.list_map Primrec.snd (Primrec.bool_toNat.comp Primrec.snd).to₂).pair
        ((Primrec.snd.comp Primrec.fst).pair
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
  have hval : d.output ∈ Code.eval Z.oracle c n := by
    refine Code.evaln_sound hd fun z hz v hv => ?_
    have hzm : z < m := lt_of_lt_of_le hz (Code.evaln_use_le hd)
    simp only [w, List.getElem?_map, List.getElem?_range hzm, Option.map_some,
      Option.some_inj] at hv
    rw [Set.oracle_apply, Part.mem_some_iff, ← hv]
    by_cases hmem : z ∈ Z <;> simp [hmem]
  exact Part.dom_iff_mem.2 ⟨d.output, hval⟩

/-- Completeness of the finite cover test by compactness of Cantor space `ℕ → Bool`. -/
private theorem exists_cantorCovered_of_forall_dom {c : Code} {n : ℕ}
    (h : ∀ Z : Set ℕ, (Code.eval Z.oracle c n).Dom) : ∃ m, cantorCovered c n m = true := by
  have hrun (x : ℕ → Bool) :
      ∃ k d, Code.evaln (fun z => some (x z).toNat) k c n = some d := by
    let Z : Set ℕ := {i | x i = true}
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 (h Z)
    obtain ⟨k, d, hd, -⟩ := Code.exists_evaln_eq_some_of_mem_eval
      (σ := fun z => some (x z).toNat) (O := Z.oracle)
      (fun z y hy => by
        rw [Set.oracle_apply, Part.mem_some_iff] at hy
        rw [hy]
        cases hx : x z <;> simp [Z, hx]) hv
    exact ⟨k, d, hd⟩
  choose k d hd using hrun
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => PiNat.cylinder x (k x))
    (fun x => PiNat.isOpen_cylinder (fun _ => Bool) x (k x))
    fun y _ => Set.mem_iUnion.2 ⟨y, PiNat.self_mem_cylinder y _⟩
  refine ⟨t.sup k, List.all_eq_true.2 fun w hw => ?_⟩
  have hlen : w.length = t.sup k := List.mem_allBoolLists.1 hw
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ fun i => w.getD i false))
  have hkM : k x ≤ t.sup k := Finset.le_sup hxt
  have hrun' := Code.evaln_eq_some_of_eqOn (τ := fun z => (w.map Bool.toNat)[z]?)
    (hd x) fun z hz => by
    have hzk : z < k x := lt_of_lt_of_le hz (Code.evaln_use_le (hd x))
    have hzm : z < w.length := hlen ▸ lt_of_lt_of_le hzk hkM
    have hxy : w.getD z false = x z := PiNat.mem_cylinder_iff.1 hyx z hzk
    simp only [List.getElem?_map, List.getElem?_eq_getElem hzm, Option.map_some, Option.some_inj]
    have hget : w[z] = w.getD z false := by simp [List.getD_eq_getElem?_getD, hzm]
    rw [hget, hxy]
  exact Option.isSome_iff_exists.2 ⟨_, Code.evaln_mono hkM hrun'⟩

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
