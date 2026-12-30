/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Recursion
import Mathlib.Tactic.FinCases

/-!
# Absoluteness of well-foundedness in transitive models of ZF

For a set `r` of ordered pairs in a transitive class `M` satisfying ZF, the formula
`FirstOrder.Language.set.isWellFoundedFormula` asserts that every nonempty subset of the field of
`r` has an `r`-minimal element. This file proves that satisfaction of this formula in `M` is
equivalent to well-foundedness of the relation `fun a b ↦ ZFSet.pair a b ∈ r` in the universe of
sets (`ZFClass.IsTransitive.realize_isWellFoundedFormula`).

The converse direction is immediate. For the forward direction, transfinite `∈`-recursion inside
`M` (`ZFClass.IsTransitive.existsUnique_fun_of_recursion`) constructs the cumulative rank filtration
`A` of `r` indexed by ordinals in `M`: a member `t` of the field of `r` enters `A(α)` once all its
`r`-predecessors have entered `A(β)` for some `β ∈ α`. By Replacement, the least ordinals at which
elements of the field enter `A` are bounded by an ordinal `γ ∈ M`. If any element of the field lay
outside `A(γ)`, internal well-foundedness would yield an `r`-minimal one, which would then enter
`A(γ ∪ {γ})` and hence `A(γ)`, a contradiction. Thus every element of the field belongs to `A(γ)`
and is accessible by ordinal induction.

## Main declarations

* `FirstOrder.Language.set.isWellFoundedFormula`: the first-order formula asserting
  well-foundedness of a set of ordered pairs.
* `ZFClass.IsTransitive.realize_isWellFoundedFormula_iff_forall`: its semantic reading in any
  transitive class.
* `ZFClass.IsTransitive.realize_isWellFoundedFormula`: absoluteness of well-foundedness for
  transitive classes satisfying ZF.
* `ZFSet.realize_isWellFoundedFormula`: its reading in the universe of sets.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13
  (absoluteness of well-foundedness).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4.
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula

namespace FirstOrder.Language.set

/-- The formula asserting that a set of ordered pairs `r` (variable `0`) is well-founded: every
nonempty subset of its field has an `r`-minimal element. -/
def isWellFoundedFormula : Language.set.Formula (Fin 1) :=
  ∀' ((∃' mem.boundedFormula₂ &1 &0) ⟹
    ((∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl 0] pairMemFormula ⊔
        BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 1, Sum.inl 0] pairMemFormula)).allMem
      &0) ⟹
    ((∼(((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 1, Sum.inl 0]
        pairMemFormula).not).allMem &0)).allMem &0).not)

end FirstOrder.Language.set

namespace ZFClass

variable {M : ZFClass.{u}}

private theorem snoc_fin2_zero {α : Sort*} (p : Fin 1 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (0 : Fin 2) = p 0 := rfl

private theorem snoc_fin2_one {α : Sort*} (p : Fin 1 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (1 : Fin 2) = x := by simp [Fin.snoc]

private theorem snoc_fin3_zero {α : Sort*} (p : Fin 2 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (0 : Fin 3) = p 0 := rfl

private theorem snoc_fin3_one {α : Sort*} (p : Fin 2 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (1 : Fin 3) = p 1 := by simp [Fin.snoc]

private theorem snoc_fin3_two {α : Sort*} (p : Fin 2 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (2 : Fin 3) = x := by simp [Fin.snoc]

private theorem snoc_fin4_one {α : Sort*} (p : Fin 3 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (1 : Fin 4) = p 1 := by simp [Fin.snoc]

private theorem snoc_fin4_two {α : Sort*} (p : Fin 3 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (2 : Fin 4) = p 2 := by
  simp only [Fin.snoc, Fin.val_two, dite_eq_left (show (2 : ℕ) < 3 by decide)]
  exact congrArg p (Fin.ext rfl)

private theorem snoc_fin4_three {α : Sort*} (p : Fin 3 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x (3 : Fin 4) = x := by simp [Fin.snoc]

/-- In any transitive class `M`, `set.isWellFoundedFormula` holds at `r` when every nonempty set
`s ∈ M` contained in the field of `r` has an `r`-minimal element. -/
theorem IsTransitive.realize_isWellFoundedFormula_iff_forall (hM : M.IsTransitive) (r : M) :
    set.isWellFoundedFormula.Realize ![r] ↔
      ∀ s ∈ M, s.Nonempty →
        (∀ a ∈ s, ∃ b : ZFSet.{u},
          ZFSet.pair a b ∈ (r : ZFSet.{u}) ∨ ZFSet.pair b a ∈ (r : ZFSet.{u})) →
        ∃ m ∈ s, ∀ a ∈ s, ZFSet.pair a m ∉ (r : ZFSet.{u}) := by
  have hpair_mem {a b : ZFSet.{u}}
      (h : ZFSet.pair a b ∈ (r : ZFSet.{u}) ∨ ZFSet.pair b a ∈ (r : ZFSet.{u})) : b ∈ M :=
    h.elim (fun h ↦ hM.mem_of_pair_mem_right (hM.mem_trans h r.prop))
      (fun h ↦ hM.mem_of_pair_mem_left (hM.mem_trans h r.prop))
  rw [set.isWellFoundedFormula, Formula.Realize]
  simp only [realize_not, realize_all, realize_imp, realize_ex, realize_allMem, realize_sup,
    realize_rel₂, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one, snoc_fin3_one,
    snoc_fin3_two]
  push Not
  constructor
  · intro h s hs hne hsub
    obtain ⟨m, hm, hmin⟩ := h ⟨s, hs⟩
      (let ⟨a, ha⟩ := hne; ⟨⟨a, hM.mem_trans ha hs⟩, ha⟩)
      (fun a ha ↦ let ⟨b, hb⟩ := hsub a ha; ⟨⟨b, hpair_mem hb⟩, hb⟩)
    exact ⟨m.val, hm, fun a ha ham ↦ hmin ⟨a, hM.mem_trans ha hs⟩ ha ham⟩
  · intro h s hne hsub
    obtain ⟨a, ha⟩ := hne
    obtain ⟨m, hm, hmmin⟩ := h s s.prop ⟨a, ha⟩ fun x hx ↦
      let ⟨b, hb⟩ := hsub ⟨x, hM.mem_trans hx s.prop⟩ hx; ⟨b, hb⟩
    exact ⟨⟨m, hM.mem_trans hm s.prop⟩, hm, fun x hx hxm ↦ hmmin x hx hxm⟩

private def wfLevelStepFormula : Language.set.Formula (Fin 1 ⊕ Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 2))) ⇔
    ((∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl 0)]
          set.pairMemFormula ⊔
        BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl (Sum.inl 0)]
          set.pairMemFormula)) ⊓
     ∀' (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl (Sum.inl 0)]
          set.pairMemFormula ⟹
        (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 3, Sum.inl (Sum.inr 1)]
          set.pairMemFormula ⊓ mem.boundedFormula₂ &1 &3)).exMem
          (Term.var (Sum.inl (Sum.inr 0))))))

private def wfMemAFormula : Language.set.Formula (Fin 1 ⊕ Fin 2) :=
  ∃' (BoundedFormula.relabel (k := 0)
      (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inl (Sum.inr 0), Sum.inr 0])
      wfLevelStepFormula.recursion ⊓
    mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 1))) &0)

private def wfLeastFormula : Language.set.Formula (Fin 1 ⊕ Fin 2) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 1)] set.isOrdinalFormula ⊓
    BoundedFormula.relabel (k := 0)
      (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 0)])
      wfMemAFormula ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isOrdinalFormula ⟹
      (BoundedFormula.relabel (k := 0)
        (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inr 0, Sum.inl (Sum.inr 0)])
        wfMemAFormula).not).allMem (Term.var (Sum.inl (Sum.inr 1)))) ⊔
  (∀' (BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isOrdinalFormula ⟹
      (BoundedFormula.relabel (k := 0)
        (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inr 0, Sum.inl (Sum.inr 0)])
        wfMemAFormula).not) ⊓
    ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 1)))).not)

private def relField (r : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.sUnion (ZFSet.sUnion r)).sep fun t ↦
    ∃ u : ZFSet.{u}, ZFSet.pair t u ∈ r ∨ ZFSet.pair u t ∈ r

private theorem IsTransitive.relField_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (r : M) :
    relField r ∈ M := by
  let ψ : Language.set.Formula (Unit ⊕ Fin 1) :=
    ∃' (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl ())]
        set.pairMemFormula ⊔
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl ())]
        set.pairMemFormula)
  refine hM.sep_mem_of_formula ψ (fun _ ↦ r) (hM.sUnion_mem (hM.sUnion_mem r.prop)) fun t _ ↦ ?_
  rw [Formula.Realize]
  simp only [ψ, realize_ex, realize_sup, Formula.boundedFormula_realize_relabel,
    hM.realize_pairMemFormula, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Sum.elim_inl, Sum.elim_inr, Subtype.exists]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦
    ⟨u, hu.elim (fun h ↦ hM.mem_of_pair_mem_right (hM.mem_trans h r.prop))
      (fun h ↦ hM.mem_of_pair_mem_left (hM.mem_trans h r.prop)), hu⟩⟩

private theorem IsTransitive.realize_wfLevelStepFormula (hM : M.IsTransitive) (r x f y : M) :
    wfLevelStepFormula.Realize (Sum.elim ![r] ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
        ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
          ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u},
            ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S := by
  have hmem_r {a b : ZFSet.{u}}
      (h : ZFSet.pair a b ∈ (r : ZFSet.{u}) ∨ ZFSet.pair b a ∈ (r : ZFSet.{u})) :
      a ∈ M ∧ b ∈ M :=
    h.elim (fun h ↦ ⟨hM.mem_of_pair_mem_left (hM.mem_trans h r.prop),
        hM.mem_of_pair_mem_right (hM.mem_trans h r.prop)⟩)
      (fun h ↦ ⟨hM.mem_of_pair_mem_right (hM.mem_trans h r.prop),
        hM.mem_of_pair_mem_left (hM.mem_trans h r.prop)⟩)
  have hex_x {p : ZFSet.{u} → Prop} :
      (∃ w, ∃ _ : w ∈ M, w ∈ (x : ZFSet.{u}) ∧ p w) ↔ ∃ w ∈ (x : ZFSet.{u}), p w :=
    ⟨fun ⟨w, _, hw, hp⟩ ↦ ⟨w, hw, hp⟩, fun ⟨w, hw, hp⟩ ↦ ⟨w, hM.mem_trans hw x.prop, hw, hp⟩⟩
  have hex_f {w} {p : ZFSet.{u} → Prop} :
      (∃ S, ∃ _ : S ∈ M, ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ p S) ↔
      ∃ S : ZFSet.{u}, ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ p S :=
    ⟨fun ⟨S, _, hS, hp⟩ ↦ ⟨S, hS, hp⟩,
      fun ⟨S, hS, hp⟩ ↦ ⟨S, hM.mem_of_pair_mem_right (hM.mem_trans hS f.prop), hS, hp⟩⟩
  rw [wfLevelStepFormula, Formula.Realize]
  simp only [realize_all, BoundedFormula.realize_iff, realize_inf, realize_ex, realize_sup,
    realize_imp, realize_exMem, realize_rel₂, relMap_mem, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one,
    snoc_fin3_one, snoc_fin3_two, snoc_fin4_one, snoc_fin4_two, snoc_fin4_three,
    Subtype.exists, Subtype.forall, hex_x, hex_f]
  have hrhs (t : ZFSet.{u}) :
      ((∃ u, ∃ _ : u ∈ M, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
        ∀ z ∈ M, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
          ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u}, ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S) ↔
      ((∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
        ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
          ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u}, ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S) :=
    and_congr ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (hmem_r hu).2, hu⟩⟩
      ⟨fun h z hz ↦ h z (hmem_r (.inl hz)).1 hz, fun h z _ hz ↦ h z hz⟩
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ (h t).trans (hrhs t).symm⟩
  by_cases ht : t ∈ M
  · exact (h t ht).trans (hrhs t)
  · exact ⟨fun hty ↦ (ht (hM.mem_trans hty y.prop)).elim,
      fun ⟨⟨_, hu⟩, _⟩ ↦ (ht (hmem_r hu).1).elim⟩

private theorem IsTransitive.wfLevelStepFormula_existsUnique (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (r x f : M) :
    ∃! y : M, wfLevelStepFormula.Realize (Sum.elim ![r] ![x, f, y]) := by
  let p (t : ZFSet.{u}) : Prop :=
    (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
    ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
      ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u}, ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S
  have hpF {t : ZFSet.{u}} (ht : p t) : t ∈ relField r :=
    let ⟨⟨_, hu⟩, _⟩ := ht
    ZFSet.mem_sep.2 ⟨hu.elim ZFSet.mem_sUnion_sUnion_of_pair_mem_left
      ZFSet.mem_sUnion_sUnion_of_pair_mem_right, _, hu⟩
  have hyM : (relField r).sep p ∈ M := by
    let ψ : Language.set.Formula (Fin 3 ⊕ Fin 1) :=
      (∃' (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl 0)]
            set.pairMemFormula ⊔
          BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 0)]
            set.pairMemFormula)) ⊓
      ∀' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 0)]
            set.pairMemFormula ⟹
          (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl (Sum.inl 2)]
            set.pairMemFormula ⊓ mem.boundedFormula₂ &0 &2)).exMem
            (Term.var (Sum.inl (Sum.inl 1))))
    refine hM.sep_mem_of_formula ψ ![r, x, f] (hM.relField_mem r) fun t _ ↦ ?_
    rw [Formula.Realize]
    simp only [ψ, p, realize_inf, realize_ex, realize_sup, realize_all, realize_imp, realize_exMem,
      realize_rel₂, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one, snoc_fin3_zero,
      snoc_fin3_one, snoc_fin3_two, Subtype.exists, Subtype.forall]
    refine and_congr
      ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦
        ⟨u, hu.elim (fun h ↦ hM.mem_of_pair_mem_right (hM.mem_trans h r.prop))
          (fun h ↦ hM.mem_of_pair_mem_left (hM.mem_trans h r.prop)), hu⟩⟩
      ⟨fun h z hz ↦ ?_, fun h z _ hz ↦ ?_⟩
    · obtain ⟨w, _, hw, S, _, hS, hzS⟩ := h z (hM.mem_of_pair_mem_left (hM.mem_trans hz r.prop)) hz
      exact ⟨w, hw, S, hS, hzS⟩
    · obtain ⟨w, hw, S, hS, hzS⟩ := h z hz
      exact ⟨w, hM.mem_trans hw x.prop, hw, S,
        hM.mem_of_pair_mem_right (hM.mem_trans hS f.prop), hS, hzS⟩
  refine ⟨⟨(relField r).sep p, hyM⟩, (hM.realize_wfLevelStepFormula r x f _).2 fun t ↦
    ZFSet.mem_sep.trans (and_iff_right_of_imp hpF), fun y' hy' ↦ Subtype.ext (ZFSet.ext fun t ↦ ?_)⟩
  rw [(hM.realize_wfLevelStepFormula r x f y').1 hy' t, ZFSet.mem_sep, and_iff_right_of_imp hpF]

private theorem realize_wfMemAFormula {r : M} {A : M → M}
    (hArec : ∀ x y : M, wfLevelStepFormula.recursion.Realize (Sum.elim ![r] ![x, y]) ↔ y = A x)
    (a t : M) :
    wfMemAFormula.Realize (Sum.elim ![r] ![a, t]) ↔ (t : ZFSet.{u}) ∈ (A a : ZFSet.{u}) := by
  rw [wfMemAFormula, Formula.Realize]
  simp only [realize_ex, realize_inf, realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, relMap_mem, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero]
  constructor
  · rintro ⟨S, hS, htS⟩
    have hS' : S = A a := (hArec a S).1 (by
      convert hS using 1; ext x; rcases x with i | j
      · fin_cases i; rfl
      · fin_cases j <;> simp)
    exact hS' ▸ htS
  · intro ht
    refine ⟨A a, ?_, ht⟩
    convert (hArec a (A a)).2 rfl using 1; ext x; rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> simp

private theorem existsUnique_least_wfLevel {A : M → M} {t : ZFSet.{u}}
    (h : ∃ a : ZFSet.{u}, ∃ ha : a ∈ M, a.IsOrdinal ∧ t ∈ (A ⟨a, ha⟩ : ZFSet.{u})) :
    ∃! a : ZFSet.{u}, ∃ ha : a ∈ M, a.IsOrdinal ∧ t ∈ (A ⟨a, ha⟩ : ZFSet.{u}) ∧
      ∀ b : ZFSet.{u}, ∀ hb : b ∈ M, b.IsOrdinal → b ∈ a → t ∉ (A ⟨b, hb⟩ : ZFSet.{u}) := by
  obtain ⟨a, ha, haO, hta⟩ := h
  obtain ⟨α, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.1 haO
  obtain ⟨β₀, ⟨hβ₀, htβ₀⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
    {β : Ordinal.{u} | ∃ hβ : β.toZFSet ∈ M, t ∈ (A ⟨β.toZFSet, hβ⟩ : ZFSet.{u})} ⟨α, ha, hta⟩
  refine ⟨β₀.toZFSet, ⟨hβ₀, ZFSet.isOrdinal_toZFSet β₀, htβ₀, fun b hb hbO hbβ htb ↦ ?_⟩,
    fun a' ⟨ha', ha'O, hta', hmin'⟩ ↦ ?_⟩
  · obtain ⟨β', rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.1 hbO
    exact hmin β' ⟨hb, htb⟩ (Ordinal.toZFSet_mem_toZFSet_iff.1 hbβ)
  · obtain ⟨α', rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.1 ha'O
    rcases lt_trichotomy α' β₀ with hlt | rfl | hgt
    · exact (hmin α' ⟨ha', hta'⟩ hlt).elim
    · rfl
    · exact (hmin' β₀.toZFSet hβ₀ (ZFSet.isOrdinal_toZFSet β₀)
        (Ordinal.toZFSet_mem_toZFSet_iff.2 hgt) htβ₀).elim

private theorem IsTransitive.realize_wfLeastFormula (hM : M.IsTransitive)
    {r : M} {A : M → M}
    (hArec : ∀ x y : M, wfLevelStepFormula.recursion.Realize (Sum.elim ![r] ![x, y]) ↔ y = A x)
    (t a : M) :
    wfLeastFormula.Realize (Sum.elim ![r] ![t, a]) ↔
      (∃ ha : (a : ZFSet.{u}) ∈ M, (a : ZFSet.{u}).IsOrdinal ∧
          (t : ZFSet.{u}) ∈ (A ⟨a, ha⟩ : ZFSet.{u}) ∧
          ∀ b : ZFSet.{u}, ∀ hb : b ∈ M, b.IsOrdinal → b ∈ (a : ZFSet.{u}) →
            (t : ZFSet.{u}) ∉ (A ⟨b, hb⟩ : ZFSet.{u})) ∨
        ((¬∃ b : ZFSet.{u}, ∃ hb : b ∈ M, b.IsOrdinal ∧
            (t : ZFSet.{u}) ∈ (A ⟨b, hb⟩ : ZFSet.{u})) ∧
          (a : ZFSet.{u}) = ∅) := by
  have hrelabel (b : M) :
      wfMemAFormula.Realize (Sum.elim ![r] ![b, t]) ↔ (t : ZFSet.{u}) ∈ (A b : ZFSet.{u}) :=
    realize_wfMemAFormula hArec b t
  have harg (b : M) :
      (fun x ↦ Sum.elim (Sum.elim ![r] ![t, a]) (fun _ : Fin 1 ↦ b)
        (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inr 0, Sum.inl (Sum.inr 0)] x)) =
      Sum.elim ![r] ![b, t] := by
    funext x; rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl
  have harg_a :
      (fun x ↦ Sum.elim (Sum.elim ![r] ![t, a]) (default : Fin 0 → M)
        (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 0)] x)) =
      Sum.elim ![r] ![a, t] := by
    funext x; rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl
  rw [wfLeastFormula, Formula.Realize]
  simp only [realize_sup, realize_inf, realize_all, realize_imp, realize_not,
    realize_allMem, realize_rel₂, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_isOrdinalFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero, Subtype.forall, harg, harg_a,
    hrelabel]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨⟨haO, hta⟩, hmin⟩ ↦ ⟨a.prop, haO, hta, fun b hb hbO hba ↦ hmin b hb hba hbO⟩,
      fun ⟨_, haO, hta, hmin⟩ ↦ ⟨⟨haO, hta⟩, fun b hb hba hbO ↦ hmin b hb hbO hba⟩⟩
  · exact ⟨fun ⟨hnone, hemp⟩ ↦ ⟨fun ⟨b, hb, hbO, htb⟩ ↦ hnone b hb hbO htb,
        (ZFSet.eq_empty a.val).2 fun z hz ↦ hemp z (hM.mem_trans hz a.prop) hz⟩,
      fun ⟨hnone, hemp⟩ ↦ ⟨fun b hb hbO htb ↦ hnone ⟨b, hb, hbO, htb⟩,
        fun z _ hz ↦ ZFSet.notMem_empty z (hemp ▸ hz)⟩⟩

private theorem IsTransitive.wfLeast_range_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {r : M} {A : M → M}
    (hArec : ∀ x y : M, wfLevelStepFormula.recursion.Realize (Sum.elim ![r] ![x, y]) ↔ y = A x) :
    ∃ G : ZFSet.{u} → ZFSet.{u}, (ZFSet.range fun t : relField r ↦ G t.val) ∈ M ∧
      (∀ t, G t ∈ M ∧ (G t).IsOrdinal) ∧
      ∀ t, (∃ a : ZFSet.{u}, ∃ ha : a ∈ M, a.IsOrdinal ∧ t ∈ (A ⟨a, ha⟩ : ZFSet.{u})) →
        ∃ hG : G t ∈ M, t ∈ (A ⟨G t, hG⟩ : ZFSet.{u}) := by
  classical
  let G : ZFSet.{u} → ZFSet.{u} := fun t ↦
    if h : ∃ a : ZFSet.{u}, ∃ ha : a ∈ M, a.IsOrdinal ∧ t ∈ (A ⟨a, ha⟩ : ZFSet.{u})
    then (existsUnique_least_wfLevel h).choose else ∅
  have hGprop (t : ZFSet.{u}) : G t ∈ M ∧ (G t).IsOrdinal := by
    by_cases h : ∃ a : ZFSet.{u}, ∃ ha : a ∈ M, a.IsOrdinal ∧ t ∈ (A ⟨a, ha⟩ : ZFSet.{u})
    · simp only [G, dite_eq_left h]
      exact ⟨(existsUnique_least_wfLevel h).choose_spec.1.1,
        (existsUnique_least_wfLevel h).choose_spec.1.2.1⟩
    · simp only [G, dite_eq_right h]; exact ⟨hM.empty_mem_of_model_zf, ZFSet.isOrdinal_empty⟩
  have hBM : (ZFSet.range fun t : relField r ↦ G t.val) ∈ M := by
    refine hM.range_mem_of_formula wfLeastFormula ![r] (hM.relField_mem r) (fun t _ ↦ (hGprop t).1)
      fun t a _ ↦ ?_
    rw [hM.realize_wfLeastFormula hArec t a]
    by_cases h : ∃ b : ZFSet.{u}, ∃ hb : b ∈ M, b.IsOrdinal ∧
        (t : ZFSet.{u}) ∈ (A ⟨b, hb⟩ : ZFSet.{u})
    · simp only [G, dite_eq_left h, not_not.2 h, false_and, or_false]
      exact ⟨fun ha ↦ (existsUnique_least_wfLevel h).unique ha
          (existsUnique_least_wfLevel h).choose_spec.1,
        fun he ↦ he ▸ (existsUnique_least_wfLevel h).choose_spec.1⟩
    · simp only [G, dite_eq_right h, h, not_false_eq_true, true_and]
      exact ⟨fun ha ↦ ha.elim (fun ⟨haM, haO, hta, _⟩ ↦ (h ⟨a, haM, haO, hta⟩).elim) id, .inr⟩
  refine ⟨G, hBM, hGprop, fun t h ↦ ⟨(hGprop t).1, ?_⟩⟩
  have := (existsUnique_least_wfLevel h).choose_spec.1.2.2.1
  simpa only [G, dite_eq_left h] using this

private theorem acc_of_mem_wfLevel (hM : M.IsTransitive) {r : M} {A : M → M}
    (hAmem : ∀ (x : M) (t : ZFSet.{u}), t ∈ (A x : ZFSet.{u}) ↔
      (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
      ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
        ∃ w : ZFSet.{u}, ∃ hw : w ∈ (x : ZFSet.{u}),
          z ∈ (A ⟨w, hM.mem_trans hw x.prop⟩ : ZFSet.{u}))
    (α : Ordinal.{u}) (hα : α.toZFSet ∈ M) :
    ∀ t ∈ (A ⟨α.toZFSet, hα⟩ : ZFSet.{u}),
      Acc (fun a b : ZFSet.{u} ↦ ZFSet.pair a b ∈ (r : ZFSet.{u})) t := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro t ht
    refine Acc.intro t fun z hzt ↦ ?_
    obtain ⟨w, hw, hzw⟩ := ((hAmem ⟨α.toZFSet, hα⟩ t).1 ht).2 z hzt
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hw
    exact ih β hβ (hM.mem_trans hw hα) z hzw

private theorem IsTransitive.relField_subset_wfLevel (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {r : M} {A : M → M}
    (hArec : ∀ x y : M, wfLevelStepFormula.recursion.Realize (Sum.elim ![r] ![x, y]) ↔ y = A x)
    (hAmem : ∀ (x : M) (t : ZFSet.{u}), t ∈ (A x : ZFSet.{u}) ↔
      (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
      ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
        ∃ w : ZFSet.{u}, ∃ hw : w ∈ (x : ZFSet.{u}),
          z ∈ (A ⟨w, hM.mem_trans hw x.prop⟩ : ZFSet.{u}))
    (hwfM : ∀ s ∈ M, s.Nonempty →
      (∀ a ∈ s, ∃ b : ZFSet.{u},
        ZFSet.pair a b ∈ (r : ZFSet.{u}) ∨ ZFSet.pair b a ∈ (r : ZFSet.{u})) →
      ∃ m ∈ s, ∀ a ∈ s, ZFSet.pair a m ∉ (r : ZFSet.{u})) :
    ∃ γ : ZFSet.{u}, ∃ hγM : γ ∈ M, γ.IsOrdinal ∧ relField r ⊆ (A ⟨γ, hγM⟩ : ZFSet.{u}) := by
  have hmono {a b : M} (hab : (a : ZFSet.{u}) ⊆ (b : ZFSet.{u})) :
      (A a : ZFSet.{u}) ⊆ (A b : ZFSet.{u}) := fun t ht ↦
    let ⟨hfield, hall⟩ := (hAmem a t).1 ht
    (hAmem b t).2 ⟨hfield, fun z hz ↦ let ⟨w, hw, hzw⟩ := hall z hz; ⟨w, hab hw, hzw⟩⟩
  obtain ⟨G, hBM, hGprop, hGmem⟩ := hM.wfLeast_range_mem hArec
  let γ : ZFSet.{u} := ZFSet.sUnion (ZFSet.range fun t : relField r ↦ G t.val)
  have hγM : γ ∈ M := hM.sUnion_mem hBM
  have hγO : γ.IsOrdinal := ZFSet.isOrdinal_sUnion fun _ ha ↦
    let ⟨⟨t, _⟩, ht⟩ := ZFSet.mem_range.1 ha; ht ▸ (hGprop t).2
  refine ⟨γ, hγM, hγO, ?_⟩
  have hSM : (relField r).sep (· ∉ (A ⟨γ, hγM⟩ : ZFSet.{u})) ∈ M :=
    hM.sep_mem_of_formula
      ((BoundedFormula.relabel (k := 0)
        (Sum.elim ![Sum.inl (Sum.inl 0)] ![Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 0)])
        wfMemAFormula).not)
      ![r, ⟨γ, hγM⟩] (hM.relField_mem r) fun t _ ↦ by
      rw [Formula.Realize]
      simp only [realize_not, Formula.boundedFormula_realize_relabel]
      exact not_congr ((Iff.of_eq (congrArg (wfMemAFormula.Realize ·)
        (by funext x; rcases x with i | j
            · fin_cases i; rfl
            · fin_cases j <;> simp))).trans
        (realize_wfMemAFormula hArec ⟨γ, hγM⟩ t))
  by_contra hnot
  rw [ZFSet.subset_def] at hnot
  push Not at hnot
  obtain ⟨t, ht, hnt⟩ := hnot
  obtain ⟨m, hmS, hmmin⟩ := hwfM _ hSM ⟨t, ZFSet.mem_sep.2 ⟨ht, hnt⟩⟩
    fun a ha ↦ (ZFSet.mem_sep.1 (ZFSet.mem_sep.1 ha).1).2
  have hm_succ : m ∈ (A ⟨insert γ γ, hM.insert_mem hγM hγM⟩ : ZFSet.{u}) :=
    (hAmem _ m).2 ⟨(ZFSet.mem_sep.1 (ZFSet.mem_sep.1 hmS).1).2, fun z hzm ↦
      ⟨γ, ZFSet.mem_insert γ γ, by
        by_contra hzn
        exact hmmin z (ZFSet.mem_sep.2 ⟨ZFSet.mem_sep.2
          ⟨ZFSet.mem_sUnion_sUnion_of_pair_mem_left hzm, m, .inl hzm⟩, hzn⟩) hzm⟩⟩
  obtain ⟨_, hGm_in⟩ := hGmem m ⟨insert γ γ, hM.insert_mem hγM hγM,
    ZFSet.isOrdinal_succ hγO, hm_succ⟩
  have hGm_sub : G m ⊆ γ := fun _ hz ↦
    ZFSet.mem_sUnion_of_mem hz (ZFSet.mem_range.2 ⟨⟨m, (ZFSet.mem_sep.1 hmS).1⟩, rfl⟩)
  exact (ZFSet.mem_sep.1 hmS).2 (hmono hGm_sub hGm_in)

/-- **Absoluteness of well-foundedness.** In a transitive class `M` satisfying ZF, a set `r ∈ M`
of ordered pairs satisfies `set.isWellFoundedFormula` in `M` exactly when the relation
`fun a b ↦ ZFSet.pair a b ∈ r` is well-founded in the universe. -/
theorem IsTransitive.realize_isWellFoundedFormula (hM : M.IsTransitive) [M ⊨ Theory.zf] (r : M) :
    set.isWellFoundedFormula.Realize ![r] ↔
      WellFounded fun a b : ZFSet.{u} ↦ ZFSet.pair a b ∈ (r : ZFSet.{u}) := by
  rw [hM.realize_isWellFoundedFormula_iff_forall]
  refine ⟨fun hwfM ↦ ?_, fun hwf s _ hne _ ↦
    let ⟨m, hm, hmin⟩ := hwf.has_min (s : Set ZFSet.{u}) hne
    ⟨m, hm, fun a ha hram ↦ hmin a ha hram⟩⟩
  obtain ⟨A, ⟨hA, hArec⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion wfLevelStepFormula ![r] (hM.wfLevelStepFormula_existsUnique r)
  have hAmem (x : M) (t : ZFSet.{u}) : t ∈ (A x : ZFSet.{u}) ↔
      (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
      ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
        ∃ w : ZFSet.{u}, ∃ hw : w ∈ (x : ZFSet.{u}),
          z ∈ (A ⟨w, hM.mem_trans hw x.prop⟩ : ZFSet.{u}) := by
    obtain ⟨_, hφ⟩ := hA x
    rw [(hM.realize_wfLevelStepFormula r x _ _).1 hφ t]
    simp only [ZFSet.mem_range, ZFSet.pair_inj, Subtype.exists]
    exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦
      ⟨fun ⟨w, hw, _, ⟨w', hw', he₁, he₂⟩, hzS⟩ ↦ by subst he₁; subst he₂; exact ⟨w', hw', hzS⟩,
        fun ⟨w, hw, hzS⟩ ↦ ⟨w, hw, _, ⟨w, hw, rfl, rfl⟩, hzS⟩⟩
  obtain ⟨γ, hγM, hγO, hfield_sub⟩ := hM.relField_subset_wfLevel hArec hAmem hwfM
  obtain ⟨αγ, hαγ⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.1 hγO
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ relField r
  · have hAeq : (A ⟨αγ.toZFSet, hαγ ▸ hγM⟩ : ZFSet.{u}) = (A ⟨γ, hγM⟩ : ZFSet.{u}) :=
      congrArg (fun z : M ↦ (A z : ZFSet.{u})) (Subtype.ext hαγ)
    exact acc_of_mem_wfLevel hM hAmem αγ (hαγ ▸ hγM) x (hAeq ▸ hfield_sub hx)
  · exact Acc.intro x fun z hzx ↦ (hx (ZFSet.mem_sep.2
      ⟨ZFSet.mem_sUnion_sUnion_of_pair_mem_right hzx, z, .inr hzx⟩)).elim

end ZFClass

namespace ZFSet

/-- In the universe of sets, `set.isWellFoundedFormula` holds at `r` exactly when
`fun a b ↦ ZFSet.pair a b ∈ r` is well-founded. -/
@[simp]
theorem realize_isWellFoundedFormula (r : ZFSet.{u}) :
    set.isWellFoundedFormula.Realize ![r] ↔ WellFounded fun a b : ZFSet.{u} ↦ pair a b ∈ r := by
  rw [ZFClass.realize_univ_iff]
  have h := ZFClass.isTransitive_univ.realize_isWellFoundedFormula
    (⟨r, Set.mem_univ _⟩ : (Set.univ : ZFClass.{u}))
  convert h using 1
  exact Iff.of_eq (congrArg _ (funext fun i ↦ by fin_cases i; rfl))

end ZFSet
