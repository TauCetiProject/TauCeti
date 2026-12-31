/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Recursion
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Data.Fin.VecNotation
import TauCeti.ModelTheory.SetTheory.Absolute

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

/-- The formula asserting that `a` (variable `1`) belongs to the field of `r` (variable `0`). -/
private def memFieldFormula : Language.set.Formula (Fin 2) :=
  memDomFormula ⊔ memRanFormula

/-- The formula asserting that a set of ordered pairs `r` (variable `0`) is well-founded: every
nonempty subset of its field has an `r`-minimal element. -/
def isWellFoundedFormula : Language.set.Formula (Fin 1) :=
  ∀' ((∃' mem.boundedFormula₂ &1 &0) ⟹
    ((BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 1] memFieldFormula).allMem &0) ⟹
    ((∼(((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 1, Sum.inl 0]
        pairMemFormula).not).allMem &0)).allMem &0).not)

end FirstOrder.Language.set

namespace ZFClass

variable {M : ZFClass.{u}}

private theorem IsTransitive.realize_memFieldFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    set.memFieldFormula.Realize v ↔
      ∃ b : ZFSet.{u},
        ZFSet.pair (v 1 : ZFSet.{u}) b ∈ (v 0 : ZFSet.{u}) ∨
        ZFSet.pair b (v 1 : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) := by
  rw [set.memFieldFormula, Formula.realize_sup, hM.realize_memDomFormula, hM.realize_memRanFormula,
    ← exists_or]

/-- In any transitive class `M`, `set.isWellFoundedFormula` holds at `r` when every nonempty set
`s ∈ M` contained in the field of `r` has an `r`-minimal element. -/
theorem IsTransitive.realize_isWellFoundedFormula_iff_forall (hM : M.IsTransitive) (r : M) :
    set.isWellFoundedFormula.Realize ![r] ↔
      ∀ s ∈ M, s.Nonempty →
        (∀ a ∈ s, ∃ b : ZFSet.{u},
          ZFSet.pair a b ∈ (r : ZFSet.{u}) ∨ ZFSet.pair b a ∈ (r : ZFSet.{u})) →
        ∃ m ∈ s, ∀ a ∈ s, ZFSet.pair a m ∉ (r : ZFSet.{u}) := by
  rw [set.isWellFoundedFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [realize_not, realize_all, realize_imp, realize_ex, realize_allMem, realize_rel₂,
    relMap_mem, Term.realize_var, Formula.boundedFormula_realize_relabel,
    hM.realize_memFieldFormula, hM.realize_pairMemFormula, Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Sum.elim_inl, Sum.elim_inr, Matrix.comp_vec2, Matrix.comp_vec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Function.comp_apply]
  push Not
  constructor
  · intro h s hs hne hsub
    obtain ⟨m, hm, hmin⟩ := h ⟨s, hs⟩
      (let ⟨a, ha⟩ := hne; ⟨⟨a, hM.mem_trans ha hs⟩, ha⟩)
      fun a ha ↦ hsub a ha
    exact ⟨m.val, hm, fun a ha ham ↦ hmin ⟨a, hM.mem_trans ha hs⟩ ha ham⟩
  · intro h s hne hsub
    obtain ⟨a, ha⟩ := hne
    obtain ⟨m, hm, hmmin⟩ := h s s.prop ⟨a, ha⟩ fun x hx ↦ hsub ⟨x, hM.mem_trans hx s.prop⟩ hx
    exact ⟨⟨m, hM.mem_trans hm s.prop⟩, hm, fun x hx hxm ↦ hmmin x hx hxm⟩

private def wfLevelMemFormula : Language.set.Formula ((Unit ⊕ Fin 2) ⊕ Fin 1) :=
  set.memFieldFormula.relabel ![Sum.inl (Sum.inl ()), Sum.inr 0] ⊓
    ∀' (BoundedFormula.relabel (k := 0)
        ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl (Sum.inl ()))] set.pairMemFormula ⟹
      (∃' (BoundedFormula.relabel (k := 0)
          ![Sum.inr 1, Sum.inr 2, Sum.inl (Sum.inl (Sum.inr 1))] set.pairMemFormula ⊓
        mem.boundedFormula₂ &0 &2)).exMem (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))))

private def wfLevelStepFormula : Language.set.Formula (Unit ⊕ Fin 3) :=
  set.extStepFormula wfLevelMemFormula

private def wfMemAFormula : Language.set.Formula (Unit ⊕ Fin 2) :=
  ∃' (BoundedFormula.relabel (k := 0)
      (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0), Sum.inr 0])
      wfLevelStepFormula.recursion ⊓
    mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 1))) &0)

private def wfLeastFormula : Language.set.Formula (Unit ⊕ Fin 2) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 1)] set.isOrdinalFormula ⊓
    BoundedFormula.relabel (k := 0)
      (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 0)])
      wfMemAFormula ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isOrdinalFormula ⟹
      (BoundedFormula.relabel (k := 0)
        (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inl (Sum.inr 0)])
        wfMemAFormula).not).allMem (Term.var (Sum.inl (Sum.inr 1)))) ⊔
  (∀' (BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isOrdinalFormula ⟹
      (BoundedFormula.relabel (k := 0)
        (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inl (Sum.inr 0)])
        wfMemAFormula).not) ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 1)] set.emptyFormula)

private def relField (r : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.sUnion (ZFSet.sUnion r)).sep fun t ↦
    ∃ u : ZFSet.{u}, ZFSet.pair t u ∈ r ∨ ZFSet.pair u t ∈ r

private theorem IsTransitive.relField_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (r : M) :
    relField r ∈ M := by
  refine hM.sep_mem_of_formula (set.memFieldFormula.relabel ![Sum.inl (), Sum.inr 0])
    (fun _ : Unit ↦ r) (hM.sUnion_mem (hM.sUnion_mem r.prop)) fun t _ ↦ ?_
  rw [Formula.realize_relabel, hM.realize_memFieldFormula]
  simp

private theorem IsTransitive.realize_wfLevelMemFormula (hM : M.IsTransitive) (r x f t : M) :
    wfLevelMemFormula.Realize (Sum.elim (Sum.elim (fun _ : Unit ↦ r) ![x, f]) ![t]) ↔
      (∃ u : ZFSet.{u}, ZFSet.pair (t : ZFSet.{u}) u ∈ (r : ZFSet.{u}) ∨
          ZFSet.pair u (t : ZFSet.{u}) ∈ (r : ZFSet.{u})) ∧
      ∀ z : ZFSet.{u}, ZFSet.pair z (t : ZFSet.{u}) ∈ (r : ZFSet.{u}) →
        ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u},
          ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S := by
  rw [wfLevelMemFormula, Formula.realize_inf, Formula.realize_relabel,
    hM.realize_memFieldFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [realize_all, realize_imp, realize_exMem, realize_ex, realize_inf, realize_rel₂,
    relMap_mem, Term.realize_var, Formula.boundedFormula_realize_relabel,
    hM.realize_pairMemFormula, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Sum.elim_inl,
    Sum.elim_inr, Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp_apply, Subtype.exists,
    Subtype.forall, exists_prop, hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]
  exact and_congr_right fun _ ↦
    ⟨fun h z hz ↦ h z (hM.mem_of_pair_mem_left (hM.mem_trans hz r.prop)) hz,
      fun h z _ hz ↦ h z hz⟩

private theorem IsTransitive.realize_wfLevelStepFormula (hM : M.IsTransitive) (r x f y : M) :
    wfLevelStepFormula.Realize (Sum.elim (fun _ : Unit ↦ r) ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
        ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
          ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u},
            ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S :=
  hM.realize_extStepFormula (hM.realize_wfLevelMemFormula r x f) fun ⟨⟨_, hu⟩, _⟩ ↦
    hu.elim (fun h ↦ hM.mem_of_pair_mem_left (hM.mem_trans h r.prop))
      (fun h ↦ hM.mem_of_pair_mem_right (hM.mem_trans h r.prop))

private theorem IsTransitive.wfLevelStepFormula_existsUnique (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (r x f : M) :
    ∃! y : M, wfLevelStepFormula.Realize (Sum.elim (fun _ : Unit ↦ r) ![x, f, y]) :=
  hM.existsUnique_extStepFormula
    (p := fun t ↦
      (∃ u : ZFSet.{u}, ZFSet.pair t u ∈ (r : ZFSet.{u}) ∨ ZFSet.pair u t ∈ (r : ZFSet.{u})) ∧
      ∀ z : ZFSet.{u}, ZFSet.pair z t ∈ (r : ZFSet.{u}) →
        ∃ w ∈ (x : ZFSet.{u}), ∃ S : ZFSet.{u}, ZFSet.pair w S ∈ (f : ZFSet.{u}) ∧ z ∈ S)
    (hM.relField_mem r) (hM.realize_wfLevelMemFormula r x f)
    fun ⟨⟨_, hu⟩, _⟩ ↦ ZFSet.mem_sep.2
      ⟨hu.elim ZFSet.mem_sUnion_sUnion_of_pair_mem_left
        ZFSet.mem_sUnion_sUnion_of_pair_mem_right, _, hu⟩

private theorem realize_wfMemAFormula {r : M} {A : M → M}
    (hArec : ∀ x y : M,
      wfLevelStepFormula.recursion.Realize (Sum.elim (fun _ : Unit ↦ r) ![x, y]) ↔ y = A x)
    (a t : M) :
    wfMemAFormula.Realize (Sum.elim (fun _ : Unit ↦ r) ![a, t]) ↔
      (t : ZFSet.{u}) ∈ (A a : ZFSet.{u}) := by
  rw [wfMemAFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [realize_ex, realize_inf, realize_rel₂, Term.realize_var,
    Formula.boundedFormula_realize_relabel, relMap_mem, Matrix.Fin.snoc_vecEmpty,
    Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Matrix.comp_vec2, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, hArec,
    exists_eq_left]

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
    (hArec : ∀ x y : M,
      wfLevelStepFormula.recursion.Realize (Sum.elim (fun _ : Unit ↦ r) ![x, y]) ↔ y = A x)
    (t a : M) :
    wfLeastFormula.Realize (Sum.elim (fun _ : Unit ↦ r) ![t, a]) ↔
      (∃ ha : (a : ZFSet.{u}) ∈ M, (a : ZFSet.{u}).IsOrdinal ∧
          (t : ZFSet.{u}) ∈ (A ⟨a, ha⟩ : ZFSet.{u}) ∧
          ∀ b : ZFSet.{u}, ∀ hb : b ∈ M, b.IsOrdinal → b ∈ (a : ZFSet.{u}) →
            (t : ZFSet.{u}) ∉ (A ⟨b, hb⟩ : ZFSet.{u})) ∨
        ((¬∃ b : ZFSet.{u}, ∃ hb : b ∈ M, b.IsOrdinal ∧
            (t : ZFSet.{u}) ∈ (A ⟨b, hb⟩ : ZFSet.{u})) ∧
          (a : ZFSet.{u}) = ∅) := by
  rw [wfLeastFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  have h1 (b : M) : Sum.elim (Sum.elim (fun _ : Unit ↦ r) ![t, a]) ![b] ∘ ![Sum.inr 0] = ![b] :=
    (FinVec.map_eq _ ![Sum.inr 0]).symm
  have h1' : Sum.elim (Sum.elim (fun _ : Unit ↦ r) ![t, a]) ![] ∘ ![Sum.inl (Sum.inr 1)] = ![a] :=
    (FinVec.map_eq _ ![Sum.inl (Sum.inr 1)]).symm
  simp only [realize_sup, realize_inf, realize_all, realize_imp, realize_not,
    realize_allMem, relMap_mem, Term.realize_var,
    Formula.boundedFormula_realize_relabel, hM.realize_isOrdinalFormula,
    hM.realize_emptyFormula, Matrix.Fin.snoc_vecEmpty, Sum.comp_elim, ← Function.comp_assoc,
    Sum.elim_comp_inl, Matrix.comp_vec2, h1, h1', Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_wfMemAFormula hArec, Subtype.forall]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨⟨haO, hta⟩, hmin⟩ ↦ ⟨a.prop, haO, hta, fun b hb hbO hba ↦ hmin b hb hba hbO⟩,
      fun ⟨_, haO, hta, hmin⟩ ↦ ⟨⟨haO, hta⟩, fun b hb hba hbO ↦ hmin b hb hbO hba⟩⟩
  · exact ⟨fun ⟨hnone, hemp⟩ ↦ ⟨fun ⟨b, hb, hbO, htb⟩ ↦ hnone b hb hbO htb, hemp⟩,
      fun ⟨hnone, hemp⟩ ↦ ⟨fun b hb hbO htb ↦ hnone ⟨b, hb, hbO, htb⟩, hemp⟩⟩

private theorem IsTransitive.wfLeast_range_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {r : M} {A : M → M}
    (hArec : ∀ x y : M,
      wfLevelStepFormula.recursion.Realize (Sum.elim (fun _ : Unit ↦ r) ![x, y]) ↔ y = A x) :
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
    refine hM.range_mem_of_formula wfLeastFormula (fun _ : Unit ↦ r) (hM.relField_mem r)
      (fun t _ ↦ (hGprop t).1) fun t a _ ↦ ?_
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
    (hArec : ∀ x y : M,
      wfLevelStepFormula.recursion.Realize (Sum.elim (fun _ : Unit ↦ r) ![x, y]) ↔ y = A x)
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
      ((wfMemAFormula.relabel
        (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr ()), Sum.inr 0])).not)
      (Sum.elim (fun _ : Unit ↦ r) fun _ : Unit ↦ ⟨γ, hγM⟩) (hM.relField_mem r) fun t _ ↦ by
      rw [Formula.realize_not, Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc,
        Sum.elim_comp_inl, Matrix.comp_vec2]
      exact not_congr (realize_wfMemAFormula hArec ⟨γ, hγM⟩ t)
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
    hM.existsUnique_fun_of_recursion wfLevelStepFormula (fun _ : Unit ↦ r)
      (hM.wfLevelStepFormula_existsUnique r)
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
  rw [ZFSet.realize_univ_iff,
    show (fun i ↦ (⟨![r] i, Set.mem_univ _⟩ : (Set.univ : ZFClass.{u}))) =
      ![⟨r, Set.mem_univ _⟩] from (FinVec.map_eq (fun x ↦ (⟨x, Set.mem_univ _⟩ :
        (Set.univ : ZFClass.{u}))) ![r]).symm]
  exact ZFClass.isTransitive_univ.realize_isWellFoundedFormula ⟨r, Set.mem_univ _⟩

end ZFSet
