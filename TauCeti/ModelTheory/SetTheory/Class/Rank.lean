/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Recursion
public import TauCeti.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.ZFC.TransitiveClosure
import TauCeti.Data.Fin.VecNotation

/-!
# Rank, transitive closure, and the cumulative hierarchy in transitive models of ZF

Applying the uniform `∈`-recursion formula `FirstOrder.Language.Formula.recursion` to the
recursive equations of rank, transitive closure, and the cumulative hierarchy `V_α` yields
formulas `FirstOrder.Language.set.rankFormula`, `FirstOrder.Language.set.transitiveClosureFormula`,
and `FirstOrder.Language.set.vonNeumannFormula`.

In any transitive class `M` satisfying ZF, these formulas compute the true rank
`(ZFSet.rank x).toZFSet`, the true transitive closure `ZFSet.transitiveClosure x`, and the cut-down
cumulative hierarchy `V_α ∩ M`, and all three sets belong to `M`.

## Main declarations

* `FirstOrder.Language.set.rankFormula`, `ZFClass.IsTransitive.toZFSet_rank_mem`,
  `ZFClass.IsTransitive.realize_rankFormula`, `ZFSet.realize_rankFormula`: rank by recursion.
* `FirstOrder.Language.set.transitiveClosureFormula`,
  `ZFClass.IsTransitive.transitiveClosure_mem`,
  `ZFClass.IsTransitive.realize_transitiveClosureFormula`,
  `ZFSet.realize_transitiveClosureFormula`: transitive closure by recursion.
* `FirstOrder.Language.set.vonNeumannFormula`,
  `ZFClass.IsTransitive.sep_vonNeumann_rank_mem`,
  `ZFClass.IsTransitive.sep_vonNeumann_mem`,
  `ZFClass.IsTransitive.exists_mem_eq_vonNeumann_inter`,
  `ZFClass.IsTransitive.realize_vonNeumannFormula_rank`,
  `ZFClass.IsTransitive.realize_vonNeumannFormula`,
  `ZFSet.realize_vonNeumannFormula_rank`: `V_α ∩ M` by recursion.

## Implementation notes

The rank construction uses the existing unrestricted rank identity
`ZFSet.toZFSet_rank_eq_union_sUnion` in `TauCeti.SetTheory.ZFC.Rank`, while the
cumulative-hierarchy construction adapts the transitive-set slice characterization
`ZFSet.IsTransitive.inter_vonNeumann_rank_eq_sep` in `TauCeti.SetTheory.ZFC.Rank` to transitive
classes.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13
  (absoluteness of rank and transitive closure, and the internal hierarchy `V_α ∩ M`).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4.
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula

namespace FirstOrder.Language.set

/-- Membership predicate asserting that `t` (variable `Sum.inr 0`) satisfies `t = b` or `t ∈ b`
for some `a ∈ x` and pair `⟨a, b⟩ ∈ f` (with `x` at `Sum.inl (Sum.inr 0)` and `f` at
`Sum.inl (Sum.inr 1)`). -/
private def rankMemFormula : Language.set.Formula ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  (BoundedFormula.relabel (k := 0)
      ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl (Sum.inr 1))]
      pairMemFormula).exMem (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊔
    predValMemFormula.relabel ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr 0]

private def rankStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  rankMemFormula.extStepFormula

/-- The formula defining `(rank x).toZFSet` in transitive models of ZF (variables `x = 0`,
`y = 1`). -/
def rankFormula : Language.set.Formula (Fin 2) :=
  rankStepFormula.recursion.relabel (Sum.elim Empty.elim id)

private def transitiveClosureMemFormula : Language.set.Formula ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0)))
      (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊔
    predValMemFormula.relabel ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr 0]

private def transitiveClosureStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  transitiveClosureMemFormula.extStepFormula

/-- The formula defining `ZFSet.transitiveClosure x` in transitive models of ZF
(variables `x = 0`, `y = 1`). -/
def transitiveClosureFormula : Language.set.Formula (Fin 2) :=
  transitiveClosureStepFormula.recursion.relabel (Sum.elim Empty.elim id)

private def vonNeumannMemFormula : Language.set.Formula ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  (∃' (BoundedFormula.relabel (k := 0)
      ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl (Sum.inr 1))] pairMemFormula ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 1]
      (subsetFormula 0 1))).exMem (Term.var (Sum.inl (Sum.inl (Sum.inr 0))))

private def vonNeumannStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  vonNeumannMemFormula.extStepFormula

/-- The formula defining `V_(rank x) ∩ M` (and hence `V_α ∩ M` at an ordinal `α ∈ M`) in
transitive models of ZF (variables `x = 0`, `y = 1`). -/
def vonNeumannFormula : Language.set.Formula (Fin 2) :=
  vonNeumannStepFormula.recursion.relabel (Sum.elim Empty.elim id)

end FirstOrder.Language.set

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### Rank -/

private theorem IsTransitive.realize_rankMemFormula (hM : M.IsTransitive) (x f t : M) :
    set.rankMemFormula.Realize (Sum.elim (Sum.elim Empty.elim ![x, f]) ![t]) ↔
      (∃ a ∈ (x : ZFSet.{u}), ZFSet.pair a (t : ZFSet.{u}) ∈ (f : ZFSet.{u})) ∨
      ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
        ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ (t : ZFSet.{u}) ∈ b := by
  rw [set.rankMemFormula, Formula.realize_sup]
  refine or_congr ?_ ?_
  · rw [Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
    simp only [realize_exMem, relMap_mem, Term.realize_var, Formula.boundedFormula_realize_relabel,
      hM.realize_pairMemFormula, Matrix.Fin.snoc_vecEmpty, Sum.elim_inl, Sum.elim_inr,
      Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Subtype.exists, exists_prop,
      hM.exists_mem_class_iff x.prop]
  · rw [Formula.realize_relabel, hM.realize_predValMemFormula]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]

private theorem IsTransitive.realize_rankStepFormula (hM : M.IsTransitive) (x f y : M) :
    set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        (∃ a ∈ (x : ZFSet.{u}), ZFSet.pair a t ∈ (f : ZFSet.{u})) ∨
        ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b :=
  hM.realize_extStepFormula (hM.realize_rankMemFormula x f) fun ht ↦
    ht.elim (fun ⟨_, _, hab⟩ ↦ hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop))
      (fun ⟨_, _, _, hab, htb⟩ ↦
        hM.mem_trans htb (hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop)))

private theorem IsTransitive.rank_fun_eq (hM : M.IsTransitive) (F : M → M)
    (hF : ∀ x : M,
      ∃ hfx : (ZFSet.range fun z : (x : ZFSet.{u}) ↦
        ZFSet.pair z.val (F ⟨z.val, hM.mem_trans z.prop x.prop⟩).val) ∈ M,
      set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, ⟨_, hfx⟩, F x]))
    (x : M) : (F x : ZFSet.{u}) = (ZFSet.rank x.val).toZFSet := by
  obtain ⟨x, hxM⟩ := x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    obtain ⟨hf, hφ⟩ := hF ⟨x, hxM⟩
    ext t
    rw [(hM.realize_rankStepFormula _ _ _).1 hφ t, ZFSet.exists_mem_pair_mem_range_pair_iff,
      ZFSet.toZFSet_rank_eq_union_sUnion, ZFSet.mem_union, ZFSet.mem_sUnion]
    refine or_congr ?_ ?_
    · simp_rw [ZFSet.pair_mem_range_pair, ZFSet.mem_range]
      exact ⟨fun ⟨a, ha, _, he⟩ ↦ ⟨⟨a, ha⟩, (ih a ha (hM.mem_trans ha hxM)).symm.trans he.symm⟩,
        fun ⟨⟨a, ha⟩, he⟩ ↦ ⟨a, ha, ha, he.symm.trans (ih a ha (hM.mem_trans ha hxM)).symm⟩⟩
    · simp only [ZFSet.mem_range, exists_exists_eq_and]
      exact exists_congr fun a ↦ by rw [ih a.val a.prop (hM.mem_trans a.prop hxM)]

private theorem IsTransitive.rank_spec (hM : M.IsTransitive) [M ⊨ Theory.zf] :
    (∀ {x : ZFSet.{u}}, x ∈ M → (ZFSet.rank x).toZFSet ∈ M) ∧
    (∀ v : Fin 2 → M,
      set.rankFormula.Realize v ↔ (v 1 : ZFSet.{u}) = (ZFSet.rank (v 0 : ZFSet.{u})).toZFSet) := by
  have hstep : ∀ x f : M, set.isFuncOnFormula.Realize ![x, f] →
      ∃! y : M, set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) := fun x f _ ↦
    set.rankMemFormula.existsUnique_extStepFormula
      ⟨_, hM.union_mem (hM.sUnion_mem (hM.sUnion_mem f.prop))
        (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop)))⟩
      fun t ht ↦ (relMap_mem _).2 <| ((hM.realize_rankMemFormula x f t).1 ht).elim
        (fun ⟨_, _, hab⟩ ↦ ZFSet.mem_union.2 (.inl (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab)))
        (fun ⟨_, _, _, hab, htb⟩ ↦ ZFSet.mem_union.2
          (.inr (ZFSet.mem_sUnion_of_mem htb (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab))))
  exact ⟨fun hx ↦ hM.apply_mem_of_recursion_empty (g := fun y ↦ (ZFSet.rank y).toZFSet)
      hstep hM.rank_fun_eq hx,
    hM.realize_recursion_relabel_empty (g := fun y ↦ (ZFSet.rank y).toZFSet)
      hstep hM.rank_fun_eq⟩

/-- In a transitive class `M` satisfying ZF, the rank of every member of `M`, as a von Neumann
ordinal, belongs to `M`. -/
theorem IsTransitive.toZFSet_rank_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {x : ZFSet.{u}} (hx : x ∈ M) : (ZFSet.rank x).toZFSet ∈ M :=
  hM.rank_spec.1 hx

/-- In a transitive class `M` satisfying ZF, `set.rankFormula` holds at `(x, y)` exactly when
`y = (ZFSet.rank x).toZFSet`. -/
theorem IsTransitive.realize_rankFormula (hM : M.IsTransitive) [M ⊨ Theory.zf] (v : Fin 2 → M) :
    set.rankFormula.Realize v ↔ (v 1 : ZFSet.{u}) = (ZFSet.rank (v 0 : ZFSet.{u})).toZFSet :=
  hM.rank_spec.2 v

/-! ### Transitive closure -/

private theorem IsTransitive.realize_transitiveClosureMemFormula (hM : M.IsTransitive)
    (x f t : M) :
    set.transitiveClosureMemFormula.Realize (Sum.elim (Sum.elim Empty.elim ![x, f]) ![t]) ↔
      (t : ZFSet.{u}) ∈ (x : ZFSet.{u}) ∨
      ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
        ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ (t : ZFSet.{u}) ∈ b := by
  rw [set.transitiveClosureMemFormula, Formula.realize_sup]
  refine or_congr ?_ ?_
  · simp [Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  · rw [Formula.realize_relabel, hM.realize_predValMemFormula]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]

private theorem IsTransitive.realize_transitiveClosureStepFormula (hM : M.IsTransitive)
    (x f y : M) :
    set.transitiveClosureStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        t ∈ (x : ZFSet.{u}) ∨
        ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b :=
  hM.realize_extStepFormula (hM.realize_transitiveClosureMemFormula x f) fun ht ↦
    ht.elim (fun htx ↦ hM.mem_trans htx x.prop)
      (fun ⟨_, _, _, hab, htb⟩ ↦
        hM.mem_trans htb (hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop)))

private theorem IsTransitive.transitiveClosure_fun_eq (hM : M.IsTransitive) (F : M → M)
    (hF : ∀ x : M,
      ∃ hfx : (ZFSet.range fun z : (x : ZFSet.{u}) ↦
        ZFSet.pair z.val (F ⟨z.val, hM.mem_trans z.prop x.prop⟩).val) ∈ M,
      set.transitiveClosureStepFormula.Realize (Sum.elim Empty.elim ![x, ⟨_, hfx⟩, F x]))
    (x : M) : (F x : ZFSet.{u}) = ZFSet.transitiveClosure x.val := by
  obtain ⟨x, hxM⟩ := x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    obtain ⟨hf, hφ⟩ := hF ⟨x, hxM⟩
    ext t
    rw [(hM.realize_transitiveClosureStepFormula _ _ _).1 hφ t,
      ZFSet.exists_mem_pair_mem_range_pair_iff, ZFSet.mem_transitiveClosure]
    refine or_congr Iff.rfl ?_
    simp only [Subtype.exists]
    exact ⟨fun ⟨a, ha, hta⟩ ↦ ⟨a, ha, by rwa [← ih a ha (hM.mem_trans ha hxM)]⟩,
      fun ⟨a, ha, hta⟩ ↦ ⟨a, ha, by rwa [ih a ha (hM.mem_trans ha hxM)]⟩⟩

private theorem IsTransitive.transitiveClosure_spec (hM : M.IsTransitive) [M ⊨ Theory.zf] :
    (∀ {x : ZFSet.{u}}, x ∈ M → ZFSet.transitiveClosure x ∈ M) ∧
    (∀ v : Fin 2 → M,
      set.transitiveClosureFormula.Realize v ↔
        (v 1 : ZFSet.{u}) = ZFSet.transitiveClosure (v 0 : ZFSet.{u})) := by
  have hstep : ∀ x f : M, set.isFuncOnFormula.Realize ![x, f] →
      ∃! y : M, set.transitiveClosureStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) :=
    fun x f _ ↦
      set.transitiveClosureMemFormula.existsUnique_extStepFormula
        ⟨_, hM.union_mem x.prop (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop)))⟩
        fun t ht ↦ (relMap_mem _).2 <| ((hM.realize_transitiveClosureMemFormula x f t).1 ht).elim
          (fun htx ↦ ZFSet.mem_union.2 (.inl htx))
          (fun ⟨_, _, _, hab, htb⟩ ↦ ZFSet.mem_union.2
            (.inr (ZFSet.mem_sUnion_of_mem htb (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab))))
  exact ⟨fun hx ↦ hM.apply_mem_of_recursion_empty hstep hM.transitiveClosure_fun_eq hx,
    hM.realize_recursion_relabel_empty hstep hM.transitiveClosure_fun_eq⟩

/-- In a transitive class `M` satisfying ZF, the transitive closure of every member of `M` belongs
to `M`. -/
theorem IsTransitive.transitiveClosure_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {x : ZFSet.{u}} (hx : x ∈ M) : ZFSet.transitiveClosure x ∈ M :=
  hM.transitiveClosure_spec.1 hx

/-- In a transitive class `M` satisfying ZF, `set.transitiveClosureFormula` holds at `(x, y)`
exactly when `y = ZFSet.transitiveClosure x`. -/
theorem IsTransitive.realize_transitiveClosureFormula (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (v : Fin 2 → M) :
    set.transitiveClosureFormula.Realize v ↔
      (v 1 : ZFSet.{u}) = ZFSet.transitiveClosure (v 0 : ZFSet.{u}) :=
  hM.transitiveClosure_spec.2 v

/-! ### Cumulative hierarchy `V_α ∩ M` -/

private theorem IsTransitive.realize_vonNeumannMemFormula (hM : M.IsTransitive) (x f t : M) :
    set.vonNeumannMemFormula.Realize (Sum.elim (Sum.elim Empty.elim ![x, f]) ![t]) ↔
      (t : ZFSet.{u}) ∈ M ∧ ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
        ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ (t : ZFSet.{u}) ⊆ b := by
  rw [set.vonNeumannMemFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [t.prop, true_and, realize_exMem, realize_ex, realize_inf, relMap_mem, Term.realize_var,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, hM.realize_subsetFormula,
    Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Sum.elim_inl, Sum.elim_inr,
    Matrix.comp_vec2, Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Subtype.exists, exists_prop,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]

private theorem IsTransitive.realize_vonNeumannStepFormula (hM : M.IsTransitive) (x f y : M) :
    set.vonNeumannStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        t ∈ M ∧ ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
          ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ⊆ b :=
  hM.realize_extStepFormula (hM.realize_vonNeumannMemFormula x f) fun ht ↦ ht.1

private theorem IsTransitive.vonNeumann_fun_eq (hM : M.IsTransitive) (F : M → M)
    (hF : ∀ x : M,
      ∃ hfx : (ZFSet.range fun z : (x : ZFSet.{u}) ↦
        ZFSet.pair z.val (F ⟨z.val, hM.mem_trans z.prop x.prop⟩).val) ∈ M,
      set.vonNeumannStepFormula.Realize (Sum.elim Empty.elim ![x, ⟨_, hfx⟩, F x]))
    (x : M) : (F x : ZFSet.{u}) = (ZFSet.vonNeumann (ZFSet.rank x.val)).sep (· ∈ M) := by
  obtain ⟨x, hxM⟩ := x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    obtain ⟨hf, hφ⟩ := hF ⟨x, hxM⟩
    ext t
    rw [(hM.realize_vonNeumannStepFormula _ _ _).1 hφ t, ZFSet.mem_sep, ZFSet.mem_vonNeumann,
      and_comm]
    refine and_congr_left fun htM ↦ ?_
    rw [ZFSet.exists_mem_pair_mem_range_pair_iff, ZFSet.lt_rank_iff]
    simp only [Subtype.exists]
    have hsub (a : ZFSet.{u}) :
        t ⊆ (ZFSet.vonNeumann (ZFSet.rank a)).sep (· ∈ M) ↔ ZFSet.rank t ≤ ZFSet.rank a := by
      rw [← ZFSet.subset_vonNeumann]
      exact ⟨fun h u hu ↦ (ZFSet.mem_sep.1 (h hu)).1,
        fun h u hu ↦ ZFSet.mem_sep.2 ⟨h hu, hM.mem_trans hu htM⟩⟩
    exact ⟨fun ⟨a, ha, hta⟩ ↦ ⟨a, ha, (hsub a).1 (by rwa [← ih a ha (hM.mem_trans ha hxM)])⟩,
      fun ⟨a, ha, hta⟩ ↦ ⟨a, ha, by rw [ih a ha (hM.mem_trans ha hxM)]; exact (hsub a).2 hta⟩⟩

private theorem IsTransitive.vonNeumann_spec (hM : M.IsTransitive) [M ⊨ Theory.zf] :
    (∀ {x : ZFSet.{u}}, x ∈ M → (ZFSet.vonNeumann (ZFSet.rank x)).sep (· ∈ M) ∈ M) ∧
    (∀ v : Fin 2 → M,
      set.vonNeumannFormula.Realize v ↔
        (v 1 : ZFSet.{u}) = (ZFSet.vonNeumann (ZFSet.rank (v 0 : ZFSet.{u}))).sep (· ∈ M)) := by
  have hstep : ∀ x f : M, set.isFuncOnFormula.Realize ![x, f] →
      ∃! y : M, set.vonNeumannStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) :=
    fun x f _ ↦
      set.vonNeumannMemFormula.existsUnique_extStepFormula
        ⟨_, hM.sep_powerset_mem (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop)))⟩
        fun t ht ↦
          let ⟨htM, _, _, _, hab, htb⟩ := (hM.realize_vonNeumannMemFormula x f t).1 ht
          (relMap_mem _).2 <| ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun _ hu ↦
            ZFSet.mem_sUnion_of_mem (htb hu) (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab), htM⟩
  exact ⟨fun hx ↦ hM.apply_mem_of_recursion_empty
      (g := fun y ↦ (ZFSet.vonNeumann (ZFSet.rank y)).sep (· ∈ M))
      hstep hM.vonNeumann_fun_eq hx,
    hM.realize_recursion_relabel_empty
      (g := fun y ↦ (ZFSet.vonNeumann (ZFSet.rank y)).sep (· ∈ M))
      hstep hM.vonNeumann_fun_eq⟩

/-- In a transitive class `M` satisfying ZF, the set `V_(rank x) ∩ M` belongs to `M` for every
`x ∈ M`. -/
theorem IsTransitive.sep_vonNeumann_rank_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {x : ZFSet.{u}} (hx : x ∈ M) : (ZFSet.vonNeumann (ZFSet.rank x)).sep (· ∈ M) ∈ M :=
  hM.vonNeumann_spec.1 hx

/-- In a transitive class `M` satisfying ZF, the set `V_α ∩ M` belongs to `M` for every ordinal
`α` with `α.toZFSet ∈ M`. -/
theorem IsTransitive.sep_vonNeumann_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : (ZFSet.vonNeumann α).sep (· ∈ M) ∈ M := by
  simpa only [Ordinal.rank_toZFSet] using hM.sep_vonNeumann_rank_mem hα

/-- In a transitive class `M` satisfying ZF, the elements of `M` of rank below `α` form a member
of `M` whenever `α.toZFSet ∈ M`. -/
theorem IsTransitive.exists_mem_eq_vonNeumann_inter (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) :
    ∃ y ∈ M, (y : Set ZFSet.{u}) = (ZFSet.vonNeumann α : Set ZFSet.{u}) ∩ M :=
  ⟨(ZFSet.vonNeumann α).sep (· ∈ M), hM.sep_vonNeumann_mem hα, by ext x; simp⟩

/-- In a transitive class `M` satisfying ZF, `set.vonNeumannFormula` holds at `(x, y)` exactly when
`y = (V_(rank x)).sep (· ∈ M)`. -/
theorem IsTransitive.realize_vonNeumannFormula_rank (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (v : Fin 2 → M) :
    set.vonNeumannFormula.Realize v ↔
      (v 1 : ZFSet.{u}) = (ZFSet.vonNeumann (ZFSet.rank (v 0 : ZFSet.{u}))).sep (· ∈ M) :=
  hM.vonNeumann_spec.2 v

/-- In a transitive class `M` satisfying ZF, `set.vonNeumannFormula` holds at `(α.toZFSet, y)`
exactly when the members of `y` are the elements of `V_α ∩ M`. -/
theorem IsTransitive.realize_vonNeumannFormula (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) (y : M) :
    set.vonNeumannFormula.Realize ![⟨α.toZFSet, hα⟩, y] ↔
      (y : Set ZFSet.{u}) = (ZFSet.vonNeumann α : Set ZFSet.{u}) ∩ M := by
  rw [hM.realize_vonNeumannFormula_rank, Matrix.cons_val_zero, Matrix.cons_val_one,
    Ordinal.rank_toZFSet, ← SetLike.coe_set_eq]
  simp [Set.ext_iff]

end ZFClass

namespace ZFSet

/-- In the universe of sets, `set.rankFormula` holds at `(x, y)` exactly when
`y = (ZFSet.rank x).toZFSet`. -/
@[simp]
theorem realize_rankFormula (v : Fin 2 → ZFSet.{u}) :
    set.rankFormula.Realize v ↔ v 1 = (rank (v 0)).toZFSet := by
  rw [ZFSet.realize_univ_iff, ZFClass.isTransitive_univ.realize_rankFormula]

/-- In the universe of sets, `set.transitiveClosureFormula` holds at `(x, y)` exactly when
`y = ZFSet.transitiveClosure x`. -/
@[simp]
theorem realize_transitiveClosureFormula (v : Fin 2 → ZFSet.{u}) :
    set.transitiveClosureFormula.Realize v ↔ v 1 = transitiveClosure (v 0) := by
  rw [ZFSet.realize_univ_iff, ZFClass.isTransitive_univ.realize_transitiveClosureFormula]

/-- In the universe of sets, `set.vonNeumannFormula` holds at `(x, y)` exactly when
`y = V_(rank x)`. -/
@[simp]
theorem realize_vonNeumannFormula_rank (v : Fin 2 → ZFSet.{u}) :
    set.vonNeumannFormula.Realize v ↔ v 1 = V_ (rank (v 0)) := by
  rw [ZFSet.realize_univ_iff, ZFClass.isTransitive_univ.realize_vonNeumannFormula_rank]
  simp [ZFSet.ext_iff]

end ZFSet
