/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Recursion
public import TauCeti.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.ZFC.TransitiveClosure
import Mathlib.Data.Fin.Tuple.Reflection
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

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13
  (absoluteness of rank, transitive closure, and `V_α`).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4.
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula

namespace FirstOrder.Language.set

private def rankMemFormula : Language.set.Formula ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  (BoundedFormula.relabel (k := 0)
      ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl (Sum.inr 1))]
      pairMemFormula).exMem (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊔
    (∃' (BoundedFormula.relabel (k := 0)
        ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl (Sum.inr 1))] pairMemFormula ⊓
      mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &1)).exMem
      (Term.var (Sum.inl (Sum.inl (Sum.inr 0))))

private def rankStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  extStepFormula rankMemFormula

/-- The formula defining `(rank x).toZFSet` in transitive models of ZF (variables `x = 0`,
`y = 1`). -/
def rankFormula : Language.set.Formula (Fin 2) :=
  rankStepFormula.recursion.relabel (Sum.elim Empty.elim id)

private def transitiveClosureMemFormula : Language.set.Formula ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0)))
      (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊔
    (∃' (BoundedFormula.relabel (k := 0)
        ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl (Sum.inr 1))] pairMemFormula ⊓
      mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &1)).exMem
      (Term.var (Sum.inl (Sum.inl (Sum.inr 0))))

private def transitiveClosureStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  extStepFormula transitiveClosureMemFormula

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
  extStepFormula vonNeumannMemFormula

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
  rw [set.rankMemFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [realize_sup, realize_exMem, realize_ex, realize_inf, realize_rel₂, relMap_mem,
    Term.realize_var, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Sum.elim_inl, Sum.elim_inr,
    Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Function.comp_apply, Subtype.exists, exists_prop,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]

private theorem IsTransitive.realize_rankStepFormula (hM : M.IsTransitive) (x f y : M) :
    set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        (∃ a ∈ (x : ZFSet.{u}), ZFSet.pair a t ∈ (f : ZFSet.{u})) ∨
        ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b :=
  hM.realize_extStepFormula (hM.realize_rankMemFormula x f) fun ht ↦
    ht.elim (fun ⟨_, _, hab⟩ ↦ hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop))
      (fun ⟨_, _, _, hab, htb⟩ ↦
        hM.mem_trans htb (hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop)))

private theorem IsTransitive.rankStepFormula_existsUnique (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (x f : M) : ∃! y : M, set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) :=
  hM.existsUnique_extStepFormula
    (p := fun t ↦ (∃ a ∈ (x : ZFSet.{u}), ZFSet.pair a t ∈ (f : ZFSet.{u})) ∨
      ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b)
    (hM.union_mem (hM.sUnion_mem (hM.sUnion_mem f.prop))
      (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop))))
    (hM.realize_rankMemFormula x f)
    fun ht ↦ ht.elim
      (fun ⟨_, _, hab⟩ ↦ ZFSet.mem_union.2 (.inl (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab)))
      (fun ⟨_, _, _, hab, htb⟩ ↦ ZFSet.mem_union.2
        (.inr (ZFSet.mem_sUnion_of_mem htb (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab))))

private theorem IsTransitive.rank_fun_eq (hM : M.IsTransitive)
    {F : M → M}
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
    rw [(hM.realize_rankStepFormula _ _ _).1 hφ t, ZFSet.toZFSet_rank_eq_union_sUnion,
      ZFSet.mem_union, ZFSet.mem_sUnion]
    simp only [ZFSet.mem_range, ZFSet.pair_inj, Subtype.exists]
    constructor
    · rintro (⟨_, _, c, hc, rfl, he⟩ | ⟨_, _, b, ⟨c, hc, rfl, he⟩, htb⟩)
      · exact .inl ⟨c, hc, (ih c hc (hM.mem_trans hc hxM)).symm.trans he⟩
      · exact .inr ⟨(ZFSet.rank c).toZFSet, ⟨c, hc, rfl⟩,
          by rwa [← ih c hc (hM.mem_trans hc hxM), he]⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, htb⟩)
      · exact .inl ⟨c, hc, c, hc, rfl, ih c hc (hM.mem_trans hc hxM)⟩
      · exact .inr ⟨c, hc, (ZFSet.rank c).toZFSet, ⟨c, hc, rfl, ih c hc (hM.mem_trans hc hxM)⟩,
          htb⟩

/-- In a transitive class `M` satisfying ZF, the rank of every member of `M`, as a von Neumann
ordinal, belongs to `M`. -/
theorem IsTransitive.toZFSet_rank_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {x : ZFSet.{u}} (hx : x ∈ M) : (ZFSet.rank x).toZFSet ∈ M := by
  obtain ⟨F, ⟨hF, -⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion set.rankStepFormula Empty.elim hM.rankStepFormula_existsUnique
  exact hM.rank_fun_eq hF ⟨x, hx⟩ ▸ (F ⟨x, hx⟩).prop

/-- In a transitive class `M` satisfying ZF, `set.rankFormula` holds at `(x, y)` exactly when
`y = (ZFSet.rank x).toZFSet`. -/
theorem IsTransitive.realize_rankFormula (hM : M.IsTransitive) [M ⊨ Theory.zf] (v : Fin 2 → M) :
    set.rankFormula.Realize v ↔ (v 1 : ZFSet.{u}) = (ZFSet.rank (v 0 : ZFSet.{u})).toZFSet := by
  obtain ⟨F, ⟨hF, hFrec⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion set.rankStepFormula Empty.elim hM.rankStepFormula_existsUnique
  have h := hFrec (v 0) (v 1)
  rw [show Sum.elim Empty.elim ![v 0, v 1] = v ∘ Sum.elim Empty.elim id by
    rw [Sum.comp_elim, Function.comp_id, Subsingleton.elim (v ∘ Empty.elim) Empty.elim,
      ← FinVec.etaExpand_eq v]; rfl] at h
  simpa [set.rankFormula, Formula.realize_relabel, Subtype.ext_iff, hM.rank_fun_eq hF] using h

/-! ### Transitive closure -/

private theorem IsTransitive.realize_transitiveClosureMemFormula (hM : M.IsTransitive)
    (x f t : M) :
    set.transitiveClosureMemFormula.Realize (Sum.elim (Sum.elim Empty.elim ![x, f]) ![t]) ↔
      (t : ZFSet.{u}) ∈ (x : ZFSet.{u}) ∨
      ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
        ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ (t : ZFSet.{u}) ∈ b := by
  rw [set.transitiveClosureMemFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [realize_sup, realize_exMem, realize_ex, realize_inf, realize_rel₂, relMap_mem,
    Term.realize_var, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Sum.elim_inl, Sum.elim_inr,
    Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Function.comp_apply, Subtype.exists, exists_prop,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]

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

private theorem IsTransitive.transitiveClosureStepFormula_existsUnique (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (x f : M) :
    ∃! y : M, set.transitiveClosureStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) :=
  hM.existsUnique_extStepFormula
    (p := fun t ↦ t ∈ (x : ZFSet.{u}) ∨
      ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b)
    (hM.union_mem x.prop (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop))))
    (hM.realize_transitiveClosureMemFormula x f)
    fun ht ↦ ht.elim (fun htx ↦ ZFSet.mem_union.2 (.inl htx))
      (fun ⟨_, _, _, hab, htb⟩ ↦ ZFSet.mem_union.2
        (.inr (ZFSet.mem_sUnion_of_mem htb (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab))))

private theorem IsTransitive.transitiveClosure_fun_eq (hM : M.IsTransitive)
    {F : M → M}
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
    rw [(hM.realize_transitiveClosureStepFormula _ _ _).1 hφ t, ZFSet.mem_transitiveClosure]
    simp only [ZFSet.mem_range, ZFSet.pair_inj, Subtype.exists]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, _, b, ⟨c, hc, rfl, he⟩, htb⟩
      exact ⟨c, hc, by rwa [← ih c hc (hM.mem_trans hc hxM), he]⟩
    · rintro ⟨c, hc, htc⟩
      exact ⟨c, hc, (F ⟨c, hM.mem_trans hc hxM⟩).val, ⟨c, hc, rfl, rfl⟩,
        by rwa [ih c hc (hM.mem_trans hc hxM)]⟩

/-- In a transitive class `M` satisfying ZF, the transitive closure of every member of `M` belongs
to `M`. -/
theorem IsTransitive.transitiveClosure_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {x : ZFSet.{u}} (hx : x ∈ M) : ZFSet.transitiveClosure x ∈ M := by
  obtain ⟨F, ⟨hF, -⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion set.transitiveClosureStepFormula Empty.elim
      hM.transitiveClosureStepFormula_existsUnique
  exact hM.transitiveClosure_fun_eq hF ⟨x, hx⟩ ▸ (F ⟨x, hx⟩).prop

/-- In a transitive class `M` satisfying ZF, `set.transitiveClosureFormula` holds at `(x, y)`
exactly when `y = ZFSet.transitiveClosure x`. -/
theorem IsTransitive.realize_transitiveClosureFormula (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (v : Fin 2 → M) :
    set.transitiveClosureFormula.Realize v ↔
      (v 1 : ZFSet.{u}) = ZFSet.transitiveClosure (v 0 : ZFSet.{u}) := by
  obtain ⟨F, ⟨hF, hFrec⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion set.transitiveClosureStepFormula Empty.elim
      hM.transitiveClosureStepFormula_existsUnique
  have h := hFrec (v 0) (v 1)
  rw [show Sum.elim Empty.elim ![v 0, v 1] = v ∘ Sum.elim Empty.elim id by
    rw [Sum.comp_elim, Function.comp_id, Subsingleton.elim (v ∘ Empty.elim) Empty.elim,
      ← FinVec.etaExpand_eq v]; rfl] at h
  simpa [set.transitiveClosureFormula, Formula.realize_relabel, Subtype.ext_iff,
    hM.transitiveClosure_fun_eq hF] using h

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

private theorem IsTransitive.vonNeumannStepFormula_existsUnique (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (x f : M) :
    ∃! y : M, set.vonNeumannStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) :=
  hM.existsUnique_extStepFormula
    (p := fun t ↦ t ∈ M ∧ ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
      ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ⊆ b)
    (hM.sep_powerset_mem (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop))))
    (hM.realize_vonNeumannMemFormula x f)
    fun ⟨htM, _, _, _, hab, htb⟩ ↦ ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun _ hu ↦
      ZFSet.mem_sUnion_of_mem (htb hu) (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab), htM⟩

private theorem IsTransitive.vonNeumann_fun_eq (hM : M.IsTransitive)
    {F : M → M}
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
    simp only [ZFSet.mem_range, ZFSet.pair_inj, Subtype.exists]
    have hsub (c : ZFSet.{u}) :
        t ⊆ (ZFSet.vonNeumann (ZFSet.rank c)).sep (· ∈ M) ↔ ZFSet.rank t ≤ ZFSet.rank c := by
      rw [← ZFSet.subset_vonNeumann]
      exact ⟨fun h u hu ↦ (ZFSet.mem_sep.1 (h hu)).1,
        fun h u hu ↦ ZFSet.mem_sep.2 ⟨h hu, hM.mem_trans hu htM⟩⟩
    rw [ZFSet.lt_rank_iff]
    constructor
    · rintro ⟨_, _, b, ⟨c, hc, rfl, he⟩, htb⟩
      exact ⟨c, hc, (hsub c).1 (by rwa [← ih c hc (hM.mem_trans hc hxM), he])⟩
    · rintro ⟨c, hc, htc⟩
      exact ⟨c, hc, (F ⟨c, hM.mem_trans hc hxM⟩).val, ⟨c, hc, rfl, rfl⟩,
        by rw [ih c hc (hM.mem_trans hc hxM)]; exact (hsub c).2 htc⟩

/-- In a transitive class `M` satisfying ZF, the set `V_(rank x) ∩ M` belongs to `M` for every
`x ∈ M`. -/
theorem IsTransitive.sep_vonNeumann_rank_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {x : ZFSet.{u}} (hx : x ∈ M) : (ZFSet.vonNeumann (ZFSet.rank x)).sep (· ∈ M) ∈ M := by
  obtain ⟨F, ⟨hF, -⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion set.vonNeumannStepFormula Empty.elim
      hM.vonNeumannStepFormula_existsUnique
  exact hM.vonNeumann_fun_eq hF ⟨x, hx⟩ ▸ (F ⟨x, hx⟩).prop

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
      (v 1 : ZFSet.{u}) = (ZFSet.vonNeumann (ZFSet.rank (v 0 : ZFSet.{u}))).sep (· ∈ M) := by
  obtain ⟨F, ⟨hF, hFrec⟩, -⟩ :=
    hM.existsUnique_fun_of_recursion set.vonNeumannStepFormula Empty.elim
      hM.vonNeumannStepFormula_existsUnique
  have h := hFrec (v 0) (v 1)
  rw [show Sum.elim Empty.elim ![v 0, v 1] = v ∘ Sum.elim Empty.elim id by
    rw [Sum.comp_elim, Function.comp_id, Subsingleton.elim (v ∘ Empty.elim) Empty.elim,
      ← FinVec.etaExpand_eq v]; rfl] at h
  simpa [set.vonNeumannFormula, Formula.realize_relabel, Subtype.ext_iff,
    hM.vonNeumann_fun_eq hF] using h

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
