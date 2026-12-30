/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Recursion
public import TauCeti.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.ZFC.TransitiveClosure
import Mathlib.Tactic.FinCases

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
  `ZFSet.realize_vonNeumannFormula_rank`, `ZFSet.realize_vonNeumannFormula`: `V_α ∩ M` by
  recursion.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13
  (absoluteness of rank, transitive closure, and `V_α`).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4.
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula

namespace FirstOrder.Language.set

private def rankStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 2))) ⇔
    ((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl (Sum.inr 1)]
        pairMemFormula).exMem (Term.var (Sum.inl (Sum.inr 0))) ⊔
     ((∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl (Sum.inr 1)]
        pairMemFormula ⊓ mem.boundedFormula₂ &0 &2)).exMem (Term.var (Sum.inl (Sum.inr 0))))))

/-- The formula defining `(rank x).toZFSet` in transitive models of ZF (variables `x = 0`,
`y = 1`). -/
def rankFormula : Language.set.Formula (Fin 2) :=
  rankStepFormula.recursion.relabel (Sum.elim Empty.elim id)

private def transitiveClosureStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 2))) ⇔
    (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 0))) ⊔
     ((∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl (Sum.inr 1)]
        pairMemFormula ⊓ mem.boundedFormula₂ &0 &2)).exMem (Term.var (Sum.inl (Sum.inr 0))))))

/-- The formula defining `ZFSet.transitiveClosure x` in transitive models of ZF
(variables `x = 0`, `y = 1`). -/
def transitiveClosureFormula : Language.set.Formula (Fin 2) :=
  transitiveClosureStepFormula.recursion.relabel (Sum.elim Empty.elim id)

private def vonNeumannStepFormula : Language.set.Formula (Empty ⊕ Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 2))) ⇔
    ((∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl (Sum.inr 1)]
        pairMemFormula ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2] (subsetFormula 0 1))).exMem
      (Term.var (Sum.inl (Sum.inr 0)))))

/-- The formula defining `V_(rank x) ∩ M` (and hence `V_α ∩ M` at an ordinal `α ∈ M`) in
transitive models of ZF (variables `x = 0`, `y = 1`). -/
def vonNeumannFormula : Language.set.Formula (Fin 2) :=
  vonNeumannStepFormula.recursion.relabel (Sum.elim Empty.elim id)

end FirstOrder.Language.set

namespace ZFClass

variable {M : ZFClass.{u}}

private theorem sum_elim_empty_fin2 (v : Fin 2 → M) :
    Sum.elim Empty.elim ![v 0, v 1] = v ∘ Sum.elim Empty.elim id := by
  ext x; rcases x with e | i
  · exact e.elim
  · fin_cases i <;> rfl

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

private theorem IsTransitive.exists_mem_class_iff (hM : M.IsTransitive) {x : ZFSet.{u}}
    (hx : x ∈ M) {p : ZFSet.{u} → Prop} :
    (∃ a, ∃ _ : a ∈ M, a ∈ x ∧ p a) ↔ ∃ a ∈ x, p a :=
  ⟨fun ⟨a, _, ha, hp⟩ ↦ ⟨a, ha, hp⟩, fun ⟨a, ha, hp⟩ ↦ ⟨a, hM.mem_trans ha hx, ha, hp⟩⟩

private theorem IsTransitive.exists_pair_right_iff (hM : M.IsTransitive) {f : ZFSet.{u}}
    (hf : f ∈ M) {a : ZFSet.{u}} {p : ZFSet.{u} → Prop} :
    (∃ b, ∃ _ : b ∈ M, ZFSet.pair a b ∈ f ∧ p b) ↔ ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ f ∧ p b :=
  ⟨fun ⟨b, _, hb, hp⟩ ↦ ⟨b, hb, hp⟩,
    fun ⟨b, hb, hp⟩ ↦ ⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hb hf), hb, hp⟩⟩

private theorem realize_pair_step_eq
    {x f : M} {φ : Language.set.Formula (Empty ⊕ Fin 3)}
    {B : ZFSet.{u}} {p : ZFSet.{u} → Prop} (hpB : ∀ {t}, p t → t ∈ B)
    (hreal : ∀ z : M, φ.Realize (Sum.elim Empty.elim ![x, f, z]) ↔
      ∀ t : ZFSet.{u}, t ∈ (z : ZFSet.{u}) ↔ p t)
    (hsep : B.sep p ∈ M) :
    ∃! z : M, φ.Realize (Sum.elim Empty.elim ![x, f, z]) := by
  refine ⟨⟨B.sep p, hsep⟩, (hreal _).2 fun t ↦ ZFSet.mem_sep.trans (and_iff_right_of_imp hpB),
    fun z hz ↦ Subtype.ext (ZFSet.ext fun t ↦ ?_)⟩
  rw [(hreal z).1 hz t, ZFSet.mem_sep, and_iff_right_of_imp hpB]

/-! ### Rank -/

private theorem IsTransitive.realize_rankStepFormula (hM : M.IsTransitive) (x f y : M) :
    set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        (∃ a ∈ (x : ZFSet.{u}), ZFSet.pair a t ∈ (f : ZFSet.{u})) ∨
        ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b := by
  rw [set.rankStepFormula, Formula.Realize]
  simp only [realize_all, BoundedFormula.realize_iff, realize_sup, realize_exMem, realize_ex,
    realize_inf, realize_rel₂, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one, snoc_fin3_zero, snoc_fin3_one,
    snoc_fin3_two, Subtype.exists, Subtype.forall,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ h t⟩
  by_cases ht : t ∈ M
  · exact h t ht
  · refine ⟨fun hty ↦ (ht (hM.mem_trans hty y.prop)).elim, ?_⟩
    rintro (⟨_, _, hab⟩ | ⟨_, _, _, hab, htb⟩)
    · exact (ht (hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop))).elim
    · exact (ht (hM.mem_trans htb (hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop)))).elim

private theorem IsTransitive.rankStepFormula_existsUnique (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (x f : M) : ∃! y : M, set.rankStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) := by
  let B : ZFSet.{u} := ZFSet.sUnion (ZFSet.sUnion f) ∪ ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion f))
  have hBM : B ∈ M := hM.union_mem (hM.sUnion_mem (hM.sUnion_mem f.prop))
    (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop)))
  let p (t : ZFSet.{u}) : Prop :=
    (∃ a ∈ (x : ZFSet.{u}), ZFSet.pair a t ∈ (f : ZFSet.{u})) ∨
    ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b
  have hpB {t : ZFSet.{u}} (ht : p t) : t ∈ B :=
    ht.elim
      (fun ⟨_, _, hab⟩ ↦ ZFSet.mem_union.2 (.inl (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab)))
      (fun ⟨_, _, _, hab, htb⟩ ↦ ZFSet.mem_union.2
        (.inr (ZFSet.mem_sUnion_of_mem htb (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab))))
  let ψ : Language.set.Formula (Fin 2 ⊕ Fin 1) :=
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1)]
        set.pairMemFormula).exMem (Term.var (Sum.inl (Sum.inl 0))) ⊔
      (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl 1)]
        set.pairMemFormula ⊓ mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &1)).exMem
        (Term.var (Sum.inl (Sum.inl 0)))
  refine realize_pair_step_eq hpB (hM.realize_rankStepFormula x f) ?_
  refine hM.sep_mem_of_formula ψ ![x, f] hBM fun t _ ↦ ?_
  rw [Formula.Realize]
  simp only [ψ, p, realize_sup, realize_exMem, realize_ex, realize_inf, realize_rel₂,
    relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one, Subtype.exists,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]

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
  have h := hFrec (v 0) (v 1); rw [sum_elim_empty_fin2] at h
  simpa [set.rankFormula, Formula.realize_relabel, Subtype.ext_iff, hM.rank_fun_eq hF] using h

/-! ### Transitive closure -/

private theorem IsTransitive.realize_transitiveClosureStepFormula (hM : M.IsTransitive)
    (x f y : M) :
    set.transitiveClosureStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        t ∈ (x : ZFSet.{u}) ∨
        ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b := by
  rw [set.transitiveClosureStepFormula, Formula.Realize]
  simp only [realize_all, BoundedFormula.realize_iff, realize_sup, realize_exMem, realize_ex,
    realize_inf, realize_rel₂, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one, snoc_fin3_zero, snoc_fin3_one,
    snoc_fin3_two, Subtype.exists, Subtype.forall,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ h t⟩
  by_cases ht : t ∈ M
  · exact h t ht
  · refine ⟨fun hty ↦ (ht (hM.mem_trans hty y.prop)).elim, ?_⟩
    rintro (htx | ⟨_, _, _, hab, htb⟩)
    · exact (ht (hM.mem_trans htx x.prop)).elim
    · exact (ht (hM.mem_trans htb (hM.mem_of_pair_mem_right (hM.mem_trans hab f.prop)))).elim

private theorem IsTransitive.transitiveClosureStepFormula_existsUnique (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (x f : M) :
    ∃! y : M, set.transitiveClosureStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) := by
  let B : ZFSet.{u} := (x : ZFSet.{u}) ∪ ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion f))
  have hBM : B ∈ M := hM.union_mem x.prop (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop)))
  let p (t : ZFSet.{u}) : Prop :=
    t ∈ (x : ZFSet.{u}) ∨
    ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ∈ b
  have hpB {t : ZFSet.{u}} (ht : p t) : t ∈ B :=
    ht.elim (fun htx ↦ ZFSet.mem_union.2 (.inl htx))
      (fun ⟨_, _, _, hab, htb⟩ ↦ ZFSet.mem_union.2
        (.inr (ZFSet.mem_sUnion_of_mem htb (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab))))
  let ψ : Language.set.Formula (Fin 2 ⊕ Fin 1) :=
    mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inl 0))) ⊔
      (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl 1)]
        set.pairMemFormula ⊓ mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &1)).exMem
        (Term.var (Sum.inl (Sum.inl 0)))
  refine realize_pair_step_eq hpB (hM.realize_transitiveClosureStepFormula x f) ?_
  refine hM.sep_mem_of_formula ψ ![x, f] hBM fun t _ ↦ ?_
  rw [Formula.Realize]
  simp only [ψ, p, realize_sup, realize_exMem, realize_ex, realize_inf, realize_rel₂,
    relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one, Subtype.exists,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]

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
  have h := hFrec (v 0) (v 1); rw [sum_elim_empty_fin2] at h
  simpa [set.transitiveClosureFormula, Formula.realize_relabel, Subtype.ext_iff,
    hM.transitiveClosure_fun_eq hF] using h

/-! ### Cumulative hierarchy `V_α ∩ M` -/

private theorem IsTransitive.realize_vonNeumannStepFormula (hM : M.IsTransitive) (x f y : M) :
    set.vonNeumannStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) ↔
      ∀ t : ZFSet.{u}, t ∈ (y : ZFSet.{u}) ↔
        t ∈ M ∧ ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u},
          ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ⊆ b := by
  rw [set.vonNeumannStepFormula, Formula.Realize]
  simp only [realize_all, BoundedFormula.realize_iff, realize_exMem, realize_ex, realize_inf,
    relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, hM.realize_subsetFormula,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.snoc_zero, snoc_fin2_zero, snoc_fin2_one,
    snoc_fin3_zero, snoc_fin3_one, snoc_fin3_two, Subtype.exists, Subtype.forall,
    hM.exists_mem_class_iff x.prop, hM.exists_pair_right_iff f.prop]
  refine ⟨fun h t ↦ ?_, fun h t ht ↦ by simpa [ht] using h t⟩
  by_cases ht : t ∈ M
  · simpa [ht] using h t ht
  · exact ⟨fun hty ↦ (ht (hM.mem_trans hty y.prop)).elim, fun ⟨htM, _⟩ ↦ (ht htM).elim⟩

private theorem IsTransitive.vonNeumannStepFormula_existsUnique (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (x f : M) :
    ∃! y : M, set.vonNeumannStepFormula.Realize (Sum.elim Empty.elim ![x, f, y]) := by
  let B : ZFSet.{u} := (ZFSet.powerset (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion f)))).sep (· ∈ M)
  have hBM : B ∈ M := hM.sep_powerset_mem (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem f.prop)))
  let p (t : ZFSet.{u}) : Prop :=
    t ∈ M ∧ ∃ a ∈ (x : ZFSet.{u}), ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ (f : ZFSet.{u}) ∧ t ⊆ b
  have hpB {t : ZFSet.{u}} (ht : p t) : t ∈ B :=
    ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun _ hu ↦
      let ⟨_, _, _, _, hab, htb⟩ := ht
      ZFSet.mem_sUnion_of_mem (htb hu) (ZFSet.mem_sUnion_sUnion_of_pair_mem_right hab), ht.1⟩
  let ψ : Language.set.Formula (Fin 2 ⊕ Fin 1) :=
    (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inl 1)]
      set.pairMemFormula ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 1]
        (set.subsetFormula 0 1))).exMem (Term.var (Sum.inl (Sum.inl 0)))
  refine realize_pair_step_eq hpB (hM.realize_vonNeumannStepFormula x f) ?_
  refine hM.sep_mem_of_formula ψ ![x, f] hBM fun t _ ↦ ?_
  rw [Formula.Realize]
  simp only [ψ, p, t.prop, true_and, realize_exMem, realize_ex, realize_inf, relMap_mem,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Formula.boundedFormula_realize_relabel,
    hM.realize_pairMemFormula, hM.realize_subsetFormula, Function.comp_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.snoc_zero,
    snoc_fin2_zero, snoc_fin2_one, Subtype.exists, hM.exists_mem_class_iff x.prop,
    hM.exists_pair_right_iff f.prop]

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
  have h := hFrec (v 0) (v 1); rw [sum_elim_empty_fin2] at h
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
  rw [ZFClass.realize_univ_iff, ZFClass.isTransitive_univ.realize_rankFormula]

/-- In the universe of sets, `set.transitiveClosureFormula` holds at `(x, y)` exactly when
`y = ZFSet.transitiveClosure x`. -/
@[simp]
theorem realize_transitiveClosureFormula (v : Fin 2 → ZFSet.{u}) :
    set.transitiveClosureFormula.Realize v ↔ v 1 = transitiveClosure (v 0) := by
  rw [ZFClass.realize_univ_iff, ZFClass.isTransitive_univ.realize_transitiveClosureFormula]

/-- In the universe of sets, `set.vonNeumannFormula` holds at `(x, y)` exactly when
`y = V_(rank x)`. -/
@[simp]
theorem realize_vonNeumannFormula_rank (v : Fin 2 → ZFSet.{u}) :
    set.vonNeumannFormula.Realize v ↔ v 1 = V_ (rank (v 0)) := by
  rw [ZFClass.realize_univ_iff, ZFClass.isTransitive_univ.realize_vonNeumannFormula_rank]
  simp [ZFSet.ext_iff]

/-- In the universe of sets, `set.vonNeumannFormula` holds at `(α.toZFSet, y)` exactly when
`y = V_α`. -/
theorem realize_vonNeumannFormula (α : Ordinal.{u}) (y : ZFSet.{u}) :
    set.vonNeumannFormula.Realize ![α.toZFSet, y] ↔ y = V_ α := by
  simp [realize_vonNeumannFormula_rank, Ordinal.rank_toZFSet]

end ZFSet
