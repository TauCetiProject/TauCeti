/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.ModelTheory.SetTheory.Class.Rank
public import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# Examples of `V_α ∩ M` in transitive models of ZF

Two illustrations of the cumulative hierarchy computed inside a transitive class `M` satisfying ZF:

* For ordinals `α ≤ β`, cutting down `V_α` to `V_β` leaves `V_α` unchanged
  (`TauCeti.RecursionExample.vonNeumann_inter_eq_of_le`,
  `TauCeti.RecursionExample.sep_vonNeumann_eq_of_le`). In particular, when `V_β` satisfies ZF
  (for instance when `β = κ.ord` for an inaccessible cardinal `κ`) and `α < β`,
  `FirstOrder.Language.set.vonNeumannFormula` defines the true level `V_α` inside `V_β`
  (`TauCeti.RecursionExample.realize_vonNeumannFormula_vonNeumann`).
* For a countable transitive class `M` satisfying ZF, the set `V_(ω + 1) ∩ M` lies in `M`,
  satisfies `FirstOrder.Language.set.vonNeumannFormula` at `ω + 1` inside `M`, and is countable,
  whereas `V_(ω + 1)` itself is uncountable
  (`TauCeti.RecursionExample.vonNeumann_omega0_add_one_inter_countable`), so the hierarchy computed
  in `M` is the true one cut down to `M` rather than the true one.
-/

public section

universe u

open FirstOrder Language Cardinal Ordinal

namespace TauCeti.RecursionExample

/-- For ordinals `α ≤ β`, intersecting `V_α` with `V_β` leaves `V_α` unchanged. In particular,
this applies to `M = V_κ.ord` with `κ` inaccessible and `α < κ.ord`. -/
theorem vonNeumann_inter_eq_of_le {α β : Ordinal.{u}} (h : α ≤ β) :
    (ZFSet.vonNeumann α : Set ZFSet.{u}) ∩ (ZFSet.vonNeumann β : Set ZFSet.{u}) =
      (ZFSet.vonNeumann α : Set ZFSet.{u}) :=
  Set.inter_eq_left.2 fun _ hx ↦ ZFSet.mem_vonNeumann.2 ((ZFSet.mem_vonNeumann.1 hx).trans_le h)

/-- For ordinals `α ≤ β`, separating `V_α` by membership in `V_β` yields `V_α`. In particular,
this applies to `M = V_κ.ord` with `κ` inaccessible and `α < κ.ord`. -/
theorem sep_vonNeumann_eq_of_le {α β : Ordinal.{u}} (h : α ≤ β) :
    (ZFSet.vonNeumann α).sep (· ∈ (ZFSet.vonNeumann β : Set ZFSet.{u})) =
      ZFSet.vonNeumann α :=
  ZFSet.ext fun _ ↦ by
    simp only [ZFSet.mem_sep, SetLike.mem_coe, and_iff_left_iff_imp]
    exact fun hx ↦ ZFSet.mem_vonNeumann.2 ((ZFSet.mem_vonNeumann.1 hx).trans_le h)

/-- Whenever `V_β` satisfies ZF and `α < β`, `set.vonNeumannFormula` holds at `(α.toZFSet, y)` in
`V_β` exactly when `y = V_α`. In particular, this holds for `β = κ.ord` with `κ` inaccessible. -/
theorem realize_vonNeumannFormula_vonNeumann {β : Ordinal.{u}}
    [(ZFSet.vonNeumann β : ZFClass.{u}) ⊨ Theory.zf] {α : Ordinal.{u}} (hα : α < β)
    (y : (ZFSet.vonNeumann β : ZFClass.{u})) :
    set.vonNeumannFormula.Realize ![⟨α.toZFSet, ZFSet.toZFSet_mem_vonNeumann_iff.2 hα⟩, y] ↔
      (y : ZFSet.{u}) = ZFSet.vonNeumann α := by
  have hβ : ZFClass.IsTransitive (ZFSet.vonNeumann β : ZFClass.{u}) :=
    ZFClass.isTransitive_coe.2 (ZFSet.isTransitive_vonNeumann β)
  rw [hβ.realize_vonNeumannFormula (ZFSet.toZFSet_mem_vonNeumann_iff.2 hα),
    vonNeumann_inter_eq_of_le hα.le, SetLike.coe_set_eq]

/-- In any countable transitive class `M` satisfying ZF, the level `V_(ω + 1) ∩ M` belongs to `M`,
satisfies `set.vonNeumannFormula` at `(ω + 1).toZFSet` in `M`, is countable, and differs from the
uncountable set `V_(ω + 1)`. -/
theorem vonNeumann_omega0_add_one_inter_countable {M : ZFClass.{u}} (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (hcount : M.Countable) :
    ∃ hω : (ω + 1 : Ordinal.{u}).toZFSet ∈ M,
      let y := (ZFSet.vonNeumann (ω + 1)).sep (· ∈ M)
      ∃ hy : y ∈ M,
        set.vonNeumannFormula.Realize ![(⟨(ω + 1 : Ordinal.{u}).toZFSet, hω⟩ : M), (⟨y, hy⟩ : M)] ∧
        (y : Set ZFSet.{u}).Countable ∧
        ¬ (ZFSet.vonNeumann (ω + 1) : Set ZFSet.{u}).Countable ∧
        y ≠ ZFSet.vonNeumann (ω + 1) := by
  have hω0 : (ω : Ordinal.{u}).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_omega0]
    exact hM.omega_mem
  have hω : (ω + 1 : Ordinal.{u}).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]
    exact hM.insert_mem hω0 hω0
  have hunc : ¬ (ZFSet.vonNeumann (ω + 1) : Set ZFSet.{u}).Countable := by
    intro huc
    have hle : Cardinal.lift.{u + 1, u} (ZFSet.card (ZFSet.vonNeumann (ω + 1 : Ordinal.{u}))) ≤
        Cardinal.lift.{u + 1, u} ℵ₀ := by
      rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
      exact huc.le_aleph0
    rw [Cardinal.lift_le, ZFSet.card_vonNeumann_omega0_add 1, Cardinal.beth_one] at hle
    exact (Cardinal.cantor ℵ₀).not_ge hle
  refine ⟨hω, hM.sep_vonNeumann_mem hω, ?_, hcount.mono fun _ hx ↦ (ZFSet.mem_sep.1 hx).2,
    hunc, fun heq ↦ hunc (hcount.mono fun _ hx ↦ (ZFSet.mem_sep.1 (heq.symm ▸ hx)).2)⟩
  rw [hM.realize_vonNeumannFormula hω]
  ext x
  simp

end TauCeti.RecursionExample
