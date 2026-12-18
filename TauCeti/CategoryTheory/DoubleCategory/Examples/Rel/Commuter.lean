/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Commuter.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic

/-!
# Commuters in the double category of relations

In `TauCeti.RelDbl` every companion of a function `f` has the graph `fun x y => f x = y` as its
loose arrow (`TauCeti.RelDbl.companion_loose_eq_graphRel`). Hence the slide of a cell
`α : Cell R S f g` along companions compares `R ⊙ g_!`, relating `x` to `w` when `R x y` and
`g y = w` for some `y`, with `f_! ⊙ S`, relating `x` to `w` when `S (f x) w`. Since `RelDbl` is
flat and the comparison `R ⊙ g_! ⟶ f_! ⊙ S` always exists, `α` is a commuter iff every `w` with
`S (f x) w` is the image under `g` of some `y` with `R x y`
(`TauCeti.RelDbl.isCommuter_iff`).

## References

* E. Patterson, *Transposing cartesian and other structure in double categories*, Journal of Pure
  and Applied Algebra **230** (2026), no. 4, 108233
  ([arXiv:2404.08835v3](https://arxiv.org/abs/2404.08835v3)), Definition A.6 (arXiv version 3
  numbering).
-/

public section

universe u

namespace TauCeti

open _root_.CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

namespace RelDbl

/-- In `RelDbl` the loose arrow of any companion of `f` is the graph of `f`. -/
theorem companion_loose_eq_graphRel {X Y : RelDbl.{u}} {f : X ⟶ Y} (F : Companion f) :
    F.loose = graphRel f := by
  refine loose_ext fun x y => ⟨fun h => (graphRel_apply f x y).mpr (cell_apply F.counit h),
    fun h => ?_⟩
  rw [graphRel_apply] at h
  subst h
  simpa using cell_apply F.unit ((looseId_apply x x).mpr rfl)

/-- A cell `α : Cell R S f g` of relations is a commuter iff every `w` with `S (f x) w` is
`g y` for some `y` with `R x y`. -/
theorem isCommuter_iff {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W} {f : X ⟶ Z}
    {g : Y ⟶ W} (α : Cell R S f g) :
    IsCommuter α ↔ ∀ x w, S (f x) w → ∃ y, R x y ∧ g y = w := by
  rw [TauCeti.isCommuter_iff (Companion.choose f) (Companion.choose g) α,
    isIsoCell_iff_nonempty_inv, nonempty_cell_iff, companion_loose_eq_graphRel,
    companion_loose_eq_graphRel]
  simp only [IsIso.inv_id, id_apply, looseComp_apply, graphRel_apply, exists_eq_left']

end RelDbl

end TauCeti
