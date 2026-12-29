/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Crossed cocycles on a presented group

Let `Γ` be the group with generators indexed by `I` and a set of relators, and let `Γ` act on a
group `H`. A crossed cocycle on the free group on `I` is a family of elements of `H`, its values at
the generators. This file proves that a crossed cocycle on `Γ` is such a family with the property
that the cocycle on the free group has the value one at each relator. So the crossed cocycles on `Γ`
are the solutions of one equation in `H` for each relator. This is the statement for points of the
presentation of the scheme of crossed cocycles.

The main point is that a crossed cocycle with the value one at a set of elements that act trivially
on `H` has the value one on the normal subgroup that they generate
(`TauCeti.CrossedCocycle.forall_mem_normalClosure_iff`).

The case of the discrete tame group is in `TauCeti.GroupTheory.CrossedCocycle.Tame`.

## Main declarations

* `TauCeti.CrossedCocycle.presentedGroupEquiv`: crossed cocycles on a presented group.
* `TauCeti.CrossedCocycle.smul_eq_iff_forall_presentedGroup_of`: gauge equivalence on the values at
  the generators.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*, §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

namespace TauCeti.CrossedCocycle

variable {H : Type*} [Group H] {I : Type*} {rels : Set (FreeGroup I)}

/-- **Crossed cocycles on a presented group.** They are the families of elements of `H` such that
the corresponding cocycle on the free group has the value one at each relator. -/
noncomputable def presentedGroupEquiv {α : PresentedGroup rels →* MulAut H} :
    CrossedCocycle α ≃ {x : I → H // ∀ r ∈ rels,
      (ofFreeGroup x : CrossedCocycle (α.comp (PresentedGroup.mk rels))) r = 1} :=
  (inflateEquiv (P := Subgroup.normalClosure rels) (α := α.comp (PresentedGroup.mk rels))
    -- `PresentedGroup rels` is by definition the quotient of `FreeGroup I` by the normal closure,
    -- and `PresentedGroup.mk rels` is the quotient map.
    (α' := α) fun _ ↦ rfl).trans
    (freeGroupEquiv.subtypeEquiv fun c ↦ by
      rw [forall_mem_normalClosure_iff c fun r hr ↦ by
        rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, _root_.map_one],
        ofFreeGroup_freeGroupEquiv])

@[simp]
theorem coe_presentedGroupEquiv_apply {α : PresentedGroup rels →* MulAut H} (c : CrossedCocycle α)
    (i : I) : (presentedGroupEquiv c : I → H) i = c (.of i) :=
  -- By definition, `presentedGroupEquiv` is `inflateEquiv` followed by `freeGroupEquiv`, and
  -- `PresentedGroup.of i` is the class of `FreeGroup.of i`. `simp` cannot do these steps, because
  -- `PresentedGroup rels` is the quotient of the free group only after unfolding.
  (freeGroupEquiv_apply _ i).trans
    ((congrArg (fun d : CrossedCocycle _ ↦ d (FreeGroup.of i)) (coe_inflateEquiv_apply _ c)).trans
      (inflate_apply _ c (FreeGroup.of i)))

@[simp]
theorem presentedGroupEquiv_symm_apply_of {α : PresentedGroup rels →* MulAut H}
    (x : {x : I → H // ∀ r ∈ rels,
      (ofFreeGroup x : CrossedCocycle (α.comp (PresentedGroup.mk rels))) r = 1}) (i : I) :
    (presentedGroupEquiv (α := α)).symm x (.of i) = x.val i := by
  rw [← coe_presentedGroupEquiv_apply, Equiv.apply_symm_apply]

/-- **Gauge equivalence on a presented group.** An element `h` carries the crossed cocycle `c` to
`c'` if and only if it does so for the values at the generators. -/
theorem smul_eq_iff_forall_presentedGroup_of {α : PresentedGroup rels →* MulAut H} (h : H)
    (c c' : CrossedCocycle α) :
    h • c = c' ↔ ∀ i, h * c (.of i) * (α (.of i) h)⁻¹ = c' (.of i) := by
  rw [smul_eq_iff_of_closure_eq_top (PresentedGroup.closure_range_of rels), Set.forall_mem_range]

end TauCeti.CrossedCocycle
