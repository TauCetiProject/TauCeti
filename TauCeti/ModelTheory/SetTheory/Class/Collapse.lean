/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
public import TauCeti.SetTheory.ZFC.Class.Collapse

/-!
# The transitive collapse as an isomorphism of structures

Let `X` be a structure for the language of set theory whose membership is a well-founded, set-like
and extensional relation. The collapsing map `WellFounded.collapse` is then an isomorphism of
structures from `X` onto a transitive class of sets, so `X` satisfies the same formulas as that
class. This is how a well-founded model of set theory, such as an ultrapower of the universe, is
replaced by a transitive one. The transitive class is determined by `X`, and so is the isomorphism:
an isomorphism of structures between two transitive classes is the identity.

## Main declarations

* `WellFounded.collapseEquiv`: the collapse as an isomorphism of structures for the language of set
  theory.
* `ZFClass.IsTransitive.coe_equiv_apply`, `ZFClass.IsTransitive.eq_of_equiv`: transitive classes are
  rigid as structures for the language of set theory.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6
  (Theorem 6.15, the Mostowski collapsing theorem).
-/

public section

universe u v

open FirstOrder Language Structure

namespace WellFounded

variable {X : Type v} [Language.set.Structure X] {r : X → X → Prop} [WellFounded r]
  [∀ x, Small.{u} {y // r y x}]

/-- **Mostowski's collapsing theorem for structures**: if the membership of a structure `X` for the
language of set theory is an extensional relation `r`, well-founded and set-like, then the
collapsing map is an isomorphism of structures from `X` onto the range of the collapsing map, a
transitive class by `WellFounded.isTransitive_range_collapse`. -/
noncomputable def collapseEquiv (hr : ∀ v : Fin 2 → X, RelMap Language.mem v ↔ r (v 0) (v 1))
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    X ≃[Language.set] (Set.range (collapse.{u} r) : ZFClass.{u}) where
  toEquiv := (collapseRelIso hext).toEquiv
  map_rel' := by
    rintro _ ⟨⟩ v
    rw [ZFClass.relMap_mem, hr, Function.comp_apply, Function.comp_apply]
    exact (collapseRelIso hext).map_rel_iff

/-- The isomorphism `WellFounded.collapseEquiv` is the collapsing map. -/
@[simp]
theorem coe_collapseEquiv_apply (hr : ∀ v : Fin 2 → X, RelMap Language.mem v ↔ r (v 0) (v 1))
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    (collapseEquiv.{u} hr hext x : ZFSet.{u}) = collapse r x :=
  coe_collapseRelIso_apply hext x

/-- The inverse of the isomorphism `WellFounded.collapseEquiv` sends the collapse of `x` to `x`. -/
@[simp]
theorem collapseEquiv_symm_apply_collapse
    (hr : ∀ v : Fin 2 → X, RelMap Language.mem v ↔ r (v 0) (v 1))
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    (collapseEquiv.{u} hr hext).symm ⟨collapse r x, Set.mem_range_self x⟩ = x :=
  collapseRelIso_symm_apply_collapse hext x

end WellFounded

namespace ZFClass.IsTransitive

variable {C D : ZFClass.{u}}

/-- **Transitive classes are rigid**: an isomorphism of structures for the language of set theory
between two transitive classes is the identity. By `ZFClass.IsTransitive.eq_of_equiv` the classes
are then equal. -/
theorem coe_equiv_apply (hC : C.IsTransitive) (hD : D.IsTransitive) (e : C ≃[Language.set] D)
    (x : C) : (e x : ZFSet.{u}) = x := by
  simpa only [Language.Equiv.toMemRelIso_apply] using hC.coe_relIso_apply hD e.toMemRelIso x

/-- Two transitive classes that are isomorphic as structures for the language of set theory are
equal. -/
theorem eq_of_equiv (hC : C.IsTransitive) (hD : D.IsTransitive) (e : C ≃[Language.set] D) :
    C = D :=
  hC.eq_of_relIso hD e.toMemRelIso

end ZFClass.IsTransitive
