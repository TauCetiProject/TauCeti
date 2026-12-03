/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Cancelling an initial adjoint in the walking adjunction

Prepending `f` detects equality of cells from `minus` to `plus`, and prepending
`g` detects equality of cells from `plus` to `minus`. These reduce mixed-cell
equations to equations between endopaths at `plus` and `minus`, respectively.
The endomorphism categories have augmented-simplex models.

Every mixed path starting at `minus` begins with `g`, while every mixed path
starting at `plus` begins with `f`. The hom-category adjunction therefore has
componentwise split counit and unit, respectively. These splittings give
faithfulness of the two precomposition functors. No natural splitting is asserted.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory

/-- The counit of the precomposition adjunction splits on every path from
`minus` to `plus`, since each such path starts with `g`. -/
instance (p : minus ⟶ plus) :
    IsSplitEpi ((adjunction.precomp plus).counit.app p) := by
  obtain ⟨q, rfl⟩ : ∃ q : plus ⟶ plus, g ≫ q = p := by
    have hp : p.length ≠ 0 := fun h ↦ WalkingAdjunctionQuiver.Obj.noConfusion
      (p.eq_of_length_zero h)
    obtain ⟨_, e, q, hpq, _⟩ := p.length_ne_zero_iff_eq_comp.mp hp
    cases e
    exact ⟨q, hpq.symm⟩
  exact IsSplitEpi.mk' {
    section_ := (precomp plus g).map ((adjunction.precomp plus).unit.app q)
    id := (adjunction.precomp plus).left_triangle_components q }

/-- Prepending `f` detects equality of cells from `minus` to `plus`.
Use `Functor.map_injective` to cancel this left whiskering. -/
instance : (precomp plus f).Faithful :=
  (adjunction.precomp plus).faithful_R_of_epi_counit_app

/-- The unit of the precomposition adjunction splits on every path from
`plus` to `minus`, since each such path starts with `f`. -/
instance (p : plus ⟶ minus) :
    IsSplitMono ((adjunction.precomp minus).unit.app p) := by
  obtain ⟨q, rfl⟩ : ∃ q : minus ⟶ minus, f ≫ q = p := by
    have hp : p.length ≠ 0 := fun h ↦ WalkingAdjunctionQuiver.Obj.noConfusion
      (p.eq_of_length_zero h)
    obtain ⟨_, e, q, hpq, _⟩ := p.length_ne_zero_iff_eq_comp.mp hp
    cases e
    exact ⟨q, hpq.symm⟩
  exact IsSplitMono.mk' {
    retraction := (precomp minus f).map ((adjunction.precomp minus).counit.app q)
    id := (adjunction.precomp minus).right_triangle_components q }

/-- Prepending `g` detects equality of cells from `plus` to `minus`.
Use `Functor.map_injective` to cancel this left whiskering. -/
instance : (precomp minus g).Faithful :=
  (adjunction.precomp minus).faithful_L_of_mono_unit_app

end TauCeti.WalkingAdjunction
