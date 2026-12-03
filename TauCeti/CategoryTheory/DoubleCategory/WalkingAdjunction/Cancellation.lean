/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Cancelling a final right adjoint in the walking adjunction

Postcomposition with `g` is faithful on the mixed hom-category from `plus` to
`minus`. Thus equations between mixed cells can be checked after appending `g`,
in the endomorphism category at `plus`. This lets comparisons with finite-ordinal
models reduce their mixed-cell inverse laws to equations between endocells.

Every path from `plus` to `minus` ends in `f`, so it lies in the object image of
postcomposition with `f`. The adjunction triangle splits the counit at each such
path. Faithfulness then follows from Mathlib's criterion for a right adjoint
with epimorphic counit components. The splitting is only componentwise; no
natural splitting of the counit is asserted.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory

/-- Appending `f` is a bijection from positive endopaths to mixed paths. -/
theorem postcomp_f_obj_bijective : Function.Bijective (postcomp plus f).obj := by
  constructor
  · exact Quiver.Path.comp_injective_left f
  · intro p
    refine ⟨WalkingAdjunctionQuiver.plusLoop (p.length / 2), ?_⟩
    -- The named boundaries are the generating quiver objects; composition is
    -- path concatenation, and f is the singleton of Arrow.f.
    have hp : WalkingAdjunctionQuiver.normalPath .plus .minus (p.length / 2) = p :=
      p.walkingAdjunction_normalPath_length_div_two
    rw [WalkingAdjunctionQuiver.normalPath_plus_minus] at hp
    exact (Quiver.Path.comp_toPath_eq_cons (V := WalkingAdjunctionQuiver.Obj)
      (WalkingAdjunctionQuiver.plusLoop (p.length / 2)) WalkingAdjunctionQuiver.Arrow.f).trans hp

/-- The hom-category counit splits at every mixed path, since that path ends in
the left adjoint `f`. -/
instance (p : plus ⟶ minus) :
    IsSplitEpi ((adjunction.postcomp plus).counit.app p) := by
  obtain ⟨q, rfl⟩ := postcomp_f_obj_bijective.surjective p
  exact IsSplitEpi.mk' {
    section_ := (postcomp plus f).map ((adjunction.postcomp plus).unit.app q)
    id := (adjunction.postcomp plus).left_triangle_components q }

/-- Appending `g` detects equality of cells between paths from `plus` to `minus`.
Use the standard `Functor.map_injective` API to cancel this whiskering. -/
instance : (postcomp plus g).Faithful :=
  (adjunction.postcomp plus).faithful_R_of_epi_counit_app

end TauCeti.WalkingAdjunction
