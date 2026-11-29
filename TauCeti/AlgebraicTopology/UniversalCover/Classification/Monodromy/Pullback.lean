/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Monodromy.Classes
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pullback
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path

/-!
# Monodromy classes of pulled-back covers

Pulling a connected cover back along a homeomorphism `h : X ≃ₜ Y` with `h x = y` precomposes its
numbered monodromy with the induced isomorphism `π₁(X, x) ≃* π₁(Y, y)`
(`TauCeti.ConnectedFiberNumberedCover.permCongrHom_comp_monodromyPerm_pullback`), so on conjugacy
classes the monodromy class of the pullback is the pullback of the monodromy class
(`TauCeti.ConnectedCoverClass.monodromyClass_pullback`).

For a self-homeomorphism `f` and a path `γ` from the basepoint `y` to `f y`, pulling back along
`f` while keeping the basepoint `y` combines this with the change of basepoint along `γ`
(`TauCeti.ConnectedCoverClass.monodromyClass_basepointChange`): the monodromy class is pulled back
along the automorphism `Homeomorph.homeomorphMulAutOfPath f γ` of `π₁(Y, y)`, which is the image
loop read back along `γ` (`Homeomorph.homeomorphMulAutOfPath_apply`). This is the geometric side
of the equivariance of monodromy for mapping classes.

## Main declarations

* `TauCeti.ConnectedFiberNumberedCover.monodromyRepresentation_pullback`: the numbered monodromy of
  a pullback.
* `TauCeti.ConnectedCoverClass.monodromyClass_pullback`: the monodromy class of a pullback.
* `TauCeti.ConnectedCoverClass.monodromyClass_pullbackSelf`: the monodromy class of the pullback
  along a self-homeomorphism, at the original basepoint.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3 (change of base for
  covering spaces and the action of the fundamental group on a fibre).
* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012,
  §8.1 (the action of a homeomorphism on the fundamental group, read along a path).
-/

public section

namespace TauCeti

universe u

variable {X Y : TopCat.{u}} (h : X ≃ₜ Y) {x : X} {y : Y} (hx : h x = y) {n : ℕ}

/-- The numbered monodromy of a pullback is the numbered monodromy precomposed with the induced
isomorphism of fundamental groups
(`TauCeti.ConnectedFiberNumberedCover.permCongrHom_comp_monodromyPerm_pullback`). -/
theorem ConnectedFiberNumberedCover.monodromyRepresentation_pullback
    (c : ConnectedFiberNumberedCover y n) :
    (c.pullback h hx).monodromyRepresentation =
      c.monodromyRepresentation.comp
        (FundamentalGroup.homeomorphMulEquivOfEq h hx).toMonoidHom := by
  rw [monodromyRepresentation_def, monodromyRepresentation_def,
    permCongrHom_comp_monodromyPerm_pullback]

namespace ConnectedCoverClass

/-- **The monodromy class of a pullback is the pullback of the monodromy class** along the
isomorphism `π₁(X, x) ≃* π₁(Y, y)` induced by `h`. -/
theorem monodromyClass_pullback (C : ConnectedCoverClass y n) :
    (C.pullback h hx).monodromyClass =
      MonoidHom.ConjugacyClass.pullback (FundamentalGroup.homeomorphMulEquivOfEq h hx).toMonoidHom
        C.monodromyClass := by
  obtain ⟨N, rfl⟩ := ConnectedFiberNumberedCoverClass.forgetNumbering_surjective C
  obtain ⟨c, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective N
  rw [← ConnectedFiberNumberedCoverClass.forgetNumbering_pullback,
    ConnectedFiberNumberedCoverClass.pullback_mk, monodromyClass_forgetNumbering,
    monodromyClass_forgetNumbering, ConnectedFiberNumberedCoverClass.monodromyRepresentation_mk,
    ConnectedFiberNumberedCoverClass.monodromyRepresentation_mk,
    MonoidHom.ConjugacyClass.pullback_conjugacyClass,
    ConnectedFiberNumberedCover.monodromyRepresentation_pullback]

/-- **Monodromy class of the pullback along a self-homeomorphism.** Pulling a cover back along `f`
while keeping the basepoint `y` pulls its monodromy class back along the automorphism of
`π₁(Y, y)` induced by `f` and read back along any path `γ` from `y` to `f y`; the
connected-component membership needed to keep the basepoint is supplied by `γ`. -/
theorem monodromyClass_pullbackSelf {Y : Type u} [TopologicalSpace Y] {y : Y}
    (C : ConnectedCoverClass (X := TopCat.of Y) y n) (f : Y ≃ₜ Y) (γ : Path y (f y)) :
    (C.pullbackSelf f
        (pathComponent_subset_component y (mem_pathComponent_iff.2 ⟨γ⟩))).monodromyClass =
      MonoidHom.ConjugacyClass.pullback (f.homeomorphMulAutOfPath γ).toMonoidHom
        C.monodromyClass := by
  obtain ⟨c, rfl⟩ := mk_surjective C
  rw [pullbackSelf_mk, ← pullback_mk, ← basepointChange_mk,
    monodromyClass_pullback (X := TopCat.of Y) (Y := TopCat.of Y),
    monodromyClass_basepointChange (X := TopCat.of Y) (mk c) γ,
    ← MonoidHom.ConjugacyClass.pullback_comp]
  congr 1
  ext g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Homeomorph.homeomorphMulAutOfPath_apply, FundamentalGroup.homeomorphMulEquivOfEq_apply,
    FundamentalGroup.mapOfEq_rfl]

end ConnectedCoverClass

end TauCeti
