/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SpecialFiber.Components
public import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk.Regular

/-!
# Regular points of the special fibre

Let `X` be a scheme over a local ring `R`, and `X_s` its special fibre. This file studies the
closures of points of `X_s` at the points where `X_s` is regular.

## Main results

* `AlgebraicGeometry.Scheme.Hom.stalkOrder_vanishingIdeal_closure_specialFiberι_eq_one`: at a
  point where `X_s` has a regular local ring and `X`, say, a Noetherian one, which is a
  specialization of a point outside `X_s`, the closure of any point of `X_s` specializing to it has
  order one. This applies to the components of the special fibre; neither irreducibility of `X_s`
  nor regularity of `X` is needed.

## References

* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), the special fibre
  of a regular model.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- **The components of the special fibre have order one at its regular points.** Let `z` be a point
of the special fibre at which the special fibre has a regular local ring and its ideal in `𝒪_{X,z}`
is finitely generated, as it is when `𝒪_{X,z}` is Noetherian. Suppose that `z` is a specialization
of some point `η` outside the special fibre, such as the generic point of an irreducible `X`. Then
the closure, with its reduced structure, of any point `x` of the special fibre specializing to `z`
has order one at `z`: its ideal in `𝒪_{X,z}` is contained in the maximal ideal but not in its
square. This applies to the component of an irreducible special fibre, by
`AlgebraicGeometry.Scheme.Hom.closure_eq_preimage_closedPoint_of_irreducibleSpace`. -/
theorem stalkOrder_vanishingIdeal_closure_specialFiberι_eq_one {η x : X}
    (hη : toBase η ≠ closedPoint R) (hx : toBase x = closedPoint R)
    {z : (specialFiber R toBase).left} (hηz : η ⤳ specialFiberι R toBase z)
    (hxz : x ⤳ specialFiberι R toBase z)
    [IsRegularLocalRing ((specialFiber R toBase).left.presheaf.stalk z)]
    (hfg : ((specialFiberι R toBase).ker.stalkIdeal (specialFiberι R toBase z)).FG) :
    (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).stalkOrder (specialFiberι R toBase z) = 1 := by
  have := isClosedImmersion_specialFiberι R toBase
  refine le_antisymm ?_ ?_
  · refine (IdealSheafData.stalkOrder_anti
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hx) _).trans_eq
      ((specialFiberι R toBase).stalkOrder_ker_apply_eq_one_of_isRegularLocalRing z hfg
        fun h ↦ hη ?_)
    -- If the ideal of the special fibre vanished at `z`, it would vanish at `η`.
    have hg : η ∈ (specialFiberι R toBase).ker.support := by
      rw [IdealSheafData.mem_support_iff_stalkIdeal_ne_top,
        ← IdealSheafData.map_stalkSpecializes_stalkIdeal _ hηz, h, Ideal.map_bot]
      exact bot_ne_top
    exact ker_specialFiberι_le_vanishingIdeal_iff.mp
      (IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl) hg
  · rw [IdealSheafData.one_le_stalkOrder_iff, IdealSheafData.support_vanishingIdeal]
    exact hxz.mem_closure

end AlgebraicGeometry.Scheme.Hom
