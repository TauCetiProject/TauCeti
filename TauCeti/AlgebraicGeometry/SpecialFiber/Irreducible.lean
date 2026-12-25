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
# Irreducible special fibres

Let `X` be an integral locally Noetherian scheme over a local ring `R` of dimension at most one,
whose generic point lies outside the special fibre. The components of the special fibre are the
closures of the codimension-one points of `X` lying over the closed point
(`AlgebraicGeometry.Scheme.Hom.biUnion_closure_eq_preimage_closedPoint`). This file treats the
case of an irreducible special fibre `X_s`, as for a smooth model with geometrically irreducible
fibres, such as the projective line over a discrete valuation ring.

* There is at most one component, and its closure is the whole special fibre
  (`AlgebraicGeometry.Scheme.Hom.closure_eq_preimage_closedPoint_of_irreducibleSpace` and
  `AlgebraicGeometry.Scheme.Hom.subsingleton_toFinset_finite_setOf_base_eq_closedPoint`). The
  intersection matrix of such a special fibre is indexed by a subsingleton.
* If `X_s` is moreover reduced, the reduced component is the scheme-theoretic special fibre: its
  vanishing ideal is the ideal sheaf of `X_s`
  (`AlgebraicGeometry.Scheme.Hom.vanishingIdeal_closure_eq_ker_specialFiberι`).
* At a point where `X_s` has a regular local ring and `X`, say, a Noetherian one, the closure of
  any point of `X_s` specializing to it, such as the component, has order one; the special fibre
  need not be irreducible here
  (`AlgebraicGeometry.Scheme.Hom.stalkOrder_vanishingIdeal_closure_specialFiberι_eq_one`).

These are the inputs that the intersection theory of a regular model with irreducible special
fibre, and of its blowups at rational points, needs about the model itself.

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

section IrreducibleFiber

variable [Ring.DimensionLEOne R] [IsIntegral X] [IsLocallyNoetherian X]
  [IrreducibleSpace (specialFiber R toBase).left]
  (hη : toBase (genericPoint X) ≠ closedPoint R)

include hη in
/-- **The component of an irreducible special fibre is all of it.** If the special fibre is
irreducible, the closure of a codimension-one point lying over the closed point is the whole
special fibre. -/
theorem closure_eq_preimage_closedPoint_of_irreducibleSpace (x : CodimensionOnePoint X)
    (hx : toBase x = closedPoint R) :
    closure {(x : X)} = toBase ⁻¹' {closedPoint R} := by
  have hR := toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
  have hS : IsClosed (toBase ⁻¹' {closedPoint R}) :=
    (isClosed_singleton_closedPoint R).preimage toBase.continuous
  -- The special fibre is irreducible and closed, so it has a generic point `ξ`.
  have hirr : IsIrreducible (toBase ⁻¹' {closedPoint R}) := by
    rw [← range_specialFiberι R toBase, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (specialFiberι R toBase).continuous.continuousOn
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hirr hS
  -- As `x` is maximal in the special fibre and `ξ` generalizes it, `x` generalizes `ξ`.
  have hmax := (toBase.maximal_base_eq_closedPoint_iff hR hη).mpr ⟨hx, x.property⟩
  have hxξ : (x : X) ⤳ ξ := hmax.2 (show toBase ξ = closedPoint R from hξ.mem)
    (hξ.specializes (show (x : X) ∈ toBase ⁻¹' {closedPoint R} from hx))
  refine subset_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hx) hS) ?_
  rw [← hξ.def]
  exact hxξ.closure_subset

omit [IsLocallyNoetherian X] in
/-- **An irreducible special fibre has at most one component.** The finite set of
codimension-one points of `X` lying over the closed point, which indexes the components of the
special fibre and its intersection matrix, is a subsingleton when the special fibre is
irreducible. -/
theorem subsingleton_toFinset_finite_setOf_base_eq_closedPoint [IsNoetherian X] :
    Subsingleton (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset := by
  refine ⟨fun i j ↦ Subtype.ext (Subtype.ext ?_)⟩
  have hi := (Set.Finite.mem_toFinset _).mp i.property
  have hj := (Set.Finite.mem_toFinset _).mp j.property
  refine (inseparable_iff_closure_eq.mpr ?_).eq
  rw [toBase.closure_eq_preimage_closedPoint_of_irreducibleSpace hη _ hi,
    toBase.closure_eq_preimage_closedPoint_of_irreducibleSpace hη _ hj]

variable [IsReduced (specialFiber R toBase).left]

include hη in
/-- **The reduced component of an irreducible reduced special fibre is the special fibre.** If the
special fibre is irreducible and reduced, the vanishing ideal of its component, the closure of a
codimension-one point lying over the closed point, is the ideal sheaf of the special fibre. -/
theorem vanishingIdeal_closure_eq_ker_specialFiberι (x : CodimensionOnePoint X)
    (hx : toBase x = closedPoint R) :
    vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ = (specialFiberι R toBase).ker := by
  rw [(specialFiberι R toBase).ker_eq_vanishingIdeal_closure_range]
  congr 1
  ext1
  rw [TopologicalSpace.Closeds.coe_closure, range_specialFiberι]
  exact (toBase.closure_eq_preimage_closedPoint_of_irreducibleSpace hη x hx).trans
    ((isClosed_singleton_closedPoint R).preimage toBase.continuous).closure_eq.symm

end IrreducibleFiber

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
