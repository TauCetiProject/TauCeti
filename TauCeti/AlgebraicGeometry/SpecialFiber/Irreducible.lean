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

Let `X` be an irreducible scheme over a local ring `R` whose generic point lies outside the special
fibre. The closures of the codimension-one points of `X` lying over the closed point are components
of the special fibre, and they are all of them if `X` is locally Noetherian and `R` has dimension at
most one (`AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_iff`). This file treats the
case of an irreducible special fibre `X_s`, as for a smooth model with geometrically irreducible
fibres, such as the projective line over a discrete valuation ring.

* The closure of such a codimension-one point is the whole special fibre
  (`AlgebraicGeometry.Scheme.Hom.closure_eq_preimage_closedPoint_of_irreducibleSpace`), so there is
  at most one (`AlgebraicGeometry.Scheme.Hom.subsingleton_setOf_base_eq_closedPoint`). The
  intersection matrix of such a special fibre is indexed by a subsingleton
  (`AlgebraicGeometry.Scheme.Hom.subsingleton_toFinset_finite_setOf_base_eq_closedPoint`).
* If `X_s` is moreover reduced, the reduced component is the scheme-theoretic special fibre: its
  vanishing ideal is the ideal sheaf of `X_s`
  (`AlgebraicGeometry.Scheme.Hom.vanishingIdeal_closure_eq_ker_specialFiberι`).
* Consequently, at a point of `X_s` where both `X_s` and `X` have regular local rings, the
  component has order one: a local equation of it is part of a regular system of parameters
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
  [IrreducibleSpace (specialFiber R toBase).left]

section IrreducibleSpace

variable [IrreducibleSpace X] (hη : toBase (genericPoint X) ≠ closedPoint R)

include hη in
/-- **The component of an irreducible special fibre is all of it.** Let `X` be an irreducible scheme
over a local ring whose generic point does not lie in the special fibre. If the special fibre is
irreducible, the closure of a codimension-one point of `X` lying over the closed point is the whole
special fibre. -/
theorem closure_eq_preimage_closedPoint_of_irreducibleSpace (x : CodimensionOnePoint X)
    (hx : toBase x = closedPoint R) :
    closure {(x : X)} = toBase ⁻¹' {closedPoint R} := by
  have hS : IsClosed (toBase ⁻¹' {closedPoint R}) :=
    (isClosed_singleton_closedPoint R).preimage toBase.continuous
  -- The special fibre is irreducible and closed, so it has a generic point `ξ`.
  have hirr : IsIrreducible (toBase ⁻¹' {closedPoint R}) := by
    rw [← range_specialFiberι R toBase, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (specialFiberι R toBase).continuous.continuousOn
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hirr hS
  -- As `x` is maximal in the special fibre and `ξ` generalizes it, `x` generalizes `ξ`.
  have hmax := toBase.maximal_base_eq_closedPoint_of_coheight_eq_one hη hx x.property
  have hxξ : (x : X) ⤳ ξ := hmax.2 (show toBase ξ = closedPoint R from hξ.mem)
    (hξ.specializes (show (x : X) ∈ toBase ⁻¹' {closedPoint R} from hx))
  refine subset_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hx) hS) ?_
  rw [← hξ.def]
  exact hxξ.closure_subset

include hη in
/-- **An irreducible special fibre contains at most one codimension-one point.** Let `X` be an
irreducible scheme over a local ring whose generic point does not lie in the special fibre. If the
special fibre is irreducible, at most one codimension-one point of `X` lies over the closed
point. -/
theorem subsingleton_setOf_base_eq_closedPoint :
    {x : CodimensionOnePoint X | toBase x = closedPoint R}.Subsingleton := by
  refine fun x hx y hy ↦ Subtype.ext (inseparable_iff_closure_eq.mpr ?_).eq
  rw [toBase.closure_eq_preimage_closedPoint_of_irreducibleSpace hη _ hx,
    toBase.closure_eq_preimage_closedPoint_of_irreducibleSpace hη _ hy]

include hη in
/-- **The reduced component of an irreducible reduced special fibre is the special fibre.** Let
`X` be an irreducible scheme over a local ring whose generic point does not lie in the special
fibre. If the special fibre is irreducible and reduced, the vanishing ideal of its component, the
closure of a codimension-one point of `X` lying over the closed point, is the ideal sheaf of the
special fibre. -/
theorem vanishingIdeal_closure_eq_ker_specialFiberι [IsReduced (specialFiber R toBase).left]
    (x : CodimensionOnePoint X) (hx : toBase x = closedPoint R) :
    vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ = (specialFiberι R toBase).ker := by
  rw [(specialFiberι R toBase).ker_eq_vanishingIdeal_closure_range]
  congr 1
  ext1
  rw [TopologicalSpace.Closeds.coe_closure, range_specialFiberι]
  exact (toBase.closure_eq_preimage_closedPoint_of_irreducibleSpace hη x hx).trans
    ((isClosed_singleton_closedPoint R).preimage toBase.continuous).closure_eq.symm

include hη in
/-- **The component of an irreducible reduced special fibre has order one at regular points.**
Let `X` be an irreducible scheme over a local ring whose generic point does not lie in the special
fibre. Let the special fibre be irreducible and reduced, let `x` be a codimension-one point of `X`
lying over the closed point, and let `z` be a point of the special fibre at which both the special
fibre and `X` have regular local rings. Then the closure of `x`, which is the component of the
special fibre, has order one at `z`: its local equation lies in the maximal ideal of `𝒪_{X,z}` but
not in its square. -/
theorem stalkOrder_vanishingIdeal_closure_specialFiberι_eq_one
    [IsReduced (specialFiber R toBase).left] (x : CodimensionOnePoint X)
    (hx : toBase x = closedPoint R) (z : (specialFiber R toBase).left)
    [IsRegularLocalRing (X.presheaf.stalk (specialFiberι R toBase z))]
    [IsRegularLocalRing ((specialFiber R toBase).left.presheaf.stalk z)] :
    (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).stalkOrder
      (specialFiberι R toBase z) = 1 := by
  rw [toBase.vanishingIdeal_closure_eq_ker_specialFiberι hη x hx]
  have := isClosedImmersion_specialFiberι R toBase
  refine (specialFiberι R toBase).stalkOrder_ker_apply_eq_one_of_isRegularLocalRing z ?_
  -- If the ideal of the special fibre vanished at `z`, it would vanish at the generic point.
  intro h
  have hg : genericPoint X ∈ (specialFiberι R toBase).ker.support := by
    rw [IdealSheafData.mem_support_iff_stalkIdeal_ne_top,
      ← IdealSheafData.map_stalkSpecializes_stalkIdeal _ (genericPoint_specializes _), h,
      Ideal.map_bot]
    exact bot_ne_top
  have hsub : ((specialFiberι R toBase).ker.support : Set X) ⊆ toBase ⁻¹' {closedPoint R} := by
    rw [support_ker, range_specialFiberι R toBase]
    exact closure_minimal subset_rfl
      ((isClosed_singleton_closedPoint R).preimage toBase.continuous)
  exact hη (hsub hg)

end IrreducibleSpace

/-- Let `X` be an integral Noetherian scheme over a local ring whose nonzero primes are maximal, and
let its generic point not lie in the special fibre. The finite set of codimension-one points of `X`
lying over the closed point, which indexes the components of the special fibre and its intersection
matrix, is a subsingleton when the special fibre is irreducible. -/
theorem subsingleton_toFinset_finite_setOf_base_eq_closedPoint [Ring.DimensionLEOne R]
    [IsIntegral X] [IsNoetherian X] (hη : toBase (genericPoint X) ≠ closedPoint R) :
    Subsingleton (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset :=
  ⟨fun i j ↦ Subtype.ext (toBase.subsingleton_setOf_base_eq_closedPoint hη
    ((Set.Finite.mem_toFinset _).mp i.property) ((Set.Finite.mem_toFinset _).mp j.property))⟩

end AlgebraicGeometry.Scheme.Hom
