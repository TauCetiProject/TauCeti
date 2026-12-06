/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.TopDimension
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Intersection numbers with one-cycles

On a proper scheme `X` over a field `k`, a line-bundle class pairs with a one-cycle by
`(L · ∑ nᵢ [Cᵢ]) = ∑ nᵢ deg_k (L|_{Cᵢ})`. Here the cycles are the existing
`Chow.cyclesOfDimension X 1`, and each prime cycle is evaluated on the reduced closed
subscheme of its generic point. Thus the pairing includes negative coefficients and is
additive in the cycle as well as in the line bundle.

`LineBundleClass.cycleIntersectionNumber` bundles this bilinear pairing. Its value on a
prime cycle is the existing `LineBundleClass.intersectionNumber`, and the characterization
by integral closed curves makes it usable independently of the chosen presentation of a
curve as a reduced closed subscheme.

The pairing satisfies the **projection formula** for every morphism `f : Y ⟶ X` of proper
schemes over `k` (`LineBundleClass.cycleIntersectionNumber_cyclesMap`):

`(a · f_* α) = (f^* a · α)`,

where `f_*` is the pushforward of cycles `Chow.cyclesMap`. On a prime curve `C'` of `Y` it reduces
to two cases. If `f` maps `C'` onto a curve `C`, the induced morphism `C' ⟶ C` is finite, and
`(f^* a · C') = [κ(C') : κ(C)] · (a · C)` is the projection formula for finite dominant maps
(`LineBundleClass.intersectionNumber_pullback_eq_residueDegree_mul`); the degree is the residue
degree at the generic point that the pushforward of cycles uses. If `f` contracts `C'` to a closed
point, both sides vanish (`LineBundleClass.intersectionNumber_pullback_eq_zero_of_height_eq_zero`).
Restriction to a closed subscheme is the case of a closed immersion.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1, intersection numbers
  of line bundles with cycles of proper curves, and Section 9.2, the projection formula.
* W. Fulton, *Intersection Theory*, Proposition 2.5 (c), the projection formula for
  intersections of Cartier divisors with cycles under proper pushforward.
* The Stacks Project, Section 33.44 (Tag 0AYQ), degrees on proper curves.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Order
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry

open Chow

namespace LineBundleClass

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- The intersection pairing of line-bundle classes with one-cycles on a proper scheme
over a field. It extends the degree on integral closed curves by linearity, using the
existing group of algebraic one-cycles. -/
def cycleIntersectionNumber :
    Additive (LineBundleClass X) →+ (cyclesOfDimension X 1 →+ ℤ) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  exact
    { toFun a := ((cyclesOfDimensionBasis X 1).constr ℤ fun x ↦
        intersectionNumber k
          (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).subschemeι a.toMul).toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.toIntLinearMap_injective
        apply (cyclesOfDimensionBasis X 1).ext
        intro x
        simp only [LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_toIntLinearMap,
          Module.Basis.constr_basis, toMul_zero, intersectionNumber_one,
          AddMonoidHom.zero_apply]
      map_add' a b := by
        apply AddMonoidHom.toIntLinearMap_injective
        apply (cyclesOfDimensionBasis X 1).ext
        intro x
        simp only [LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_toIntLinearMap,
          Module.Basis.constr_basis, toMul_add, AddMonoidHom.add_apply]
        exact intersectionNumber_mul_of_isClosedImmersion k _ (comp_over _ _)
          (topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension
            (d := 1) x.property) _ _ }

/-- The pairing on a prime one-cycle is the degree on the reduced closure of its point. -/
@[simp]
theorem cycleIntersectionNumber_basis [CompactSpace X] (a : LineBundleClass X)
    (x : pointsOfDimension X 1) :
    cycleIntersectionNumber k X (Additive.ofMul a) (cyclesOfDimensionBasis X 1 x) =
      intersectionNumber k
        (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).subschemeι a :=
  (cyclesOfDimensionBasis X 1).constr_basis ℤ _ x

/-- A prime curve with any integer multiplicity pairs by multiplying its degree by
that multiplicity. -/
@[simp]
theorem cycleIntersectionNumber_single [DecidableEq X] (a : LineBundleClass X)
    (x : pointsOfDimension X 1) (n : ℤ) :
    cycleIntersectionNumber k X (Additive.ofMul a)
        ⟨Function.locallyFinsuppWithin.single (x : X) n,
          single_mem_cyclesOfDimension x.property n⟩ =
      n * intersectionNumber k
        (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).subschemeι a := by
  classical
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have hs : (⟨Function.locallyFinsuppWithin.single (x : X) n,
      single_mem_cyclesOfDimension x.property n⟩ : cyclesOfDimension X 1) =
      n • cyclesOfDimensionBasis X 1 x := by
    apply Subtype.ext
    rw [AddSubgroup.coe_zsmul, coe_cyclesOfDimensionBasis]
    ext y
    simp [Function.locallyFinsuppWithin.single_apply, Pi.single_apply]
  rw [hs, map_zsmul, cycleIntersectionNumber_basis, zsmul_eq_mul]
  simp only [Int.cast_id]

/-- Intersection with a one-cycle is the finite sum of its coefficients times the
degrees on the corresponding integral closed curves. -/
theorem cycleIntersectionNumber_eq_sum [CompactSpace X] (a : LineBundleClass X)
    (α : cyclesOfDimension X 1) :
    cycleIntersectionNumber k X (Additive.ofMul a) α =
      ((cyclesOfDimensionBasis X 1).repr α).sum fun x n ↦
        n * intersectionNumber k
          (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).subschemeι a := by
  exact (cyclesOfDimensionBasis X 1).constr_apply ℤ _ α

/-- The value on the prime cycle represented by an integral closed curve is its
intersection number, regardless of its presentation as a closed subscheme. -/
theorem cycleIntersectionNumber_basis_of_isClosedImmersion [CompactSpace X] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C] (ι : C ⟶ X) [IsClosedImmersion ι]
    [ι.IsOver (Spec (.of k))] (x : pointsOfDimension X 1)
    (hx : ι (genericPoint C) = x) (a : LineBundleClass X) :
    cycleIntersectionNumber k X (Additive.ofMul a) (cyclesOfDimensionBasis X 1 x) =
      intersectionNumber k ι a := by
  let I := vanishingIdeal (⟨closure {(x : X)}, isClosed_closure⟩ : Closeds X)
  have hrange : Set.range ι = closure {(x : X)} := by
    rw [← hx, ← Set.image_singleton, ι.isClosedEmbedding.closure_image_eq,
      (genericPoint_spec C).def, Set.image_univ]
  have hI : I ≤ ι.ker := vanishingIdeal_le_ker_of_range_subset ι hrange.le
  let e := IsClosedImmersion.lift I.subschemeι ι (by simpa using hI)
  have he : e ≫ I.subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := ι.isIso_lift_subschemeι_vanishingIdeal hrange
  have heOver : e ≫ I.subscheme ↘ Spec (.of k) = C ↘ Spec (.of k) := by
    rw [← comp_over I.subschemeι (Spec (.of k)), ← Category.assoc, he, comp_over]
  rw [cycleIntersectionNumber_basis, ← he, intersectionNumber_def,
    intersectionNumber_def, ← pullback_comp, eulerDegree_pullback_of_isIso e heOver]

variable {X} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

variable [IsProper (Y ↘ Spec (.of k))]

/-- **The projection formula for one-cycles.** For a morphism `f : Y ⟶ X` of proper schemes over
`k`, a line-bundle class `a` on `X` and a one-cycle `α` on `Y`, `(a · f_* α) = (f^* a · α)`, where
`f_*` is the pushforward of cycles: a prime curve `C'` on `Y` mapping onto a curve `C` is sent to
`[κ(C') : κ(C)] C`, and one contracted to a point is sent to zero. -/
theorem cycleIntersectionNumber_cyclesMap (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    (a : LineBundleClass X) (α : cyclesOfDimension Y 1) :
    letI : IsProper f := f.isProper_of_isOver (Spec (.of k))
    cycleIntersectionNumber k X (Additive.ofMul a) (cyclesMap k f α) =
      cycleIntersectionNumber k Y (Additive.ofMul (pullback f a)) α := by
  have : IsProper f := f.isProper_of_isOver (Spec (.of k))
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  classical
  suffices h : (cycleIntersectionNumber k X (Additive.ofMul a)).comp (cyclesMap k f) =
      cycleIntersectionNumber k Y (Additive.ofMul (pullback f a)) from DFunLike.congr_fun h α
  apply AddMonoidHom.toIntLinearMap_injective
  apply (cyclesOfDimensionBasis Y 1).ext
  intro x
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply]
  rw [cycleIntersectionNumber_basis]
  have hx : Order.height (x : Y) = 1 := by
    obtain ⟨n, hn, hn'⟩ := mem_pointsOfDimension.mp x.property
    rw [hn]; exact_mod_cast hn'
  have hbasis : cyclesOfDimensionBasis Y 1 x =
      ⟨_, single_mem_cyclesOfDimension x.property 1⟩ :=
    Subtype.ext (coe_cyclesOfDimensionBasis ..)
  rw [hbasis]
  -- The proper map `f` does not raise heights, so the image of the curve is a point or a curve.
  rcases ((f.isClosedMap.specializingMap.height_apply_le_height (x : Y)).trans
    hx.le).lt_or_eq with h0 | h1
  · -- The curve is contracted to a closed point: both sides vanish.
    rw [Order.lt_one_iff] at h0
    have hdeg : f.residueDegree x = 0 := by
      by_contra hne
      have := height_apply_eq_height_of_residueDegree_ne_zero k f hne
      rw [h0, hx] at this
      exact zero_ne_one this
    have : cyclesMap k f ⟨_, single_mem_cyclesOfDimension x.property 1⟩ = 0 :=
      Subtype.ext (by rw [cyclesMap_single, hdeg]; simp)
    rw [this, map_zero, intersectionNumber_pullback_eq_zero_of_height_eq_zero k f x h0]
  · -- The curve maps onto a curve, with degree the residue degree at its generic point.
    let y : pointsOfDimension X 1 := ⟨f x, mem_pointsOfDimension.mpr ⟨1, h1, rfl⟩⟩
    have : cyclesMap k f ⟨_, single_mem_cyclesOfDimension x.property 1⟩ =
        ⟨Function.locallyFinsuppWithin.single (y : X) (f.residueDegree x : ℤ),
          single_mem_cyclesOfDimension y.property _⟩ :=
      Subtype.ext (by rw [cyclesMap_single, one_mul])
    rw [this, cycleIntersectionNumber_single,
      intersectionNumber_pullback_eq_residueDegree_mul k f x y rfl]

end LineBundleClass

end TauCeti.AlgebraicGeometry
