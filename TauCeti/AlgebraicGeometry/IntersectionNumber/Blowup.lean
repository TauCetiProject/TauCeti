/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Intersections with exceptional divisors of point blowups

A regular proper curve embedded in a scheme lifts to its strict transform in the blowup
at a reduced closed point. Its intersection with the exceptional divisor is the residue
degree of the point on the curve if the center lies on the curve, and zero otherwise. The
local intersection has length one because the exceptional ideal restricts to the reduced
point ideal on the lifted curve.

The restriction of the exceptional ideal along the lift follows
[QPainleve, Blowup/Tower/CurveIntersection](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/CurveIntersection.lean)
(Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable (k : Type u) [Field k] {C X : Scheme.{u}} [C.Over (Spec (.of k))] (i : C ⟶ X)

/-- If a morphism misses the center, the exceptional divisor has intersection number zero
with its lift to the blowup. -/
theorem intersectionNumber_blowupLift_exceptional_eq_zero_of_comap_eq_top
    (I : X.IdealSheafData) (hi : I.comap i = ⊤) :
    let j := I.blowupLift i (hi.symm ▸ isEffectiveCartier_top C)
    intersectionNumber k j (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ =
      0 := by
  intro j
  have hcart : (I.comap i).IsEffectiveCartier := hi.symm ▸ isEffectiveCartier_top C
  have hj : ((I.comap I.blowupToBase).comap j).IsEffectiveCartier :=
    I.isEffectiveCartier_comap_blowupLift_comap_blowupToBase i hcart
  have htop : (I.comap I.blowupToBase).comap j = ⊤ :=
    (I.comap_blowupLift_comap_blowupToBase i hcart).trans hi
  rw [intersectionNumber_def, pullback_inv,
    I.isEffectiveCartier_comap_blowupToBase.pullback_mk_toInvertibleSheaf hj,
    mk_toInvertibleSheaf_congr hj (isEffectiveCartier_top C) htop]
  simp

variable [IsClosedImmersion i] [IrreducibleSpace C] [IsRegular C] [IsProper (C ↘ Spec (.of k))]

/-- If the center of the blowup is the image of a point on the regular proper curve, the
intersection of its strict transform with the exceptional divisor is the residue degree of
that point over the field of definition of the curve. -/
theorem intersectionNumber_blowupLift_exceptional_eq_residueDegree (hC : topologicalKrullDim C = 1)
    (q : C) (hq : IsClosed ({i q} : Set X)) :
    let I := (X.fromSpecResidueField (i q)).ker
    let j := I.blowupLift i (i.isEffectiveCartier_comap_ker_fromSpecResidueField hC hq)
    intersectionNumber k j (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ =
      ((C ↘ Spec (.of k)).residueDegree q : ℤ) := by
  intro I j
  have hcart := i.isEffectiveCartier_comap_ker_fromSpecResidueField hC hq
  have hj : ((I.comap I.blowupToBase).comap j).IsEffectiveCartier :=
    I.isEffectiveCartier_comap_blowupLift_comap_blowupToBase i hcart
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hC.le
  have hclosed : IsClosed ({q} : Set C) :=
    preimage_closedPoints_subset i.isClosedEmbedding.injective i.continuous hq
  have hpoint : (I.comap I.blowupToBase).comap j = (C.fromSpecResidueField q).ker :=
    (I.comap_blowupLift_comap_blowupToBase i hcart).trans
      (i.comap_ker_fromSpecResidueField_apply q)
  rw [intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum k j _ hj]
  calc
    _ = ∑ᶠ y : C, ((C ↘ Spec (.of k)).residueDegree y : ℤ) *
        (Module.length (C.presheaf.stalk y)
          (C.presheaf.stalk y ⧸ (C.fromSpecResidueField q).ker.stalkIdeal y)).toNat := by
      refine finsum_congr fun y ↦ ?_
      rw [← stalkIdeal_comap (I.comap I.blowupToBase) j y, hpoint]
    _ = _ := ?_
  rw [finsum_eq_single _ q]
  · rw [Scheme.stalkIdeal_ker_fromSpecResidueField, Ideal.length_quotient_eq_one]
    simp
  · intro y hy
    have hmiss : y ∉ (C.fromSpecResidueField q).ker.support := by
      simpa only [← SetLike.mem_coe, Scheme.support_ker_fromSpecResidueField_of_isClosed hclosed,
        Set.mem_singleton_iff] using hy
    rw [stalkIdeal_eq_top_of_notMem_support _ hmiss]
    simp

end TauCeti.AlgebraicGeometry.LineBundleClass
