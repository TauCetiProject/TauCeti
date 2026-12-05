/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Intersections with exceptional divisors of point blowups

A regular proper curve embedded in a scheme lifts to its strict transform in the blowup
at a reduced closed point. Its intersection with the exceptional divisor is the residue
degree of the point on the curve if the center lies on the curve, and zero otherwise.

For an effective Cartier divisor `D`, its strict transform meets the lifted regular curve
`C` with intersection number `(D · C) - ord_p(D) [κ(q) : k]`, where `q` is the point of `C`
above the center `p`. In particular, blowing up a point on a regular effective Cartier curve
decreases its self-intersection by the residue degree of the point. The ambient scheme need
not be a scheme over `k`; this includes vertical curves on arithmetic surfaces.

Both cases follow from two general facts. The exceptional divisor meets the lift of any
morphism as the inverse image of the center meets its source, because the exceptional ideal
restricts along the lift to that inverse image. The reduced divisor of a closed point on a
proper curve has degree the residue degree of the point, because its local ring at the point
has length one.

The restriction of the exceptional ideal along the lift follows
[QPainleve, Blowup/Tower/CurveIntersection](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/CurveIntersection.lean)
(Apache-2.0).

The total-transform and intersection formulas follow Q. Liu, *Algebraic Geometry and
Arithmetic Curves*, Section 9.2, for intersections under point blowups.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable (k : Type u) [Field k] {C X : Scheme.{u}} [C.Over (Spec (.of k))] (i : C ⟶ X)

/-- The exceptional divisor meets the lift of `i` to the blowup exactly as the inverse image of
the center, an effective Cartier divisor on `C`, meets `C`. -/
theorem intersectionNumber_blowupLift_exceptional_eq_intersectionNumber_id (I : X.IdealSheafData)
    (hi : (I.comap i).IsEffectiveCartier) :
    intersectionNumber k (I.blowupLift i hi)
        (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ =
      intersectionNumber k (𝟙 C) (mk hi.toInvertibleSheaf)⁻¹ := by
  have hj : ((I.comap I.blowupToBase).comap (I.blowupLift i hi)).IsEffectiveCartier := by
    rwa [comap_blowupLift_comap_blowupToBase]
  rw [intersectionNumber_def, intersectionNumber_def, pullback_inv, pullback_inv, pullback_id,
    I.isEffectiveCartier_comap_blowupToBase.pullback_mk_toInvertibleSheaf hj,
    mk_toInvertibleSheaf_congr hj hi (I.comap_blowupLift_comap_blowupToBase i hi)]

/-- If a morphism misses the center, the exceptional divisor has intersection number zero
with its lift to the blowup. -/
theorem intersectionNumber_blowupLift_exceptional_eq_zero_of_comap_eq_top
    (I : X.IdealSheafData) (hi : I.comap i = ⊤) :
    let j := I.blowupLift i (hi.symm ▸ isEffectiveCartier_top C)
    intersectionNumber k j (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ =
      0 := by
  dsimp only
  rw [intersectionNumber_blowupLift_exceptional_eq_intersectionNumber_id,
    mk_toInvertibleSheaf_congr _ (isEffectiveCartier_top C) hi]
  simp

/-- The reduced divisor of a closed point on a proper curve over `k` has degree the residue
degree of the point. -/
theorem intersectionNumber_id_inv_mk_ker_fromSpecResidueField_eq_residueDegree
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1)]
    {q : C} (hq : IsClosed ({q} : Set C))
    (h : (C.fromSpecResidueField q).ker.IsEffectiveCartier) :
    intersectionNumber k (𝟙 C) (mk h.toInvertibleSheaf)⁻¹ =
      ((C ↘ Spec (.of k)).residueDegree q : ℤ) := by
  have h' : ((C.fromSpecResidueField q).ker.comap (𝟙 C)).IsEffectiveCartier := by
    rwa [comap_id]
  rw [intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum k (𝟙 C) h h', finsum_eq_single _ q]
  · rw [← stalkIdeal_comap, comap_id, Scheme.stalkIdeal_ker_fromSpecResidueField,
      Ideal.length_quotient_eq_one]
    simp
  · intro y hy
    have hmiss : y ∉ (C.fromSpecResidueField q).ker.support := by
      simpa only [← SetLike.mem_coe, Scheme.support_ker_fromSpecResidueField_of_isClosed hq,
        Set.mem_singleton_iff] using hy
    rw [← stalkIdeal_comap, comap_id, stalkIdeal_eq_top_of_notMem_support _ hmiss]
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
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hC.le
  have hclosed : IsClosed ({q} : Set C) :=
    preimage_closedPoints_subset i.isClosedEmbedding.injective i.continuous hq
  have h := C.isEffectiveCartier_ker_fromSpecResidueField_of_topologicalKrullDim_eq_one hC hclosed
  dsimp only
  rw [intersectionNumber_blowupLift_exceptional_eq_intersectionNumber_id,
    mk_toInvertibleSheaf_congr _ h (i.comap_ker_fromSpecResidueField_apply q)]
  exact intersectionNumber_id_inv_mk_ker_fromSpecResidueField_eq_residueDegree k hclosed h

variable [IsLocallyNoetherian X]

/-- Blowing up a regular closed point on a regular proper curve changes its intersection with
an effective Cartier divisor `D` by `ord_p(D) [κ(q) : k]`. The strict transform is represented
by the kernel of the morphism of blowups, and the original curve by its lift. -/
theorem intersectionNumber_blowupLift_strictTransform (hC : topologicalKrullDim C = 1)
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    (q : C) (hq : IsClosed ({i q} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk (i q))] :
    let I := (X.fromSpecResidueField (i q)).ker
    let hi : (I.comap i).IsEffectiveCartier :=
      i.isEffectiveCartier_comap_ker_fromSpecResidueField hC hq
    let j := I.blowupLift i hi
    let hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hq
    intersectionNumber k j (mk hD'.toInvertibleSheaf)⁻¹ =
      intersectionNumber k i (mk hD.toInvertibleSheaf)⁻¹ -
        (D.stalkOrder (i q)).toNat * ((C ↘ Spec (.of k)).residueDegree q : ℤ) := by
  let I := (X.fromSpecResidueField (i q)).ker
  let hi : (I.comap i).IsEffectiveCartier :=
    i.isEffectiveCartier_comap_ker_fromSpecResidueField hC hq
  let j := I.blowupLift i hi
  let hE := I.isEffectiveCartier_comap_blowupToBase
  let hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hq
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  have hexc : intersectionNumber k j (mk hE.toInvertibleSheaf)⁻¹ =
      ((C ↘ Spec (.of k)).residueDegree q : ℤ) :=
    intersectionNumber_blowupLift_exceptional_eq_residueDegree k i hC q hq
  -- Transport the total-transform identity along the presentation of the reduced center.
  have htotal_aux (J : X.IdealSheafData)
      (hJ : J = vanishingIdeal ⟨closure {i q}, isClosed_closure⟩) :
      D.comap J.blowupToBase =
        (J.comap J.blowupToBase) ^ (D.stalkOrder (i q)).toNat *
          (J.blowupMap D.subschemeι).ker := by
    subst J
    exact hD.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hq
  have htotal := htotal_aux I (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal (i q))
  have hclass : pullback I.blowupToBase (mk hD.toInvertibleSheaf) =
      mk hE.toInvertibleSheaf ^ (D.stalkOrder (i q)).toNat * mk hD'.toInvertibleSheaf := by
    rw [hD.pullback_mk_toInvertibleSheaf (hD.comap_blowupToBase I),
      mk_toInvertibleSheaf_congr _
        (TauCeti.isEffectiveCartier_mul (TauCeti.isEffectiveCartier_pow hE _) hD')
        htotal,
      mk_toInvertibleSheaf_mul (TauCeti.isEffectiveCartier_pow hE _) hD',
      mk_toInvertibleSheaf_pow]
  have h := congrArg (fun a ↦ intersectionNumber k j a⁻¹) hclass
  rw [← pullback_inv, intersectionNumber_pullback, I.blowupLift_blowupToBase,
    mul_inv, ← inv_pow, intersectionNumber_mul_of_isIntegral,
    intersectionNumber_pow_of_isIntegral, hexc] at h
  dsimp only
  exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans h.symm)

/-- Blowing up a closed point of a regular proper effective Cartier curve decreases its
self-intersection by the residue degree of that point. The lifted curve is isomorphic to the
strict transform, whose ideal is the kernel of the morphism of blowups. -/
theorem intersectionNumber_blowupLift_self {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    [D.subscheme.Over (Spec (.of k))] [IrreducibleSpace D.subscheme] [IsRegular D.subscheme]
    [IsProper (D.subscheme ↘ Spec (.of k))] (hC : topologicalKrullDim D.subscheme = 1)
    (q : D.subscheme) (hq : IsClosed ({D.subschemeι q} : Set X)) :
    have := hD.isRegularLocalRing_stalk_of_mem_support (fun _ ↦ inferInstance) (x := D.subschemeι q)
      (by rw [← SetLike.mem_coe, ← D.range_subschemeι]; exact Set.mem_range_self q)
    let I := (X.fromSpecResidueField (D.subschemeι q)).ker
    let hi : (I.comap D.subschemeι).IsEffectiveCartier :=
      D.subschemeι.isEffectiveCartier_comap_ker_fromSpecResidueField hC hq
    let j := I.blowupLift D.subschemeι hi
    let hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hq
    intersectionNumber k j (mk hD'.toInvertibleSheaf)⁻¹ =
      intersectionNumber k D.subschemeι (mk hD.toInvertibleSheaf)⁻¹ -
        ((D.subscheme ↘ Spec (.of k)).residueDegree q : ℤ) := by
  have hqD : D.subschemeι q ∈ D.support := by
    rw [← SetLike.mem_coe, ← D.range_subschemeι]
    exact Set.mem_range_self q
  have := hD.isRegularLocalRing_stalk_of_mem_support (fun _ ↦ inferInstance) hqD
  simpa only [hD.stalkOrder_eq_one_of_isRegular hqD, ENat.toNat_one, Nat.cast_one, one_mul] using
    intersectionNumber_blowupLift_strictTransform k D.subschemeι hC hD q hq

end TauCeti.AlgebraicGeometry.LineBundleClass
