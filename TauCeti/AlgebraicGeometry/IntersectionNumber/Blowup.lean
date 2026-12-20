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
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Intersections with exceptional divisors and strict transforms of point blowups

A regular proper curve embedded in a scheme lifts to its strict transform in the blowup
at a reduced closed point. Its intersection with the exceptional divisor is the residue
degree of the point on the curve if the center lies on the curve, and zero otherwise.

For an effective Cartier divisor `D`, its strict transform meets the lifted regular curve
`C` with intersection number `(D · C) - ord_p(D) [κ(q) : k]`, where `q` is the point of `C`
above the center `p`. In particular, blowing up a point on a regular effective Cartier curve
decreases its self-intersection by the residue degree of the point. The ambient scheme need
not be a scheme over `k`; this includes vertical curves on arithmetic surfaces. These formulas
combine the exceptional intersection with the total-transform factorization
`D* = E^{ord_p(D)} * D′`.

The same factorization, read as an identity of line-bundle classes
`π^* 𝒪(D) = 𝒪(E)^{ord_p(D)} ⊗ 𝒪(D′)`
(`LineBundleClass.pullback_blowupToBase_inv_mk_toInvertibleSheaf_eq_pow_mul`), gives the formula
`(D′ · C′) = (D · π_* C′) - ord_p(D) (E · C′)` for every proper integral curve `C′` mapping to
the blowup, singular or not (`LineBundleClass.intersectionNumber_inv_mk_ker_blowupMap_eq_sub`). When
the local ring at `p` is regular of dimension two, the exceptional divisor `E` is itself a curve,
a projective line over `κ(p)`. Every class pulled back from `X` has degree zero on `E`, for any
closed point `p`, since `E` lies over `p`
(`LineBundleClass.intersectionNumber_comap_blowupToBase_subschemeι_pullback_eq_zero`), and
`E² = -dim_k H⁰(E, 𝒪_E)` because `E` is an exceptional curve of the first kind. Hence
`(D′ · E) = ord_p(D) dim_k H⁰(E, 𝒪_E)` over every field `k` over which `E` is proper
(`LineBundleClass.intersectionNumber_comap_blowupToBase_subschemeι_inv_mk_ker_blowupMap`).

The exceptional-divisor cases follow from two general facts. The exceptional divisor meets the
lift of any morphism as the inverse image of the center meets its source, because the exceptional
ideal restricts along the lift to that inverse image. The reduced divisor of a closed point on a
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

section TotalTransform

variable [IsLocallyNoetherian X]

/-- **The total transform of an effective Cartier divisor as a line-bundle class.** Let `π` be the
blowup of `X` at a closed point `p` with regular local ring, `E` its exceptional divisor and `D′`
the strict transform of an effective Cartier divisor `D`. Then
`π^* 𝒪_X(D) = 𝒪(E)^{ord_p(D)} ⊗ 𝒪(D′)`, where `𝒪(D)` is the class of the inverse of the ideal
sheaf of `D`. -/
theorem pullback_blowupToBase_inv_mk_toInvertibleSheaf_eq_pow_mul {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) {p : X} (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] :
    let I := (X.fromSpecResidueField p).ker
    pullback I.blowupToBase (mk hD.toInvertibleSheaf)⁻¹ =
      (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ ^ (D.stalkOrder p).toNat *
        (mk (hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp).toInvertibleSheaf)⁻¹ := by
  intro I
  have hE := I.isEffectiveCartier_comap_blowupToBase
  have hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp
  rw [pullback_inv, hD.pullback_mk_toInvertibleSheaf (hD.comap_blowupToBase I),
    mk_toInvertibleSheaf_congr _
      (TauCeti.isEffectiveCartier_mul (TauCeti.isEffectiveCartier_pow hE _) hD')
      (hD.comap_blowupToBase_ker_fromSpecResidueField_eq_pow_mul_ker_blowupMap hp),
    mk_toInvertibleSheaf_mul (TauCeti.isEffectiveCartier_pow hE _) hD',
    mk_toInvertibleSheaf_pow, mul_inv, inv_pow]

/-- **Strict transforms meet curves on the blowup.** Let `π` be the blowup of `X` at a closed
point `p` with regular local ring, `E` its exceptional divisor and `D′` the strict transform of an
effective Cartier divisor `D`. For every proper integral scheme `C` of dimension at most one over
`k` with a morphism `ι` to the blowup, `(D′ · C) = (D · π_* C) - ord_p(D) (E · C)`, where
`(D · π_* C)` is the intersection number along `ι ≫ π`. The curve may be singular. -/
theorem intersectionNumber_inv_mk_ker_blowupMap_eq_sub [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) {p : X} (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (ι : C ⟶ (X.fromSpecResidueField p).ker.blowup) :
    let I := (X.fromSpecResidueField p).ker
    intersectionNumber k ι
        (mk (hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp).toInvertibleSheaf)⁻¹ =
      intersectionNumber k (ι ≫ I.blowupToBase) (mk hD.toInvertibleSheaf)⁻¹ -
        (D.stalkOrder p).toNat *
          intersectionNumber k ι
            (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ := by
  intro I
  rw [← intersectionNumber_pullback,
    pullback_blowupToBase_inv_mk_toInvertibleSheaf_eq_pow_mul hD hp,
    intersectionNumber_mul_of_isIntegral, intersectionNumber_pow_of_isIntegral]
  ring

end TotalTransform

section ExceptionalCurve

variable {p : X} (hp : IsClosed ({p} : Set X))
  [((X.fromSpecResidueField p).ker.comap
    (X.fromSpecResidueField p).ker.blowupToBase).subscheme.Over (Spec (.of k))]
include hp

/-- **Total transforms have degree zero on the exceptional divisor.** Let `E` be the exceptional
divisor of the blowup `π` of `X` at a closed point `p`. Over every field `k` over which `E` lies,
every class pulled back from `X` has intersection number zero with `E`, since `E` lies over the
point `p`. -/
theorem intersectionNumber_comap_blowupToBase_subschemeι_pullback_eq_zero (a : LineBundleClass X) :
    let I := (X.fromSpecResidueField p).ker
    intersectionNumber k (I.comap I.blowupToBase).subschemeι (pullback I.blowupToBase a) = 0 := by
  intro I
  have hI : (I.support : Set X) = {p} := Scheme.support_ker_fromSpecResidueField_of_isClosed hp
  -- `E ⟶ X` factors through the reduced point `V(I) = {p}`.
  obtain ⟨t, -⟩ : p ∈ Set.range I.subschemeι := by
    rw [range_subschemeι, hI]
    exact Set.mem_singleton p
  have hpt (y : I.subscheme) : I.subschemeι y = p := by
    rw [← Set.mem_singleton_iff, ← hI, ← range_subschemeι]
    exact Set.mem_range_self y
  rw [intersectionNumber_pullback]
  exact intersectionNumber_eq_zero_of_eq_comp k _
    (subschemeMap _ I I.blowupToBase (le_map_comap I I.blowupToBase))
    I.subschemeι (subschemeMap_subschemeι _ _ _ _).symm (t := t)
    (fun y ↦ specializes_of_eq (I.subschemeι.isClosedEmbedding.injective
      ((hpt y).trans (hpt t).symm))) a

variable [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
include hdim

/-- **Strict transforms meet the exceptional curve with the order of the divisor.** Let `E` be the
exceptional curve of the blowup `π` of a locally Noetherian scheme `X` at a closed point `p` whose
local ring is regular of dimension two, and `D′` the strict transform of an effective Cartier
divisor `D`. Over every field `k` over which `E` is proper,
`(D′ · E) = ord_p(D) · dim_k H⁰(E, 𝒪_E)`: restricting `π^* 𝒪(D) = 𝒪(E)^{ord_p(D)} ⊗ 𝒪(D′)` to `E`
gives `0 = ord_p(D) (E · E) + (D′ · E)`, and `(E · E) = -dim_k H⁰(E, 𝒪_E)`. -/
theorem intersectionNumber_comap_blowupToBase_subschemeι_inv_mk_ker_blowupMap
    [IsLocallyNoetherian X]
    [IsProper (((X.fromSpecResidueField p).ker.comap
      (X.fromSpecResidueField p).ker.blowupToBase).subscheme ↘ Spec (.of k))]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) :
    let I := (X.fromSpecResidueField p).ker
    intersectionNumber k (I.comap I.blowupToBase).subschemeι
        (mk (hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp).toInvertibleSheaf)⁻¹ =
      (D.stalkOrder p).toNat * (Module.finrank k (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (I.comap I.blowupToBase).subscheme).obj 0) : ℤ) := by
  intro I
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  have : RelativeDimensionLE 1 ((I.comap I.blowupToBase).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hE.topologicalKrullDim_subscheme.le
  have h := intersectionNumber_comap_blowupToBase_subschemeι_pullback_eq_zero k hp
    (mk hD.toInvertibleSheaf)⁻¹
  dsimp only at h
  rw [pullback_blowupToBase_inv_mk_toInvertibleSheaf_eq_pow_mul hD hp,
    intersectionNumber_mul_of_isIntegral, intersectionNumber_pow_of_isIntegral,
    hE.intersectionNumber_self k] at h
  linarith

end ExceptionalCurve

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
theorem intersectionNumber_blowupLift_ker_blowupMap_eq_sub (hC : topologicalKrullDim C = 1)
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
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  dsimp only
  rw [intersectionNumber_inv_mk_ker_blowupMap_eq_sub k hD hq, blowupLift_blowupToBase,
    intersectionNumber_blowupLift_exceptional_eq_residueDegree k i hC q hq]

/-- Blowing up a closed point of a regular proper effective Cartier curve decreases its
self-intersection by the residue degree of that point. The lifted curve is isomorphic to the
strict transform, whose ideal is the kernel of the morphism of blowups. -/
theorem intersectionNumber_blowupLift_ker_blowupMap_self_eq_sub
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    [D.subscheme.Over (Spec (.of k))] [IrreducibleSpace D.subscheme] [IsRegular D.subscheme]
    [IsProper (D.subscheme ↘ Spec (.of k))] (hC : topologicalKrullDim D.subscheme = 1)
    (q : D.subscheme) (hq : IsClosed ({D.subschemeι q} : Set X)) :
    have := hD.isRegularLocalRing_stalk_of_mem_support (fun _ ↦ inferInstance) (x := D.subschemeι q)
      (D.range_subschemeι.le (Set.mem_range_self q))
    let I := (X.fromSpecResidueField (D.subschemeι q)).ker
    let hi : (I.comap D.subschemeι).IsEffectiveCartier :=
      D.subschemeι.isEffectiveCartier_comap_ker_fromSpecResidueField hC hq
    let j := I.blowupLift D.subschemeι hi
    let hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hq
    intersectionNumber k j (mk hD'.toInvertibleSheaf)⁻¹ =
      intersectionNumber k D.subschemeι (mk hD.toInvertibleSheaf)⁻¹ -
        ((D.subscheme ↘ Spec (.of k)).residueDegree q : ℤ) := by
  intro
  have hqD : D.subschemeι q ∈ D.support := D.range_subschemeι.le (Set.mem_range_self q)
  simpa only [hD.stalkOrder_eq_one_of_isRegular hqD, ENat.toNat_one, Nat.cast_one, one_mul] using
    intersectionNumber_blowupLift_ker_blowupMap_eq_sub k D.subschemeι hC hD q hq

end TauCeti.AlgebraicGeometry.LineBundleClass
