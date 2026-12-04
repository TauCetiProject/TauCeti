/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Adjunction
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Arithmetic adjunction on a surface

For an integral effective Cartier curve `C` on a smooth projective integral surface `X`, with
only constant global functions on `C`, adjunction is equivalent to the surface Riemann–Roch
formula for the ideal line bundle `𝒪_X(-C)`. For a smooth geometrically connected curve,
the determinant of its conormal sequence identifies the restriction of `𝒪_X(C) ⊗ ω_X` with
its canonical bundle. Taking degrees proves `2g(C) - 2 = C · C + C · K_X`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition V.1.5 and Exercise V.1.3.
* Adapted from
  [QPainleve's arithmetic adjunction comparison](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Adjunction.lean)
  (Apache-2.0).
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)

local notation "ω" =>
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
local notation "B" => classIntersectionNumber k X

/-- Arithmetic adjunction for an integral Cartier curve, possibly singular, is equivalent to
Riemann–Roch for its ideal line bundle. The curve has no global functions beyond the base field. -/
theorem
  two_mul_genus_sub_two_eq_classIntersectionNumber_iff_two_mul_eulerCharBelow_sub_eulerCharBelow_eq
    [IsIntegral X] [I.subscheme.IsCurveOver k]
    (hconst : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k I.subscheme)) :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    haveI := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    haveI := Scheme.Modules.finite_cohomology_of_isProjectiveOver
      k (InvertibleSheaf.trivial I.subscheme).obj 1
    let J := LineBundleClass.mk hI.toInvertibleSheaf
    let K := LineBundleClass.mk ω
    2 * (I.subscheme.genus k : ℤ) - 2 = B J⁻¹ J⁻¹ + B J⁻¹ K ↔
      2 * (LineBundleClass.eulerCharBelow k J 3 -
        LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3) = B J J - B J K := by
  intro J K
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have := Scheme.Modules.finite_cohomology_of_isProjectiveOver
    k (InvertibleSheaf.trivial I.subscheme).obj 1
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have hX := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k))
    (n := 2)).le
  have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := I.subscheme) k
  have hχ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k
    (hdim.trans_lt (by decide : (1 : WithBot ℕ∞) < 2)) 1
  have hC : LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 =
      1 - I.subscheme.genus k := by
    rw [← LineBundleClass.mk_trivial, LineBundleClass.eulerCharBelow_mk,
      eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hconst]
  simp only [one_mul, LineBundleClass.pullback_one, Nat.reduceAdd, hC] at hχ
  rw [classIntersectionNumber_inv_inv k hX, classIntersectionNumber_inv_left k hX]
  dsimp only [J] at ⊢
  omega

variable [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
  [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]

/-- **Adjunction for a smooth curve on a surface.** The genus of a smooth geometrically
connected effective Cartier curve satisfies `2g(C) - 2 = C · C + C · K_X`. -/
theorem two_mul_genus_sub_two_eq_classIntersectionNumber :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    haveI := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    2 * (I.subscheme.genus k : ℤ) - 2 = B a a + B a (LineBundleClass.mk ω) := by
  intro a
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have := SmoothOfRelativeDimension.smooth 1 (I.subscheme ↘ Spec (.of k))
  have : IsIntegral I.subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (I.subscheme ↘ Spec (.of k))
  have hD := (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (I.subscheme ↘ Spec (.of k)) (n := 1)).le
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hD
  let L := hI.isRegularImmersion_subschemeι.adjunctionLineBundle k
  let K := LineBundleClass.mk ω
  have hclass : LineBundleClass.mk L = LineBundleClass.pullback I.subschemeι (a * K) := by
    refine (LineBundleClass.mk_eq_mk_iff.mpr ⟨(ObjectProperty.ι _).mapIso
      (hI.adjunctionLineBundleIso k)⟩).trans ?_
    simp only [a, K, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    exact mul_comm _ _
  have hdeg : L.eulerDegree k = 2 * (I.subscheme.genus k : ℤ) - 2 := by
    rw [← eulerDegree_relativeDifferentials_of_smooth (k := k) (X := I.subscheme)]
    exact InvertibleSheaf.eulerDegree_congr k
      (hI.isRegularImmersion_subschemeι.adjunctionLineBundleIsoDifferentialForms (n := 1) k ≪≫
        differentialFormsOneIso k I.subscheme ≪≫
        eqToIso (InvertibleSheaf.relativeDifferentials_obj k I.subscheme).symm)
  calc
    _ = L.eulerDegree k := hdeg.symm
    _ = B a (a * K) := by
      rw [← LineBundleClass.eulerDegree_mk, hclass,
        ← LineBundleClass.intersectionNumber_def,
        classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hD]
    _ = _ := by
      have hrestrict := classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hD
      simp only [a, K, hrestrict, LineBundleClass.intersectionNumber_mul_of_isIntegral]

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
