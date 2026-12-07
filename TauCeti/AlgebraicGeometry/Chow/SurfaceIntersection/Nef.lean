/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction

/-!
# Nef classes on surfaces

Let `X` be an integral projective surface over a field `k` whose local rings are unique
factorization domains, for instance a smooth projective surface. A line-bundle class `a` on `X` is
nef (`LineBundleClass.IsNef`) when its degree on every integral closed curve of `X` is nonnegative.
On such a surface every integral closed curve `C` is an effective Cartier divisor, and the surface
intersection number `C · a` of `Chow.classIntersectionNumber` is the degree of `a` on `C`. So
nefness is a condition on the surface intersection pairing: `a` is nef exactly when `C · a ≥ 0` for
every prime divisor `C`, equivalently for every effective Cartier divisor `C`.

For the class of an effective divisor `D = Σᵢ mᵢ Dᵢ` only its own components need to be tested,
since a prime divisor not contained in `D` meets it nonnegatively. In particular a prime divisor
is nef exactly when its self-intersection is nonnegative, so that the exceptional curve of a
blowup, of self-intersection `-1`, is effective but not nef. If the class `δ` of `D` is nef, then
`δ · δ = Σᵢ mᵢ (Dᵢ · δ)` is a sum of nonnegative terms. Thus `δ · δ = 0` exactly when `δ` meets
every component of `D` trivially, that is when `δ` lies in the orthogonal complement of the
boundary lattice `Σᵢ ℤ[Dᵢ]` of `Chow.boundaryLattice`. For an anticanonical boundary `D` this
recovers the condition `D · Dᵢ = 0` defining Okamoto–Painlevé pairs from the nefness of `-K` and
`K² = 0`.

## Main results

* `Chow.isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg`: a class is nef exactly when
  it meets every prime divisor nonnegatively.
* `Chow.isNef_iff_classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg`: a class is nef exactly
  when it meets every effective Cartier divisor nonnegatively.
* `Chow.classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_nonneg`: an effective
  divisor meets every prime divisor other than its components nonnegatively.
* `LineBundleClass.IsNef.classIntersectionNumber_weilToLineBundleClassHom_nonneg`: a nef class
  meets every effective Weil divisor nonnegatively.
* `LineBundleClass.IsNef.classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg`: a nef class
  meets every effective Cartier divisor nonnegatively.
* `LineBundleClass.IsNef.classIntersectionNumber_inv_mk_toInvertibleSheaf_le`: the intersection of
  a nef class with an effective Cartier divisor grows with the divisor.
* `Chow.isNef_weilToLineBundleClassHom_iff`: the class of an effective Weil divisor is nef
  exactly when it meets each of its own components nonnegatively.
* `Chow.isNef_primeDivisorClass_iff`: a prime divisor is nef exactly when its self-intersection
  is nonnegative.
* `Chow.weilToLineBundleClassHom_mem_orthogonal_boundaryLattice_iff_of_isNef`: the nef class of an
  effective divisor is orthogonal to its boundary lattice exactly when its square vanishes.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1 (Proposition 1.4) and Exercise 1.3.
* O. Debarre, *Introduction to Mori Theory*, §§3.2 and 4.2.
* M.-H. Saito, T. Takebe, H. Terajima, *Deformation of Okamoto–Painlevé pairs and Painlevé
  equations*, J. Algebraic Geom. 11 (2002), Definition 1.1 and Proposition 1.2.
* The results follow
  [QPainleve's Chow/Nef/Basic.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Nef/Basic.lean),
  [Chow/Nef/Cartier.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Nef/Cartier.lean)
  and
  [Chow/Nef/Boundary.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Nef/Boundary.lean)
  (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **Intersection with an effective Weil divisor.** On an integral projective scheme of dimension
at most two over `k` with factorial local rings, if a class `a` meets each component of an
effective Weil divisor `D` nonnegatively, then it meets `D` nonnegatively. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_nonneg
    (hdim : topologicalKrullDim X ≤ 2) {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    {a : LineBundleClass X}
    (ha : ∀ η ∈ D.support,
      0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) a) :
    0 ≤ classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul a := by
  rw [classIntersectionNumber_weilToLineBundleClassHom_left k hdim]
  exact Finsupp.sum_nonneg fun η hη ↦ mul_nonneg (hD η) (ha η hη)

/-- **Prime divisors off an effective divisor.** On an integral projective scheme of dimension at
most two over `k` with factorial local rings, an effective Weil divisor `D` meets every prime
divisor `C` that is not one of its components nonnegatively: `D · C ≥ 0`. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_nonneg
    (hdim : topologicalKrullDim X ≤ 2) {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    {η : CodimensionOnePoint X} (hη : η ∉ D.support) :
    0 ≤ classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
      (LineBundleClass.primeDivisorClass η) :=
  classIntersectionNumber_weilToLineBundleClassHom_nonneg k hdim hD fun _ hη' ↦
    classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim (ne_of_mem_of_not_mem hη' hη)

/-- An effective Cartier divisor `D` is the class of the effective Weil divisor
`D.toWeilDivisor`, so a class meeting every prime divisor nonnegatively meets `D` nonnegatively. -/
private lemma classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_forall
    (hdim : topologicalKrullDim X ≤ 2) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    {a : LineBundleClass X}
    (ha : ∀ η, 0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) a) :
    0 ≤ classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a := by
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  have hD := (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
    hI.isEffective_toCartierDivisor
  have h := classIntersectionNumber_weilToLineBundleClassHom_nonneg k hdim hD fun η _ ↦ ha η
  rwa [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor, toMul_ofMul,
    hI.toLineBundleClass_toCartierDivisor] at h

/-- **Nefness on a surface is tested on prime divisors.** On an integral projective scheme of
dimension two over `k` with factorial local rings, a class `a` is nef exactly when `C · a ≥ 0` for
the class of every prime divisor `C`. -/
theorem isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg
    (hX : topologicalKrullDim X = 2) {a : LineBundleClass X} :
    LineBundleClass.IsNef k (X ↘ Spec (.of k)) a ↔
      ∀ η, 0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) a := by
  refine ⟨fun ha η ↦ ?_, fun ha ↦
    (LineBundleClass.isNef_iff k _ a).mpr fun C _ _ _ i _ hi hC ↦ ?_⟩
  · -- The prime divisor `closure {η}` is an integral curve, proper over `k`.
    let I := vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)
    have hη : (η : X) ∈ pointsOfDimension X 1 :=
      (coheight_eq_one_iff_mem_pointsOfDimension k (n := 2) (by exact_mod_cast hX)).mp η.property
    have hC : topologicalKrullDim I.subscheme = 1 := by
      exact_mod_cast topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension
        (d := 1) hη
    have : I.subscheme.IsProjectiveOver k :=
      Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    rw [classIntersectionNumber_primeDivisorClass_left k hX.le]
    exact ha.intersectionNumber_nonneg I.subschemeι (over_eq_subschemeι_comp I) hC
  · -- An integral closed curve `C` is an effective Cartier divisor, and `C · a` is the degree.
    have hI := i.isEffectiveCartier_ker_of_topologicalKrullDim_eq k (n := 1)
      (by exact_mod_cast hX) (by exact_mod_cast hC)
    rw [← classIntersectionNumber_inv_mk_ker k i hi hI hC.le]
    exact classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_forall k hX.le hI ha

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- **Nefness on a surface is tested on effective Cartier divisors.** On an integral projective
scheme of dimension two over `k` with factorial local rings, a class `a` is nef exactly when
`D · a ≥ 0` for every effective Cartier divisor `D`, whose class `𝒪_X(D)` is the inverse of the
class of its ideal sheaf. -/
theorem isNef_iff_classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg
    (hX : topologicalKrullDim X = 2) {a : LineBundleClass X} :
    LineBundleClass.IsNef k (X ↘ Spec (.of k)) a ↔ ∀ (I : X.IdealSheafData)
      (hI : I.IsEffectiveCartier),
        0 ≤ classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg k hX]
  refine ⟨fun ha I hI ↦ classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_forall k hX.le
    hI ha, fun ha η ↦ ?_⟩
  rw [LineBundleClass.primeDivisorClass_def]
  exact ha _ _

/-- **Nefness of an effective divisor is tested on its components.** On an integral projective
scheme of dimension two over `k` with factorial local rings, the class `δ` of an effective Weil
divisor `D` is nef exactly when `Dᵢ · δ ≥ 0` for every component `Dᵢ` of `D`: a prime divisor not
contained in `D` meets it nonnegatively. -/
theorem isNef_weilToLineBundleClassHom_iff (hX : topologicalKrullDim X = 2)
    {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    LineBundleClass.IsNef k (X ↘ Spec (.of k))
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ↔
      ∀ η ∈ D.support, 0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul := by
  rw [isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg k hX]
  refine ⟨fun h η _ ↦ h η, fun h η ↦ ?_⟩
  by_cases hη : η ∈ D.support
  · exact h η hη
  · rw [classIntersectionNumber_comm]
    exact classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_nonneg k hX.le hD hη

/-- **Nef prime divisors.** On an integral projective scheme of dimension two over `k` with
factorial local rings, the class of a prime divisor `C` is nef exactly when `C · C ≥ 0`. -/
theorem isNef_primeDivisorClass_iff (hX : topologicalKrullDim X = 2)
    (η : CodimensionOnePoint X) :
    LineBundleClass.IsNef k (X ↘ Spec (.of k)) (LineBundleClass.primeDivisorClass η) ↔
      0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
        (LineBundleClass.primeDivisorClass η) := by
  have hη : Scheme.CartierDivisor.weilToLineBundleClassHom X (Finsupp.single η 1) =
      Additive.ofMul (LineBundleClass.primeDivisorClass η) := by
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, one_smul,
      LineBundleClass.primeDivisorClass_def]
  simpa [hη] using isNef_weilToLineBundleClassHom_iff k hX (D := Finsupp.single η 1) (by simp)

/-- **Nef divisors of square zero.** On an integral projective scheme of dimension two over `k`
with factorial local rings, let `D = Σᵢ mᵢ Dᵢ` be an effective Weil divisor whose class `δ` is nef.
Then `δ` is orthogonal to the boundary lattice `Σᵢ ℤ[Dᵢ]`, that is `δ · Dᵢ = 0` for every
component, exactly when `δ · δ = 0`: the square `δ · δ = Σᵢ mᵢ (Dᵢ · δ)` is a sum of nonnegative
terms. -/
theorem weilToLineBundleClassHom_mem_orthogonal_boundaryLattice_iff_of_isNef
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    (hnef : LineBundleClass.IsNef k (X ↘ Spec (.of k))
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul) :
    Scheme.CartierDivisor.weilToLineBundleClassHom X D ∈
        (classIntersectionForm k hX.le).orthogonal (boundaryLattice D) ↔
      classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul
        (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = 0 := by
  have hnonneg := (isNef_weilToLineBundleClassHom_iff k hX hD).mp hnef
  rw [mem_orthogonal_boundaryLattice_iff k hX.le,
    classIntersectionNumber_weilToLineBundleClassHom_left k hX.le, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun η hη ↦ mul_nonneg (hD η) (hnonneg η hη)]
  refine forall₂_congr fun η hη ↦ ?_
  simp [Finsupp.mem_support_iff.mp hη]

end TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.AlgebraicGeometry.LineBundleClass.IsNef

open Chow

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {a : LineBundleClass X}

/-- **A nef class meets effective Weil divisors nonnegatively** on an integral projective scheme
of dimension two over `k` with factorial local rings. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_nonneg (hX : topologicalKrullDim X = 2)
    (ha : IsNef k (X ↘ Spec (.of k)) a) {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    0 ≤ classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul a :=
  Chow.classIntersectionNumber_weilToLineBundleClassHom_nonneg k hX.le hD fun η _ ↦
    (isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg k hX).mp ha η

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- **A nef class meets effective Cartier divisors nonnegatively** on an integral projective scheme
of dimension two over `k` with factorial local rings. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg (hX : topologicalKrullDim X = 2)
    (ha : IsNef k (X ↘ Spec (.of k)) a) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    0 ≤ classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹ a :=
  (isNef_iff_classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg k hX).mp ha I hI

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- **Monotonicity in the divisor.** On an integral projective scheme of dimension two over `k`
with factorial local rings, the intersection of a nef class with an effective Cartier divisor
grows with the divisor: if `E ≤ D`, that is if the ideal sheaf of `D` is contained in that of `E`,
then `E · a ≤ D · a`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_le (hX : topologicalKrullDim X = 2)
    (ha : IsNef k (X ↘ Spec (.of k)) a) {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hle : I ≤ J) :
    classIntersectionNumber k X (mk hJ.toInvertibleSheaf)⁻¹ a ≤
      classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹ a := by
  -- `D = E + R` for the effective Cartier divisor `R` cut out by the colon ideal `I : J`.
  have hR := hI.colon hJ.locallyPrincipal hle
  rw [mk_toInvertibleSheaf_congr hI (isEffectiveCartier_mul hR hJ)
      (I.eq_colon_mul J hJ.locallyPrincipal hle),
    mk_toInvertibleSheaf_mul hR hJ, mul_inv_rev, classIntersectionNumber_mul_left k hX.le]
  exact le_add_of_nonneg_right (ha.classIntersectionNumber_inv_mk_toInvertibleSheaf_nonneg hX hR)

end TauCeti.AlgebraicGeometry.LineBundleClass.IsNef
