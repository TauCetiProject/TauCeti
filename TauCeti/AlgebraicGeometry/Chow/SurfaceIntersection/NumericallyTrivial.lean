/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericalClassGroup
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Numerical equivalence on a surface is tested on curves

On a scheme `X` over a field `k`, two notions of numerical equivalence of line-bundle classes are
available. `Chow.NumericallyEquivalent k X a b` asks that `a` and `b` have the same surface
intersection number `Chow.classIntersectionNumber` with every line-bundle class, while
`LineBundleClass.NumericallyTrivial k x (a⁻¹ * b)` asks that `a` and `b` have the same degree on
every integral closed curve of `X`. On an integral projective surface whose local rings are unique
factorization domains, for instance a smooth projective surface, the two agree.

The comparison rests on two facts. An integral closed curve `C` of such a surface is an effective
Cartier divisor, and the surface intersection of a class with the class `𝒪_X(C)` of `C` is the
degree of its restriction to `C` (Hartshorne, *Algebraic Geometry*, V.1, Lemma 1.3 and
Proposition 1.4). The classes `𝒪_X(C)` of prime divisors generate the Picard group, on which the
surface pairing is bilinear. Consequently the quotient `Chow.Num k X` of line-bundle classes by
numerical equivalence is the numerical group `Num(X/k)` of
`TauCeti.AlgebraicGeometry.IntersectionNumber.NumericalClassGroup`, and inherits its
torsion-freeness.

## Main results

* `Chow.classIntersectionNumber_inv_mk_ker`: for an integral closed curve `i : C ⟶ X` whose ideal
  sheaf is an effective Cartier divisor, the surface intersection of `𝒪_X(C)` with a class `a` is
  the degree of `a` on `C`.
* `Chow.numericallyEquivalent_iff_numericallyTrivial`: on an integral projective surface with
  factorial local rings, `a ≡ b` for the surface pairing exactly when `a⁻¹ * b` has degree zero on
  every integral closed curve; `Chow.numericallyEquivalent_iff_numericallyTrivial_of_smooth`
  specializes it to smooth projective surfaces.
* `Chow.Num.equivNumericalClasses`: the corresponding identification of `Chow.Num k X` with
  `LineBundleClass X ⧸ LineBundleClass.numericallyTrivialClasses k (X ↘ Spec k)`.
* `Chow.numericallyEquivalent_pow_pow_iff`: torsion-freeness of numerical equivalence, `aⁿ ≡ bⁿ`
  with `n ≠ 0` exactly when `a ≡ b`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1 (Lemma 1.3, Proposition 1.4 and the
  definition of numerical equivalence).
* W. Fulton, *Intersection Theory*, Section 19.1.
* The comparison of the surface pairing with the degree on a curve given by an arbitrary closed
  immersion follows `classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier_ker` in
  [QPainleve's surface intersection theory](https://github.com/q-painleve-lean/QPainleve/blob/4d6e61c9da24bd910dbec159db219d71bb0b5138/QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Order
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]

/-- **Intersection with an integral curve is the degree on it.** Let `i : C ⟶ X` be a closed
immersion over `k` from an integral scheme of dimension at most one into a projective `k`-scheme,
whose ideal sheaf is an effective Cartier divisor. Then the surface intersection of the class
`𝒪_X(C)`, the inverse of the class of the ideal sheaf, with a line-bundle class `a` is the degree
of `a` restricted to `C` along `i`. -/
theorem classIntersectionNumber_inv_mk_ker {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k)) (hI : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.intersectionNumber k i a := by
  have : IsIntegral i.ker.subscheme := IsIntegral.of_isIso i.toImage
  have hdim : topologicalKrullDim i.ker.subscheme ≤ 1 := by
    rwa [← i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have he : i.toImage ≫ i.ker.subscheme ↘ Spec (.of k) = C ↘ Spec (.of k) := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, ← Scheme.Hom.imageι, i.toImage_imageι, hi]
  calc classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a
      _ = LineBundleClass.intersectionNumber k i.imageι a :=
        classIntersectionNumber_inv_mk_toInvertibleSheaf k i.ker hI hdim a
      _ = LineBundleClass.intersectionNumber k (i.toImage ≫ i.imageι) a := by
        rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
          ← LineBundleClass.pullback_comp]
        exact (LineBundleClass.eulerDegree_pullback_of_isIso i.toImage he _).symm
      _ = LineBundleClass.intersectionNumber k i a := by rw [i.toImage_imageι]

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- A class of degree zero on every integral closed curve of an integral projective surface with
factorial local rings has surface intersection zero with every class: it pairs to zero with the
class of each prime divisor, and these classes generate the Picard group. -/
private lemma classIntersectionNumber_eq_zero_of_numericallyTrivial
    (hX : topologicalKrullDim X = 2) {t : LineBundleClass X}
    (ht : LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) t) (c : LineBundleClass X) :
    classIntersectionNumber k X t c = 0 := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hX₂ : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hX
  -- The pairing with each prime divisor `closure {η}` is the degree of `t` on it, which vanishes.
  have hprime (η : CodimensionOnePoint X) : classIntersectionNumber k X t
      (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton η.property).toInvertibleSheaf)⁻¹ =
      0 := by
    let I := vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)
    have hη : (η : X) ∈ pointsOfDimension X 1 := by
      simpa using (coheight_eq_one_iff_mem_pointsOfDimension k hX₂).1 η.property
    have hC : topologicalKrullDim I.subscheme = 1 := by
      exact_mod_cast topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension
        (d := 1) hη
    rw [classIntersectionNumber_comm,
      classIntersectionNumber_inv_mk_toInvertibleSheaf k I _ hC.le]
    exact ht.intersectionNumber_eq_zero I.subschemeι (over_eq_subschemeι_comp I) hC
  -- Hence the pairing with `t` vanishes on the classes of all Weil divisors.
  let f : SchemeWeilDivisor X →+ ℤ :=
    (classIntersectionForm k hX.le (Additive.ofMul t)).toAddMonoidHom.comp
      (Scheme.CartierDivisor.weilToLineBundleClassHom X)
  have hf : f = 0 := Finsupp.addHom_ext fun η n ↦ by
    simp only [f, AddMonoidHom.coe_comp, Function.comp_apply,
      Scheme.CartierDivisor.weilToLineBundleClassHom_single, map_zsmul,
      LinearMap.toAddMonoidHom_coe, classIntersectionForm_apply, toMul_ofMul, hprime η, smul_zero,
      AddMonoidHom.zero_apply]
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.weilToLineBundleClassHom_surjective
    (X := X) (Additive.ofMul c)
  simpa [f, hD] using DFunLike.congr_fun hf D

/-- **Numerical equivalence on a surface is tested on curves.** On an integral projective scheme
of dimension two over `k` whose local rings are unique factorization domains, two line-bundle
classes have the same surface intersection number with every class exactly when they have the same
degree on every integral closed curve, that is, when `a⁻¹ * b` is numerically trivial. -/
theorem numericallyEquivalent_iff_numericallyTrivial (hX : topologicalKrullDim X = 2)
    {a b : LineBundleClass X} :
    NumericallyEquivalent k X a b ↔
      LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) (a⁻¹ * b) := by
  refine ⟨fun h ↦ (LineBundleClass.numericallyTrivial_iff _ _ _).2 fun C _ _ i _ hi hC ↦ ?_,
    fun h ↦ numericallyEquivalent_iff.2 fun c ↦ ?_⟩
  · -- The degree on `C` is the surface intersection with the class of `C`.
    have hI := i.isEffectiveCartier_ker_of_topologicalKrullDim_eq k (n := 1)
      (by exact_mod_cast hX) (by exact_mod_cast hC)
    have hdeg := classIntersectionNumber_inv_mk_ker k i hi hI hC.le
    rw [LineBundleClass.intersectionNumber_mul_of_isClosedImmersion k i hi hC,
      LineBundleClass.intersectionNumber_inv_of_isClosedImmersion k i hi hC, ← hdeg, ← hdeg,
      classIntersectionNumber_comm _ a, h.classIntersectionNumber_right,
      classIntersectionNumber_comm b, neg_add_cancel]
  · -- Write `b = a * (a⁻¹ * b)` and use bilinearity.
    rw [← mul_inv_cancel_left a b, classIntersectionNumber_mul_left k hX.le,
      classIntersectionNumber_eq_zero_of_numericallyTrivial k hX h, add_zero]

/-- **Numerically trivial classes on a surface.** On an integral projective scheme of dimension two
over `k` with factorial local rings, a class has surface intersection zero with every class exactly
when it has degree zero on every integral closed curve. -/
theorem numericallyEquivalent_one_iff_numericallyTrivial (hX : topologicalKrullDim X = 2)
    {a : LineBundleClass X} :
    NumericallyEquivalent k X a 1 ↔ LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) a := by
  rw [numericallyEquivalent_iff_numericallyTrivial k hX, mul_one,
    LineBundleClass.numericallyTrivial_inv_iff]

/-- **Torsion-freeness of numerical equivalence.** On an integral projective scheme of dimension
two over `k` with factorial local rings, `aⁿ` and `bⁿ` are numerically equivalent for some `n ≠ 0`
exactly when `a` and `b` are. -/
theorem numericallyEquivalent_pow_pow_iff (hX : topologicalKrullDim X = 2) {n : ℕ} (hn : n ≠ 0)
    {a b : LineBundleClass X} :
    NumericallyEquivalent k X (a ^ n) (b ^ n) ↔ NumericallyEquivalent k X a b := by
  simp only [numericallyEquivalent_iff_numericallyTrivial k hX,
    ← LineBundleClass.quotientMk_eq_quotientMk_iff_numericallyTrivial, QuotientGroup.mk_pow]
  exact (pow_left_injective hn).eq_iff

namespace Num

/-- On an integral projective scheme of dimension two over `k` with factorial local rings, the
line-bundle classes modulo numerical equivalence for the surface pairing are the numerical group
`Num(X/k) = Pic X ⧸ Pic^τ(X/k)` of classes modulo those of degree zero on every integral closed
curve. -/
def equivNumericalClasses (hX : topologicalKrullDim X = 2) :
    Num k X ≃ LineBundleClass X ⧸ LineBundleClass.numericallyTrivialClasses k (X ↘ Spec (.of k)) :=
  Equiv.ofBijective
    (lift (fun a ↦ (a : LineBundleClass X ⧸ _)) fun a b h ↦
      (LineBundleClass.quotientMk_eq_quotientMk_iff_numericallyTrivial k _ a b).2
        ((numericallyEquivalent_iff_numericallyTrivial k hX).1 h))
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := mk_surjective x
      obtain ⟨b, rfl⟩ := mk_surjective y
      rw [lift_mk, lift_mk, LineBundleClass.quotientMk_eq_quotientMk_iff_numericallyTrivial,
        ← numericallyEquivalent_iff_numericallyTrivial k hX] at hxy
      exact mk_eq_mk_iff.2 hxy,
    fun α ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective α
      exact ⟨mk k a, lift_mk a⟩⟩

/-- The identification sends the numerical class of `a` to the class of `a` modulo numerically
trivial classes. -/
@[simp]
theorem equivNumericalClasses_mk (hX : topologicalKrullDim X = 2) (a : LineBundleClass X) :
    equivNumericalClasses k hX (mk k a) = (a : LineBundleClass X ⧸ _) :=
  lift_mk a

/-- The inverse identification sends the class of `a` modulo numerically trivial classes to the
numerical class of `a`. -/
@[simp]
theorem equivNumericalClasses_symm_mk (hX : topologicalKrullDim X = 2) (a : LineBundleClass X) :
    (equivNumericalClasses k hX).symm (a : LineBundleClass X ⧸ _) = mk k a :=
  (Equiv.symm_apply_eq _).2 (equivNumericalClasses_mk k hX a).symm

end Num

omit [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
/-- **Numerical equivalence on a smooth projective surface is tested on curves.** On an integral
projective scheme smooth of relative dimension two over `k`, two line-bundle classes have the same
surface intersection number with every class exactly when `a⁻¹ * b` has degree zero on every
integral closed curve. -/
theorem numericallyEquivalent_iff_numericallyTrivial_of_smooth
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] {a b : LineBundleClass X} :
    NumericallyEquivalent k X a b ↔
      LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) (a⁻¹ * b) := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  exact numericallyEquivalent_iff_numericallyTrivial k
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)))

end TauCeti.AlgebraicGeometry.Chow
