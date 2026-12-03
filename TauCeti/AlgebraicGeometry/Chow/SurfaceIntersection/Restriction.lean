/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.IdealSheaf
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-!
# Surface intersection as the degree on a Cartier curve

For an effective Cartier divisor `D = V(I)` on a projective scheme over a field, the
surface intersection of `𝒪_X(D)` with a line bundle is its degree on `D`, provided `D`
is integral of dimension at most one.

The comparison uses the twisted ideal sequence
`0 → L ⊗ I → L → i_* (L|D) → 0`. Its Euler characteristics are truncated at degree
three on `X` and degree two on `D`. The vanishing of `H²(D, L|D)` makes the
connecting map cut off by the degree-three truncation zero.

When the divisor is an integral proper curve, possibly singular, its degree can be read on the
normalization of the curve, which is regular.

## Main results

* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf`: the surface intersection of
  `𝒪_X(V(I))` with a line-bundle class is its degree on `V(I)` when `V(I)` is integral of
  dimension at most one.
* `Chow.classIntersectionNumber_inv_mk_ker`: the same comparison for an integral curve given by
  an arbitrary closed immersion `i : C ⟶ X` whose ideal sheaf `i.ker` is effective Cartier.
* `Chow.classIntersectionNumber_toLineBundleClass_of_isEffective`: the specialization to an
  effective Cartier divisor `D` with integral sections subscheme.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum`: when a second effective
  Cartier divisor meets the curve properly, the pairing is the residue-degree-weighted sum of local
  intersection lengths.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization`:
  when `V(I)` is an integral proper curve, possibly singular, the pairing is the degree of the
  class pulled back to the normalization of `V(I)`.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU),
  the comparison in dimension two using the exact sequence of an effective Cartier divisor.
* The comparison for a curve given by an arbitrary closed immersion
  (`Chow.classIntersectionNumber_inv_mk_ker`) follows
  `classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier_ker` in
  [QPainleve's surface intersection theory](https://github.com/q-painleve-lean/QPainleve/blob/4d6e61c9da24bd910dbec159db219d71bb0b5138/QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)

private lemma classEulerCharBelow_sub_mul_mk (a : LineBundleClass X)
    (hvan : ∀ L : InvertibleSheaf X, Subsingleton (Scheme.Modules.Cohomology
      ((InvertibleSheaf.pullback I.subschemeι).obj L).obj 2)) :
    LineBundleClass.eulerCharBelow k a 3 -
        LineBundleClass.eulerCharBelow k (a * LineBundleClass.mk hI.toInvertibleSheaf) 3 =
      LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι a) 2 := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e := InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
    whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
  have h := I.eulerCharBelow_sub_tensor_sheaf k E 2
    (fun i _ _ ↦ (finiteDimensional_cohomology_congr k e i).mp inferInstance)
    (fun _ _ ↦ inferInstance)
    (by simpa only [E, InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] using hvan L)
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk, eulerCharBelow_congr k e 3]
  rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  exact h

/-- The surface intersection of an effective Cartier divisor with a line-bundle class
is the degree of the restricted class on the divisor, when the divisor is integral
of dimension at most one. -/
@[stacks 0BEU "the dimension-two comparison, using the twisted ideal sequence"]
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.intersectionNumber k I.subschemeι a := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have hO₂ := Scheme.Modules.subsingleton_cohomology_trivial_of_topologicalKrullDim_le_one
    k hdim 2 le_rfl
  have hvan (L : InvertibleSheaf X) := InvertibleSheaf.subsingleton_cohomology_of_isIntegral k
    ((InvertibleSheaf.pullback I.subschemeι).obj L) le_rfl hO₂
  have hO := classEulerCharBelow_sub_mul_mk k I hI 1 hvan
  have hL := classEulerCharBelow_sub_mul_mk k I hI a⁻¹ hvan
  have hinv := LineBundleClass.intersectionNumber_inv_of_isIntegral k I.subschemeι a
  rw [LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_eq_eulerCharBelow_sub] at hinv
  simp only [one_mul, LineBundleClass.pullback_one] at hO
  rw [classIntersectionNumber_eq, inv_inv,
    mul_comm (LineBundleClass.mk hI.toInvertibleSheaf)]
  linarith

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
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, ← Scheme.Hom.imageι,
      i.toImage_imageι, hi]
  calc classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a
      _ = LineBundleClass.intersectionNumber k i.imageι a :=
        classIntersectionNumber_inv_mk_toInvertibleSheaf k i.ker hI hdim a
      _ = LineBundleClass.intersectionNumber k (i.toImage ≫ i.imageι) a := by
        rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
          ← LineBundleClass.pullback_comp]
        exact (LineBundleClass.eulerDegree_pullback_of_isIso i.toImage he _).symm
      _ = LineBundleClass.intersectionNumber k i a := by rw [i.toImage_imageι]

/-- For an effective Cartier divisor, the surface pairing of its native Cartier class
is the degree on the closed subscheme defined by its sections ideal. -/
theorem classIntersectionNumber_toLineBundleClass_of_isEffective [IsIntegral X]
    (D : Scheme.CartierDivisor X) (hD : D.IsEffective)
    [IsIntegral hD.sectionsIdealSheaf.subscheme]
    (hdim : topologicalKrullDim hD.sectionsIdealSheaf.subscheme ≤ 1)
    (a : LineBundleClass X) :
    classIntersectionNumber k X D.toLineBundleClass a =
      LineBundleClass.intersectionNumber k hD.sectionsIdealSheaf.subschemeι a := by
  simpa only [hD.mk_toInvertibleSheaf_sectionsIdealSheaf, inv_inv] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf k hD.sectionsIdealSheaf
      hD.isEffectiveCartier_sectionsIdealSheaf hdim a

/-- When a second effective Cartier divisor meets the integral Cartier curve properly,
the surface pairing is the residue-degree-weighted sum of ambient local intersection lengths. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum
    [IsIntegral I.subscheme] (hdim : topologicalKrullDim I.subscheme ≤ 1)
    {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hJI : (J.comap I.subschemeι).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ∑ᶠ y : I.subscheme, ((I.subscheme ↘ Spec (.of k)).residueDegree y : ℤ) *
        (Module.length (X.presheaf.stalk (I.subschemeι y))
          (X.presheaf.stalk (I.subschemeι y) ⧸
            (J.stalkIdeal (I.subschemeι y) ⊔ I.stalkIdeal (I.subschemeι y)))).toNat := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_isClosedImmersion
      k I.subschemeι hJ hJI, I.ker_subschemeι]

/-- **The surface pairing on the normalization of a Cartier curve.** For an effective Cartier
divisor `C = V(I)` on a projective scheme over `k` which is an integral proper curve over `k`,
possibly singular, the surface intersection of `𝒪_X(C)` with a line-bundle class is the degree of
the class pulled back along the normalization `C' ⟶ C ⟶ X`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization
    [I.subscheme.IsCurveOver k]
    [(I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization.Over (Spec (.of k))]
    [(I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization.IsOver
      (Spec (.of k))]
    (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback
        ((I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization ≫
          I.subschemeι) a) := by
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp, LineBundleClass.eulerDegree_pullback_fromNormalization]

end TauCeti.AlgebraicGeometry.Chow
