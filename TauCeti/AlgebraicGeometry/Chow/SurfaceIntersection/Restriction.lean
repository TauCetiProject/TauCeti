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
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Surface intersection as the degree on a Cartier curve

For an effective Cartier divisor `D = V(I)` on a projective scheme over a field, the
surface intersection of `𝒪_X(D)` with a line bundle is its degree on `D`, provided `D`
is integral of dimension at most one.

The comparison uses the twisted ideal sequence
`0 → L ⊗ I → L → i_* (L|D) → 0`. Its Euler characteristics are truncated at degree
`n + 1` on `X` and degree `n` on `D`, for any `n` above the dimension of `D`. Grothendieck
vanishing `Hⁿ(D, L|D) = 0` on the projective scheme `D` makes the connecting map cut off by
the truncation zero, so `χ(L) - χ(L ⊗ I) = χ(D, L|D)` for every effective Cartier divisor,
reduced or not (`IsEffectiveCartier.eulerCharBelow_sub_eulerCharBelow_mul_mk`).

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU),
  the comparison in dimension two using the exact sequence of an effective Cartier divisor.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

open TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] {I : X.IdealSheafData}

/-- **Euler characteristics along an effective Cartier divisor.** For an effective Cartier divisor
`D = V(I)` on a projective scheme over a field and a line-bundle class `a`, the Euler
characteristics of `a` and of its twist `a(-D) = a ⊗ I` differ by the Euler characteristic of the
restriction of `a` to `D`. The truncation degree `n` on `D` exceeds the dimension of `D`, so the
connecting map out of `Hⁿ(D, a|_D) = 0` cut off by the truncation is zero; `D` need not be
reduced or irreducible. -/
theorem eulerCharBelow_sub_eulerCharBelow_mul_mk (hI : I.IsEffectiveCartier) {n : ℕ}
    (hdim : topologicalKrullDim I.subscheme < n) (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a (n + 1) -
        LineBundleClass.eulerCharBelow k (a * LineBundleClass.mk hI.toInvertibleSheaf) (n + 1) =
      LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι a) n := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e := InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
    whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
  -- Grothendieck vanishing on the projective scheme `D` kills the top truncated term.
  have hvan := Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k
    ((InvertibleSheaf.pullback I.subschemeι).obj L).obj hdim
  have h := I.eulerCharBelow_sub_tensor_sheaf k E n
    (fun i _ _ ↦ (finiteDimensional_cohomology_congr k e i).mp inferInstance)
    (fun _ _ ↦ inferInstance)
    (by simpa only [E, InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] using hvan)
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk, eulerCharBelow_congr k e (n + 1)]
  rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  exact h

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)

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
  have hdim₂ : topologicalKrullDim I.subscheme < (2 : ℕ) := hdim.trans_lt (by decide)
  have hO := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hdim₂ 1
  have hL := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hdim₂ a⁻¹
  have hinv := LineBundleClass.intersectionNumber_inv_of_isIntegral k I.subschemeι a
  rw [LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_eq_eulerCharBelow_sub] at hinv
  simp only [one_mul, LineBundleClass.pullback_one] at hO
  rw [classIntersectionNumber_eq, inv_inv,
    mul_comm (LineBundleClass.mk hI.toInvertibleSheaf)]
  linarith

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

end TauCeti.AlgebraicGeometry.Chow
