/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue

/-!
# Values of functions at points with given homogeneous coordinates

Let `L` be an invertible sheaf on a scheme `X` over `k`, with global sections `s i`, and `x` a
point of `X` with values in a field `𝕜` that is a `k`-algebra, with homogeneous coordinates `v`
such that `v i ≠ 0`. The ratio of the `j`-th and `i`-th sections takes the value `v j / v i` at
`x`. If the `s i` have no common zero, then at the image of `x` under the projective map, a
polynomial in the ratios `Xⱼ / Xᵢ` on the chart `D₊(Xᵢ)` takes the value of the polynomial at the
ratios `v j / v i`.

## Main results

* `TauCeti.AlgebraicGeometry.sectionValue_sectionRatio_of_isHomogeneousCoordinates`: the value of
  a ratio of sections is the ratio of the coordinates.
* `TauCeti.AlgebraicGeometry.sectionValue_projectiveMap_awayToSection_aeval`: the values of the
  functions on a standard chart at the image of `x`.

## References

Adapted from `New.HasGermAt.of_isHomogeneousCoords` in
`src/Lib/Shimura/Uniformisation/HolomorphicFamilies.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k 𝕜 : Type u} [CommRing k] [Field 𝕜] [Algebra k 𝕜] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} {L : InvertibleSheaf X} {I : Type u} {s : I → Γ(L.obj, ⊤)}

/-- At a point whose `i`-th homogeneous coordinate does not vanish, the value of the ratio of the
`j`-th and `i`-th sections is the ratio of the coordinates. -/
theorem sectionValue_sectionRatio_of_isHomogeneousCoordinates {x : Spec (.of 𝕜) ⟶ X}
    {v : I → 𝕜}
    (hv : x.IsHomogeneousCoordinates L.obj s fun i ↦ (Scheme.ΓSpecIso (.of 𝕜)).inv (v i))
    {i : I} (hi : v i ≠ 0) (j : I) : x.sectionValue (L.sectionRatio s i j) = v j / v i := by
  have hx := (hv.preimage_nonvanishingLocus_eq_top_iff i).2 hi
  have hr := L.sectionRatio_smul s i j
  rw [L.sectionOnNonvanishing_def, L.sectionOnNonvanishing_def] at hr
  have h := congrArg (Scheme.ΓSpecIso (.of 𝕜)).hom (hv.apply_eq_appLE_mul hx.ge hr.symm)
  rw [eq_div_iff hi, Scheme.Hom.sectionValue_of_preimage_eq_top _ hx]
  simpa using h.symm

variable (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- **Values of the functions on a standard chart.** Let `x` be a point of `X` over `k` with
homogeneous coordinates `v` such that `v i ≠ 0`. At the image of `x` under the projective map, the
function of `D₊(Xᵢ)` given by a polynomial `p` in the ratios `Xⱼ / Xᵢ` takes the value of `p` at
the ratios `v j / v i`. -/
theorem sectionValue_projectiveMap_awayToSection_aeval {x : Spec (.of 𝕜) ⟶ X}
    (hxf : x ≫ f = Spec.algebraMap k 𝕜) {v : I → 𝕜}
    (hv : x.IsHomogeneousCoordinates L.obj s fun i ↦ (Scheme.ΓSpecIso (.of 𝕜)).inv (v i))
    {i : I} (hi : v i ≠ 0) (p : MvPolynomial I k) :
    (x ≫ L.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs).sectionValue
        (Proj.awayToSection (homogeneousSubmodule I k) (MvPolynomial.X i)
          (aeval (TauCeti.MvPolynomial.awayXRatio i) p)) =
      aeval (fun j ↦ v j / v i) p := by
  set g := L.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs
  have hx := (hv.preimage_nonvanishingLocus_eq_top_iff i).2 hi
  have hpre := L.projectiveMap_preimage_basicOpen s
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs i
  have hy : (x ≫ g) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule I k) (MvPolynomial.X i) = ⊤ := by
    rw [Scheme.Hom.comp_preimage, hpre, hx]
  -- the values at `x ≫ g` of the functions on the chart form a `k`-algebra homomorphism
  let ρ : HomogeneousLocalization.Away (homogeneousSubmodule I k) (MvPolynomial.X i) →ₐ[k] 𝕜 :=
    { toRingHom := (Proj.awayToSection _ (MvPolynomial.X i) ≫ (x ≫ g).appLE _ ⊤ hy.ge ≫
        (Scheme.ΓSpecIso (.of 𝕜)).hom).hom
      commutes' r := by
        have h := Scheme.Hom.sectionValue_appLE (x ≫ g) (Proj.toSpecCoeff _) le_top hy
          ((Scheme.ΓSpecIso (.of k)).inv r)
        rw [Proj.toSpecCoeff_appLE_basicOpen _ (MvPolynomial.X_mem_homogeneousSubmodule i)
          one_pos, Scheme.Hom.sectionValue_of_preimage_eq_top _ hy, Category.assoc,
          L.projectiveMap_appTop_toSpecCoeff s hs f, hxf, Scheme.Hom.sectionValue_specMap,
          Iso.inv_hom_id_apply] at h
        exact h }
  have hρ (a) : (x ≫ g).sectionValue (Proj.awayToSection _ (MvPolynomial.X i) a) = ρ a := by
    rw [Scheme.Hom.sectionValue_of_preimage_eq_top _ hy]
    rfl
  have hratio (j : I) : ρ (TauCeti.MvPolynomial.awayXRatio i j) = v j / v i := by
    rw [← hρ, ← Scheme.Hom.sectionValue_appLE x g (hpre.ge) hx,
      L.projectiveMap_appLE_awayXRatio,
      sectionValue_sectionRatio_of_isHomogeneousCoordinates hv hi]
  rw [hρ, ← funext hratio, ← AlgHom.comp_apply, comp_aeval]

end TauCeti.AlgebraicGeometry
