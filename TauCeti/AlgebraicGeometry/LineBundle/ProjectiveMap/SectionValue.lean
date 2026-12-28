/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Chart.Ideal

/-!
# Values of functions at points with given homogeneous coordinates

Let `L` be an invertible sheaf on a scheme `X` over `k`, with global sections `s i`, and `x` a
point of `X` with values in a field `𝕜` that is a `k`-algebra, with homogeneous coordinates `v`
such that `v i ≠ 0`. The ratio of the `j`-th and `i`-th sections takes the value `v j / v i` at
`x` (`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionValue_sectionRatio`). If the `s i` have no
common zero, then at the image of `x` under the projective map, a polynomial in the ratios
`Xⱼ / Xᵢ` on the chart `D₊(Xᵢ)` takes the value of the polynomial at the ratios `v j / v i`.

## Main results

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
  -- on the chart, the pull-back along `g` is the chart map of `L`
  have hlift := RingHom.congr_fun (RingHom.lift_comp_aeval_awayXRatio
    (L.coordinateRingHom s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom i) i
    (L.coordinateRingHom_X_self s _ i)) p
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hlift
  have hval := L.sectionValue_coordinateRingHom s f hv hi p
  rw [Scheme.Hom.specHomRingHom_def, hxf, Spec.preimage_map] at hval
  rw [← Scheme.Hom.sectionValue_appLE x g hpre.ge hx, L.projectiveMap_appLE_awayToSection, hlift,
    hval, CommRingCat.hom_ofHom, eval_map, aeval_def]

end TauCeti.AlgebraicGeometry
