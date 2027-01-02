/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.FieldPoint
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
public import TauCeti.NumberTheory.Height.LineBundle.WeilHeight
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Weil heights on projective space

Let `K` be a generalized global field, `Ω` an algebraic extension of `K` and `ι` a finite type. On
the projective space `ℙ = Proj K[X_i | i ∈ ι]` the Weil height of the twisting sheaf `𝒪(1)` is the
class of the normalized height `h_K` of the homogeneous coordinates of a point, and the Weil height
of `𝒪(d)` is `d` times this class, for every integer `d`
(`TauCeti.AlgebraicGeometry.weilHeight_twistingSheaf`). By functoriality, a morphism `f : X ⟶ ℙ`
over `K` computes the Weil height of `f^* 𝒪(d)`
(`TauCeti.AlgebraicGeometry.weilHeight_pullback_twistingSheaf`). For a closed immersion `f` and
`d = 1` this is the height of a very ample line bundle.

## References

* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] [Height.GeneralizedGlobalField K] (Ω : Type u) [Field Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {ι : Type u} [Finite ι]

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule ι K)

/-- The normalized height `h_K` of a point of the projective space `Proj K[X_i | i ∈ ι]` with values
in `Ω`: the normalized height of its homogeneous coordinates, which are its coordinates for the
sections `X_i` of `𝒪(1)`. -/
noncomputable def projectiveSpaceHeight (x : Points (R := Ω) (ℙ ↘ Spec (.of K))) : ℝ :=
  InvertibleSheaf.sectionsHeight K
    ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1, inferInstance⟩
    (Proj.polynomialCoordinateSection ⊤) x.val

variable {K Ω} in
/-- The height of a point of projective space is the normalized height of any vector of homogeneous
coordinates for the sections `X_i` of `𝒪(1)`. -/
theorem projectiveSpaceHeight_eq {x : Points (R := Ω) (ℙ ↘ Spec (.of K))}
    {v : ι → Γ(Spec (.of Ω), ⊤)}
    (h : x.val.IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1)
      (Proj.polynomialCoordinateSection ⊤) v) :
    projectiveSpaceHeight K Ω x = Height.GeneralizedGlobalField.normalizedHeight K
      fun i ↦ (Scheme.ΓSpecIso (.of Ω)).hom (v i) :=
  InvertibleSheaf.sectionsHeight_eq K
    (L := ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1, inferInstance⟩) h

variable {K Ω} in
/-- The height of a point of projective space is nonnegative. -/
theorem projectiveSpaceHeight_nonneg (x : Points (R := Ω) (ℙ ↘ Spec (.of K))) :
    0 ≤ projectiveSpaceHeight K Ω x :=
  InvertibleSheaf.sectionsHeight_nonneg K _ _ x.val

/-- **The height for sections is the height of the image in projective space.** Let the sections
`s i` of `L` have no common zero. The height of a point `x` of `X` for the `s i` is the height of
the image `y` of `x` under the morphism from `X` to projective space defined by the `s i`. -/
theorem projectiveSpaceHeight_eq_sectionsHeight {X : Scheme.{u}} (L : InvertibleSheaf X)
    {s : ι → Γ(L.obj, ⊤)} (c : K →+* Γ(X, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    {x : Spec (.of Ω) ⟶ X} {y : Points (R := Ω) (ℙ ↘ Spec (.of K))}
    (hy : y.val = x ≫ L.projectiveMap s c hs) :
    projectiveSpaceHeight K Ω y = L.sectionsHeight K s x := by
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing L s
  rw [InvertibleSheaf.sectionsHeight_eq K hv]
  refine projectiveSpaceHeight_eq ?_
  rw [hy]
  exact L.isHomogeneousCoordinates_comp_projectiveMap c hs hv

/-- The height of the point `[v]` is the normalized height of the vector `v`. -/
@[simp]
theorem projectiveSpaceHeight_projectiveSpacePoint (v : ι → Ω) (hv : v ≠ 0) :
    projectiveSpaceHeight K Ω (projectiveSpacePoint K Ω v hv) =
      Height.GeneralizedGlobalField.normalizedHeight K v := by
  rw [projectiveSpaceHeight_eq (isHomogeneousCoordinates_projectiveSpacePoint K Ω v hv)]
  simp

/-- **The Weil height of `𝒪(d)` on projective space** is `d` times the height of the homogeneous
coordinates, for every integer `d`. -/
theorem weilHeight_twistingSheaf (d : ℤ) :
    weilHeight K Ω (Additive.ofMul (LineBundleClass.mk
        ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) d, inferInstance⟩)) =
      d • HeightClass.mk (projectiveSpaceHeight K Ω (ι := ι)) := by
  have h := Proj.lineBundleClass_twistingSheaf_eq_zpow
    (𝒜 := MvPolynomial.homogeneousSubmodule ι K) MvPolynomial.X
    MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top K ι) d
  rw [h, ofMul_zpow, map_zsmul]
  congr 1
  exact weilHeight_mk K Ω
    ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1, inferInstance⟩
    (s := Proj.polynomialCoordinateSection ⊤)
    Proj.iSup_nonvanishingLocus_polynomialCoordinateSection_eq_top

/-- **The Weil height of a line bundle pulled back from projective space.** For a morphism
`f : X ⟶ ℙ` over `K` from a projective scheme over `K`, the Weil height of `f^* 𝒪(d)` is the class
of `d` times the height of `f(x)`. For a closed immersion `f` and `d = 1` this is the Weil height of
a very ample line bundle. -/
theorem weilHeight_pullback_twistingSheaf {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProjectiveOver K] (f : X ⟶ ℙ) [f.IsOver (Spec (.of K))] (d : ℤ) :
    weilHeight K Ω (Additive.ofMul (LineBundleClass.pullback f (LineBundleClass.mk
        ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) d, inferInstance⟩))) =
      d • HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦
        projectiveSpaceHeight K Ω (map f (comp_over f _) x) := by
  rw [weilHeight_pullback, weilHeight_twistingSheaf, map_zsmul, HeightClass.pullback_mk,
    Function.comp_def]

end TauCeti.AlgebraicGeometry
